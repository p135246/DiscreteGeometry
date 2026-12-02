Package["WolframInstitute`DiscreteGeometry`"]

PackageExport[ChainComplex]
PackageExport[CochainComplex]
PackageExport[ChainComplexQ]
PackageExport[BoundaryMap]
PackageExport[Homology]
PackageExport[HomologyGroups]
PackageExport[HomologyRank]
PackageExport[BettiNumbers]
PackageExport[ReducedHomology]


(* ===================== Chain complex ===================== *)

(* the simplicial chain complex: C_k has the sorted k-simplices of the closure as basis, in canonical order,
   and d_k sigma = Sum_i (-1)^i (sigma without its i-th vertex) *)
ChainComplex[ complex : { __ ? VectorQ } ] :=
  With[
    { closure = ComplexClosure @ complex },
    { top = Max[ Length /@ closure ] - 1 },
    { bases = Table[ Select[ closure, Length[ # ] == k + 1 & ], { k, 0, Max[ top, 1 ] } ] },
    ChainComplex @ Table[
      With[
        { faces = bases[[ k ]], simplices = bases[[ k + 1 ]] },
        { faceIndex = AssociationThread[ faces -> Range @ Length @ faces ] },
        SparseArray[
          Flatten @ Table[ { faceIndex[ Delete[ simplices[[ j ]], i ] ], j } -> (-1)^(i - 1), { j, Length @ simplices }, { i, k + 1 } ],
          { Length @ faces, Length @ simplices } ] ],
      { k, Max[ top, 1 ] } ]
  ]

(* the clique complex, on the vertices renumbered in VertexList order *)
ChainComplex[ graph_Graph ] :=
  ChainComplex @ GraphComplex @ IndexGraph @ graph

(* The normalized boundary is the alternating sum of indexed face maps,
   restricted in both degrees to the generators of the free completion. *)
normalizedLevels[sd_] :=
  Module[{levels = simplicialGenerators[sd, True]},
    If[levels === $Failed, Return[$Failed]];
    Drop[levels, -LengthWhile[Reverse[levels], # === {} &]]
  ]

normalizedBoundaries[faceBlocks_, levels_] := MapThread[
  Function[{faces, rows, columns},
    If[rows === {} || columns === {}, {}, Total[(-1)^Range[0, Length[faces] - 1] faces][[rows, columns]]]],
  {Take[faceBlocks, Length[levels] - 1], Most[levels], Rest[levels]}]

ChainComplex[sd : SimplicialData[_, faceBlocks_, _]] :=
  Module[{levels = normalizedLevels[sd]},
    If[levels === $Failed, Return[$Failed]];
    ChainComplex[If[Length[levels] === 1, {SparseArray[{}, {Length[First[levels]], 0}]},
      normalizedBoundaries[faceBlocks, levels]]] /; levels =!= {} && FreeQ[levels, {}]
  ]

ChainComplex[ boundaries_List ][ "BoundaryMatrices" ] := boundaries

ChainComplex[ boundaries_List ][ "Length" ] := Length @ boundaries

ChainComplex[ boundaries : { __ ? MatrixQ } ][ "Dimensions" ] := Prepend[ Last /@ Dimensions /@ boundaries, First @ Dimensions @ First @ boundaries ]

ChainComplex[ boundaries_List ][ "Properties" ] := { "BoundaryMatrices", "Length", "Dimensions", "Properties" }


(* the dual complex: d^k = Transpose[ d_(k+1) ] : C^k -> C^(k+1) *)
CochainComplex[ ChainComplex[ boundaries_List ] ] :=
  CochainComplex[ Transpose /@ boundaries ]

CochainComplex[ complex : { __ ? VectorQ } | _Graph | _SimplicialData ] :=
  CochainComplex @ ChainComplex @ complex

CochainComplex[ coboundaries_List ][ "CoboundaryMatrices" ] := coboundaries

CochainComplex[ coboundaries_List ][ "Length" ] := Length @ coboundaries

CochainComplex[ coboundaries_List ][ "Properties" ] := { "CoboundaryMatrices", "Length", "Properties" }


(* d_(k-1) . d_k = 0 with compatible dimensions *)
ChainComplexQ[ ChainComplex[ boundaries : { __ ? MatrixQ } ] ] :=
  AllTrue[
    Partition[ boundaries, 2, 1 ],
    Apply[ { lower, upper } |->
      Last @ Dimensions @ lower == First @ Dimensions @ upper &&
        ( Min[ Dimensions @ lower, Dimensions @ upper ] == 0 || Chop @ Norm[ Flatten[ lower . upper ], Infinity ] == 0 ) ] ]

ChainComplexQ[ _ ] := False


(* d_n : C_n -> C_(n-1), 1-indexed; d^n : C^n -> C^(n+1), 0-indexed *)
BoundaryMap[ ChainComplex[ boundaries : { __ ? MatrixQ } ], n_Integer ] /; 1 <= n <= Length @ boundaries :=
  boundaries[[ n ]]

BoundaryMap[ CochainComplex[ coboundaries : { __ ? MatrixQ } ], n_Integer ] /; 0 <= n < Length @ coboundaries :=
  coboundaries[[ n + 1 ]]


(* ===================== Homology ===================== *)

(* b_k = dim C_k - rank d_k - rank d_(k+1); the torsion of H_k is the invariant factors > 1 of d_(k+1) *)
chainBettiNumbers[dimensions_, boundaries_] :=
  With[
    { ranks = Join[ { 0 }, matrixRank /@ boundaries, { 0 } ] },
    dimensions - Most @ ranks - Rest @ ranks
  ]

chainHomologyGroups[dimensions_, boundaries_] :=
  AssociationThread[Range[0, Length[boundaries]] ->
    Transpose[{chainBettiNumbers[dimensions, boundaries], Append[invariantFactors /@ boundaries, {}]}]]

HomologyGroups[cc : ChainComplex[boundaries : {__ ? MatrixQ}]] := chainHomologyGroups[cc["Dimensions"], boundaries]
BettiNumbers[cc : ChainComplex[boundaries : {__ ? MatrixQ}]] := chainBettiNumbers[cc["Dimensions"], boundaries]

(* A 0-by-n matrix loses its column count in the matrix-list representation. For
   an interior empty normalized degree, keep the known ranks of the chain groups
   and give each adjacent differential rank zero and no nontrivial Smith factors. *)
HomologyGroups[ChainComplex[sd : SimplicialData[_, faceBlocks_, _]]] :=
  With[{levels = normalizedLevels[sd]},
    chainHomologyGroups[Length /@ levels, normalizedBoundaries[faceBlocks, levels]] /; MemberQ[levels, {}]]
BettiNumbers[ChainComplex[sd : SimplicialData[_, faceBlocks_, _]]] :=
  With[{levels = normalizedLevels[sd]},
    chainBettiNumbers[Length /@ levels, normalizedBoundaries[faceBlocks, levels]] /; MemberQ[levels, {}]]

HomologyRank[cc : ChainComplex[{__ ? MatrixQ} | _SimplicialData], n_Integer ? NonNegative] :=
  With[{ranks = BettiNumbers[cc]}, PadRight[ranks, n + 1][[n + 1]] /; ListQ[ranks]]

(* H_n as the pair { rank, torsion coefficients }: Z^rank (+) Z/t_1 (+) ... *)
Homology[cc : ChainComplex[{__ ? MatrixQ} | _SimplicialData], n_Integer ? NonNegative] :=
  With[{groups = HomologyGroups[cc]}, Lookup[groups, n, {0, {}}] /; AssociationQ[groups]]

(* the augmentation C_0 -> Z removes one free summand from H_0 *)
ReducedHomology[cc : ChainComplex[{__ ? MatrixQ} | _SimplicialData]] :=
  With[{groups = HomologyGroups[cc]},
    MapAt[{First[#] - 1, Last[#]} &, groups, Key[0]] /; AssociationQ[groups]]

Scan[
  reader |-> ( reader[ complex : { __ ? VectorQ } | _Graph | _SimplicialData, arguments___ ] := reader[ ChainComplex @ complex, arguments ] ),
  { BoundaryMap, Homology, HomologyGroups, HomologyRank, BettiNumbers, ReducedHomology } ]


matrixRank[ matrix_ ] :=
  If[ Min @ Dimensions @ matrix == 0, 0, MatrixRank @ matrix ]

invariantFactors[ matrix_ ] :=
  If[ Min @ Dimensions @ matrix == 0, { }, Select[ Abs @ Diagonal @ SmithDecomposition[ Normal @ matrix ][[ 2 ]], # > 1 & ] ]
