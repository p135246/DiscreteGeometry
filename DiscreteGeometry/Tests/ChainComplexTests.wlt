BeginTestSection["ChainComplexTests"]

(* ===== Fixtures ===== *)

triangulatedTorus[ n_ ] := Graph @ Flatten @ Table[
  { { i, j } <-> { Mod[ i + 1, n ], j }, { i, j } <-> { i, Mod[ j + 1, n ] }, { i, j } <-> { Mod[ i + 1, n ], Mod[ j + 1, n ] } },
  { i, 0, n - 1 }, { j, 0, n - 1 } ]

projectivePlane = { { 1, 2, 3 }, { 1, 3, 4 }, { 1, 4, 5 }, { 1, 5, 6 }, { 1, 2, 6 }, { 2, 3, 5 }, { 2, 4, 5 }, { 2, 4, 6 }, { 3, 4, 6 }, { 3, 5, 6 } }

eulerPoincareQ[ cc_ ] := With[ { signs = (-1)^Range[ 0, cc[ "Length" ] ] }, signs . BettiNumbers[ cc ] == signs . cc[ "Dimensions" ] ]


(* ===== d_(k-1) . d_k = 0 ===== *)

VerificationTest[
  ChainComplexQ /@ ChainComplex /@ { CycleGraph[ 6 ], TorusGraph[ { 4, 4 } ], CompleteGraph[ 4 ], triangulatedTorus[ 4 ], PetersenGraph[ ] },
  { True, True, True, True, True },
  TestID -> "ChainComplexQ-CliqueComplexes"
]

VerificationTest[
  ChainComplexQ @ ChainComplex @ ComplexClosure @ projectivePlane,
  True,
  TestID -> "ChainComplexQ-ProjectivePlane"
]

VerificationTest[
  ChainComplexQ @ ChainComplex[ { { { 1, 1 } }, { { 1 }, { 1 } } } ],
  False,
  TestID -> "ChainComplexQ-SquareNonzero"
]

VerificationTest[
  ChainComplexQ @ ChainComplex[ { { { 1, -1 } }, { { 1 }, { 1 } } } ],
  True,
  TestID -> "ChainComplexQ-AbstractComplex"
]

VerificationTest[
  AllTrue[ ChainComplex[ triangulatedTorus[ 4 ] ][ "BoundaryMatrices" ], MatchQ[ #, _SparseArray ] & ],
  True,
  TestID -> "ChainComplex-Sparse"
]


(* ===== Boundary maps ===== *)

(* d_1 {a, b} = b - a and d_2 {1, 2, 3} = {2, 3} - {1, 3} + {1, 2} *)
VerificationTest[
  Normal /@ { BoundaryMap[ { { 1, 2, 3 } }, 1 ], BoundaryMap[ { { 1, 2, 3 } }, 2 ] },
  { { { -1, -1, 0 }, { 1, 0, -1 }, { 0, 1, 1 } }, { { 1 }, { -1 }, { 1 } } },
  TestID -> "BoundaryMap-Triangle"
]

VerificationTest[
  With[ { tetrahedron = ComplexClosure[ { { 1, 2, 3, 4 } } ] },
    Table[ BoundaryMap[ tetrahedron, n ] == Transpose @ ComplexIncidenceMatrix[ tetrahedron, n - 1 ], { n, 3 } ] ],
  { True, True, True },
  TestID -> "BoundaryMap-IncidenceMatrixTranspose"
]

VerificationTest[
  With[ { cc = ChainComplex @ CompleteGraph[ 4 ] },
    Table[ BoundaryMap[ CochainComplex @ cc, k ] == Transpose @ BoundaryMap[ cc, k + 1 ], { k, 0, 2 } ] ],
  { True, True, True },
  TestID -> "CochainComplex-Transpose"
]

VerificationTest[
  With[ { cochains = CochainComplex @ triangulatedTorus[ 4 ] },
    Normal[ BoundaryMap[ cochains, 1 ] . BoundaryMap[ cochains, 0 ] ] == ConstantArray[ 0, { 32, 16 } ] ],
  True,
  TestID -> "CochainComplex-SquareZero"
]


(* ===== Betti numbers ===== *)

VerificationTest[
  BettiNumbers @ CycleGraph[ 6 ],
  { 1, 1 },
  TestID -> "BettiNumbers-Circle"
]

(* the square grid on the torus has no triangles: its clique complex is the graph, b_1 = E - V + 1 *)
VerificationTest[
  BettiNumbers @ TorusGraph[ { 4, 4 } ],
  { 1, 17 },
  TestID -> "BettiNumbers-TorusGraph"
]

VerificationTest[
  BettiNumbers @ triangulatedTorus[ 4 ],
  { 1, 2, 1 },
  TestID -> "BettiNumbers-TriangulatedTorus"
]

VerificationTest[
  BettiNumbers @ CompleteGraph[ 4 ],
  { 1, 0, 0, 0 },
  TestID -> "BettiNumbers-Tetrahedron"
]

VerificationTest[
  BettiNumbers @ GraphComplex[ CompleteGraph[ 4 ], 3 ],
  { 1, 0, 1 },
  TestID -> "BettiNumbers-TetrahedronBoundary"
]

VerificationTest[
  BettiNumbers @ ChainComplex[ { { { 1, -1 } } } ],
  { 0, 1 },
  TestID -> "BettiNumbers-AbstractComplex"
]

VerificationTest[
  BettiNumbers @ VietorisRipsComplex[ CirclePoints[ 8 ], 0.8 ],
  { 1, 1 },
  TestID -> "BettiNumbers-VietorisRips"
]

VerificationTest[
  eulerPoincareQ /@ ChainComplex /@ { CycleGraph[ 6 ], TorusGraph[ { 4, 4 } ], triangulatedTorus[ 5 ], PetersenGraph[ ], ComplexClosure @ projectivePlane },
  { True, True, True, True, True },
  TestID -> "BettiNumbers-EulerPoincare"
]

VerificationTest[
  BettiNumbers @ triangulatedTorus[ 4 ] == BettiNumbers @ VertexReplace[ triangulatedTorus[ 4 ], { i_, j_ } :> 10 j + i ],
  True,
  TestID -> "BettiNumbers-RelabellingInvariant"
]

VerificationTest[
  With[ { cc = ChainComplex @ triangulatedTorus[ 4 ] }, Table[ HomologyRank[ cc, k ], { k, 0, 4 } ] ],
  { 1, 2, 1, 0, 0 },
  TestID -> "HomologyRank-Torus"
]


(* ===== Integral homology ===== *)

VerificationTest[
  HomologyGroups @ projectivePlane,
  <| 0 -> { 1, { } }, 1 -> { 0, { 2 } }, 2 -> { 0, { } } |>,
  TestID -> "HomologyGroups-ProjectivePlane"
]

VerificationTest[
  Homology[ projectivePlane, 1 ],
  { 0, { 2 } },
  TestID -> "Homology-ProjectivePlane"
]

VerificationTest[
  HomologyGroups @ triangulatedTorus[ 4 ],
  <| 0 -> { 1, { } }, 1 -> { 2, { } }, 2 -> { 1, { } } |>,
  TestID -> "HomologyGroups-TorusTorsionFree"
]

VerificationTest[
  ReducedHomology @ CompleteGraph[ 4 ],
  <| 0 -> { 0, { } }, 1 -> { 0, { } }, 2 -> { 0, { } }, 3 -> { 0, { } } |>,
  TestID -> "ReducedHomology-Contractible"
]

VerificationTest[
  ReducedHomology @ GraphComplex[ CompleteGraph[ 4 ], 3 ],
  <| 0 -> { 0, { } }, 1 -> { 0, { } }, 2 -> { 1, { } } |>,
  TestID -> "ReducedHomology-Sphere"
]


(* ===== Simplicial sets ===== *)

VerificationTest[
  BettiNumbers @ SimplicialSet[ { { 1, 2, 3 } } ],
  BettiNumbers @ { { 1, 2, 3 } },
  TestID -> "SimplicialSet-Simplex"
]

(* one vertex and one loop, as a Delta-complex: d = d_0 - d_1 = 0 *)
VerificationTest[
  BettiNumbers @ SimplicialSet[ { { 1, 1 } }, "IncludeDegeneracies" -> False ],
  { 1, 1 },
  TestID -> "SimplicialSet-Circle"
]

(* the normalized complex drops the degenerate edge {1, 1} and the degenerate triangle {1, 1, 2}: an interval *)
VerificationTest[
  BettiNumbers @ SimplicialSet[ { { 1, 1, 2 } } ],
  { 1, 0 },
  TestID -> "SimplicialSet-NormalizedInterval"
]

VerificationTest[
  ChainComplexQ @ ChainComplex @ SimplicialSet[ { { 1, 2, 3, 4 }, { 1, 1, 2 } } ],
  True,
  TestID -> "SimplicialSet-SquareZero"
]

(* d_2 s_0(b) = s_0 d_1(b) forces the other loop a to be s_0(v).
   The only nondegenerate generators of the free completion are v and b. *)
VerificationTest[
  Module[{endpoints = {{1, 1}}, b = {{0}, {1}}, a = {{1}, {0}}, data, chains},
    data = SimplicialData[{{endpoints, endpoints}, {b, b, a}},
      {{{{0}, {0}}}, {{{0, 1}}, {{0, 0}}}}];
    chains = ChainComplex[data];
    {chains["Dimensions"], Normal[BoundaryMap[chains, 1]], Homology[data, 1]}
  ],
  {{1, 1}, {{0}}, {1, {}}},
  TestID -> "ChainComplex-RemovesImplicitlyForcedDegenerateLoop"
]

VerificationTest[
  Module[{endpoints = {{1, 1}}, loops = IdentityMatrix[2], data},
    data = SimplicialData[{{endpoints, endpoints}, {loops, loops, loops}},
      {{{{0}, {0}}}, {loops, ConstantArray[0, {2, 2}]}}];
    ChainComplex[data]
  ],
  $Failed,
  TestID -> "ChainComplex-RejectsInconsistentPartialSimplicialData"
]

VerificationTest[
  {ChainComplex[#]["Dimensions"], Homology[#, 0], Homology[#, 1]} & /@
    {SimplicialSet[{{1}, {2}, {3}}], SimplicialSet[{{1, 1, 1}}]},
  {{{3, 0}, {3, {}}, {0, {}}}, {{1, 0}, {1, {}}, {0, {}}}},
  TestID -> "ChainComplex-IsolatedVerticesAndNormalizedPoint"
]

(* The reduced simplicial 2-sphere has normalized ranks 1, 0, 1.
   The 0-by-1 boundary required by this chain representation is unavailable. *)
VerificationTest[
  Module[{one = {{1}}, zero = {{0}}, sphere},
    sphere = SimplicialData[{{one, one}, {one, one, one}}, {{one}, {zero, zero}}];
    MatchQ[ChainComplex[#], HoldPattern[ChainComplex[_SimplicialData]]] & /@
      {SimplicialSet[{}], sphere}
  ],
  {True, True},
  TestID -> "ChainComplex-EmptyAndInteriorZeroRanksRemainUnevaluated"
]

VerificationTest[
  Module[{one = {{1}}, row = {{1, 1}}, first = {{1}, {0}}, sphere},
    sphere = SimplicialData[{{one, one}, {row, row, row}}, {{one}, {first, first}}];
    {HomologyGroups[sphere], ReducedHomology[sphere], BettiNumbers[sphere],
      Table[Homology[sphere, k], {k, 0, 3}], Table[HomologyRank[sphere, k], {k, 0, 3}]}
  ],
  {<|0 -> {1, {}}, 1 -> {0, {}}, 2 -> {1, {}}|>,
   <|0 -> {0, {}}, 1 -> {0, {}}, 2 -> {1, {}}|>, {1, 0, 1},
   {{1, {}}, {0, {}}, {1, {}}, {0, {}}}, {1, 0, 1, 0}},
  TestID -> "Homology-SimplicialSphereWithZeroNormalizedEdgeGroup"
]

(* A nondegenerate tetrahedron has the nondegenerate triangle in its two even
   faces and the degenerate triangle in its two odd faces, giving d_3 = 2. *)
VerificationTest[
  Module[{one = {{1}}, row = {{1, 1}}, a = {{1}, {0}}, b = {{0}, {1}}, zero = {{0, 0}}, space},
    space = SimplicialData[
      {{one, one}, {row, row, row}, {b, a, b, a}},
      {{one}, {a, a}, {zero, zero, zero}}];
    {SimplicialSetQ[space], HomologyGroups[space], BettiNumbers[space]}
  ],
  {True, <|0 -> {1, {}}, 1 -> {0, {}}, 2 -> {0, {2}}, 3 -> {0, {}}|>, {1, 0, 0, 0}},
  TestID -> "Homology-SmithFactorsAboveEmptyNormalizedDegree"
]

(* ===== Dirac and Hodge on the head ===== *)

diagonalBlocks[ matrix_, dimensions_ ] := Take[ matrix, #, # ] & /@ ( Transpose[ { Most[ # ] + 1, Rest[ # ] } ] & @ Prepend[ Accumulate @ dimensions, 0 ] )

degreeLabels[ dimensions_ ] := Flatten @ MapIndexed[ ConstantArray[ First @ #2, #1 ] &, dimensions ]

diagonalWeights[ cc_ ] := ( 1 + Mod[ Range[ # ], 3 ] ) & /@ cc[ "Dimensions" ]

tridiagonalWeights[ cc_ ] := ( 3 IdentityMatrix[ #, SparseArray ] + SparseArray[ { Band[ { 1, 2 } ] -> 1, Band[ { 2, 1 } ] -> 1 }, { #, # } ] ) & /@ cc[ "Dimensions" ]

(* d^2 = 0 makes D^2 block diagonal *)
VerificationTest[
  With[ { cc = ChainComplex @ triangulatedTorus[ 4 ] },
    Table[
      With[ { laplacian = Normal @ HodgeLaplacianMatrix[ cc, weights ], labels = degreeLabels @ cc[ "Dimensions" ] },
        laplacian == laplacian Outer[ Boole[ #1 == #2 ] &, labels, labels ] ],
      { weights, { ConstantArray[ 1, # ] & /@ cc[ "Dimensions" ], diagonalWeights @ cc, tridiagonalWeights @ cc } } ] ],
  { True, True, True },
  TestID -> "HodgeLaplacian-BlockDiagonal"
]

(* D = d + d^* is self-adjoint for the inner product M = M_0 (+) M_1 (+) ... *)
VerificationTest[
  With[ { cc = ChainComplex @ ComplexClosure @ projectivePlane },
    Table[
      With[ { metric = SparseArray @ ArrayFlatten @ Table[ If[ i == j, If[ VectorQ @ weights[[ i ]], DiagonalMatrix @ weights[[ i ]], weights[[ i ]] ], 0 ], { i, Length @ weights }, { j, Length @ weights } ] },
        With[ { form = Normal[ metric . DiracBlockMatrix[ cc, weights ] ] }, form == Transpose @ form ] ],
      { weights, { diagonalWeights @ cc, tridiagonalWeights @ cc } } ] ],
  { True, True },
  TestID -> "DiracBlockMatrix-SelfAdjoint"
]

(* the unweighted limit is Nikolay's d + d^T on a complex in canonical order *)
VerificationTest[
  With[ { complex = ComplexClosure @ projectivePlane },
    { Normal @ DiracBlockMatrix @ ChainComplex @ complex == Normal @ DiracHodgeMatrix @ complex,
      Normal @ HodgeLaplacianMatrix @ ChainComplex @ complex == Normal[ DiracHodgeMatrix[ complex ] . DiracHodgeMatrix[ complex ] ] } ],
  { True, True },
  TestID -> "Dirac-UnweightedLimit"
]

VerificationTest[
  With[ { cc = ChainComplex @ triangulatedTorus[ 4 ] },
    Normal @ HodgeLaplacianMatrix[ cc, ConstantArray[ 1, # ] & /@ cc[ "Dimensions" ] ] == Normal @ HodgeLaplacianMatrix @ cc ],
  True,
  TestID -> "HodgeLaplacian-UnitWeights"
]

(* Hodge decomposition C_k = im d_(k+1) (+) im d_k^* (+) ker Delta_k: rank Delta_k = rank d_k + rank d_(k+1) *)
VerificationTest[
  With[ { cc = ChainComplex @ triangulatedTorus[ 4 ] },
    With[ { ranks = Join[ { 0 }, MatrixRank /@ cc[ "BoundaryMatrices" ], { 0 } ] },
      Table[ MatrixRank /@ diagonalBlocks[ HodgeLaplacianMatrix[ cc, weights ], cc[ "Dimensions" ] ] == Most @ ranks + Rest @ ranks,
        { weights, { diagonalWeights @ cc, tridiagonalWeights @ cc } } ] ] ],
  { True, True },
  TestID -> "HodgeDecomposition-Ranks"
]

(* harmonic chains see homology whatever the inner products *)
VerificationTest[
  Table[
    With[ { cc = ChainComplex @ complex }, { BettiVector @ cc, BettiVector[ cc, diagonalWeights @ cc ], BettiVector[ cc, tridiagonalWeights @ cc ] } == ConstantArray[ BettiNumbers @ cc, 3 ] ],
    { complex, { CycleGraph[ 6 ], TorusGraph[ { 4, 4 } ], triangulatedTorus[ 4 ], PetersenGraph[ ], ComplexClosure @ projectivePlane } } ],
  { True, True, True, True, True },
  TestID -> "BettiVector-HarmonicChains"
]

VerificationTest[
  { BettiVector @ CycleGraph[ 6 ], BettiVector @ triangulatedTorus[ 4 ], BettiVector @ SimplicialSet[ { { 1, 2, 3 } } ] },
  { { 1, 1 }, { 1, 2, 1 }, { 1, 0, 0 } },
  TestID -> "BettiVector-Adapters"
]

EndTestSection[]
