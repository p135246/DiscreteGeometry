Package["WolframInstitute`DiscreteGeometry`"]

PackageExport[ReidemeisterTorsion]

ReidemeisterTorsion::chain = "The boundary matrices must have compatible dimensions and exact algebraic entries, and consecutive boundary maps must compose to zero.";
ReidemeisterTorsion::hom = "The chain complex has nonzero homology. A scalar Reidemeister torsion then requires a choice of homology bases.";

torsionCoefficientQ[x_] := NumericQ[x] && Precision[x] === Infinity && TrueQ[Element[x, Algebraics]]

(* The original columns at the leading positions of the reduced rows form an image basis. *)
torsionColumnPivots[m_] := Cases[
  FirstPosition[#, Except[0], Missing[], {1}, Heads -> False] & /@
    Map[RootReduce, RowReduce[m], {2}], {j_} :> j]

(* In degree k the adapted basis consists of the incoming image columns, followed by
   the coordinate vectors that lift the outgoing image basis. Expanding along these
   coordinate vectors leaves the complementary minor with the indicated row sign. *)
torsionBasisDeterminant[incoming_, dimension_, liftIndices_, imageIndices_] :=
  With[{rows = Complement[Range[dimension], liftIndices]},
    Signature[Join[rows, liftIndices]] If[imageIndices === {}, 1, Det[incoming[[rows, imageIndices]]]]]

ReidemeisterTorsion[ChainComplex[boundaries_List]] := Module[
  {shapes = Dimensions /@ boundaries, matrices, dimensions, pivots, determinants},
  If[!MatchQ[shapes, {{_Integer, _Integer} ..}] ||
      (Last /@ Most[shapes]) =!= (First /@ Rest[shapes]) ||
      !AllTrue[boundaries, MatrixQ[#, torsionCoefficientQ] &],
    Message[ReidemeisterTorsion::chain]; Return[$Failed]
  ];
  matrices = Map[RootReduce, Normal /@ boundaries, {3}];
  If[!AllTrue[Partition[matrices, 2, 1], Function[pair,
      MemberQ[Flatten[Dimensions /@ pair], 0] || AllTrue[Flatten[Dot @@ pair], RootReduce[#] === 0 &]]],
    Message[ReidemeisterTorsion::chain]; Return[$Failed]
  ];
  dimensions = Prepend[Last /@ shapes, shapes[[1, 1]]];
  pivots = Join[{{}}, MapThread[If[MemberQ[#2, 0], {}, torsionColumnPivots[#1]] &, {matrices, shapes}], {{}}];
  If[Most[Length /@ pivots] + Rest[Length /@ pivots] =!= dimensions,
    Message[ReidemeisterTorsion::hom]; Return[$Failed]
  ];
  determinants = MapThread[torsionBasisDeterminant, {Append[matrices, {}], dimensions, Most[pivots], Rest[pivots]}];
  RootReduce[Product[determinants[[k]]^((-1)^k), {k, Length[determinants]}]]
]
