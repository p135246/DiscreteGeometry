BeginTestSection["ReidemeisterTorsionTests"]

VerificationTest[
  ReidemeisterTorsion[ChainComplex[{{{0, 3}, {2, 1}}}]],
  -1/6,
  TestID -> "ReidemeisterTorsion-InverseDeterminantOfFirstBoundary"
]

(* The adapted degree-one basis is ((-15, 10), (1, 0)), of determinant -10. *)
VerificationTest[
  With[{boundaries = {{{2, 3}}, {{-15}, {10}}}},
    ReidemeisterTorsion[ChainComplex[#]] & /@ {boundaries, SparseArray /@ boundaries}],
  {-5, -5},
  TestID -> "ReidemeisterTorsion-ImageAndLiftBasesDenseAndSparse"
]

(* The first nonzero outgoing column is column two. The successive determinant
   factors in degrees 0, 1 and 2 are 2, 3 and 1. *)
VerificationTest[
  ReidemeisterTorsion[ChainComplex[{{{0, 2}}, {{3}, {0}}}]],
  3/2,
  TestID -> "ReidemeisterTorsion-NonleadingPivotAndParity"
]

VerificationTest[
  With[{z = Exp[2 Pi I/7]}, Table[
    RootReduce[(z^j - 1) (z^(j r) - 1)
      ReidemeisterTorsion[ChainComplex[{{{z^j - 1}}, {{0}}, {{z^(j r) - 1}}}]]],
    {r, {1, 4}}, {j, 1, 3}]],
  ConstantArray[1, {2, 3}],
  TestID -> "ReidemeisterTorsion-ExactLensSpacesOverNontrivialCharacters"
]

VerificationTest[
  ReidemeisterTorsion[ChainComplex[{SparseArray[{{5}}], SparseArray[{}, {1, 0}]}]],
  1/5,
  TestID -> "ReidemeisterTorsion-ZeroTopChainGroup"
]

VerificationTest[
  ReidemeisterTorsion[ChainComplex[{{{1, 0}}, {{1/10^100}, {1}}}]],
  $Failed, {ReidemeisterTorsion::chain},
  TestID -> "ReidemeisterTorsion-RejectsExactNonzeroComposite"
]

VerificationTest[
  ReidemeisterTorsion[ChainComplex[{{{0}}}]],
  $Failed, {ReidemeisterTorsion::hom},
  TestID -> "ReidemeisterTorsion-RejectsNonacyclicComplex"
]

VerificationTest[
  Quiet[ReidemeisterTorsion[ChainComplex[#]] & /@
    {{}, {{{1}}, IdentityMatrix[2]}, {{{0.5}}}, {{{Pi}}}, {{{Global`symbolicEntry}}}}, ReidemeisterTorsion::chain],
  ConstantArray[$Failed, 5],
  TestID -> "ReidemeisterTorsion-RejectsMissingDimensionsAndUnsupportedCoefficients"
]

EndTestSection[]
