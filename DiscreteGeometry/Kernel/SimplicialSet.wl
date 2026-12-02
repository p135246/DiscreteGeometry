(* ::Package:: *)
Package["WolframInstitute`DiscreteGeometry`"]

PackageExport["SimplicialData"]
PackageExport["SimplicialSet"]
PackageExport["SimplicialSetQ"]
PackageExport["DeltaComplexQ"]
PackageExport["SimplicialComplexQ"]
PackageScope[simplicialGenerators]
PackageScope[simplicialBlockShapesQ]

(* ::Section:: *)
(* Simplicial set *)

SimplicialData::invalid = "Invalid input data";

Options[SimplicialSet] = {"IncludeDegeneracies" -> True, "FlattenMultiplicities" -> True};

(* SimplicialData is determined by a collection of face maps
        { d_j^k: X_k -> X_(k-1) | j=0,...,k; k=1,...,d }
   and degeneracy maps
        { s_j^k: X_k -> X_(k+1) | j=0,...,k; k=0,...,d-1 }
   represented by sparse arrays and organized by the dimension k=1,...,d as follows:
        - faceBlocks: { {d^1_0, d^1_1}, {d^2_0, d^2_1, d^2_2}, ..., {d^d_0, ..., d^d_d}}
        - degeneracyBlocks: {{s^0_0}, {s^1_0, s^1_1}, ..., {s^(d-1)_0, ..., s^(d-1)_(d-1)}}
   SimplicialData constructor only checks that the provided face maps have the correct dimensions
        (n_0, n_1), (n_1, n_2), ..., (n_(d-1), n_d),
   and similarly for degeneracy maps with the dimensions transposed.
    *)
SimplicialData[{}, {}] := SimplicialData[{}, {}, {}]

SimplicialData[faceBlocks_List, degeneracyBlocks_List] :=
  Module[{sizes, dimensions},
    sizes = Cases[faceBlocks, {first_, ___} :> Dimensions[first]];
    If[Length[sizes] === Length[faceBlocks] && MatchQ[sizes, {{_Integer, _Integer} ..}],
      dimensions = Prepend[Last /@ sizes, sizes[[1, 1]]];
      If[simplicialBlockShapesQ[dimensions, faceBlocks, degeneracyBlocks],
        Return[SimplicialData[dimensions, faceBlocks, degeneracyBlocks]]
      ]
    ];
    Message[SimplicialData::invalid];
    $Failed
  ]

simplicialMatrixShapeQ[block_, shape_] :=
  MatchQ[block, _List | _SparseArray] && MatrixQ[block] && Dimensions[block] === shape

simplicialBlockShapesQ[dimensions_List, faces_List, degeneracies_List] :=
  MatchQ[dimensions, {(_Integer?NonNegative) ...}] &&
    Length[faces] === Max[0, Length[dimensions] - 1] &&
    Length[degeneracies] === Length[faces] &&
    AllTrue[Range[Length[faces]], k |-> With[{shape = dimensions[[k ;; k + 1]]},
      ListQ[faces[[k]]] && Length[faces[[k]]] === k + 1 &&
      ListQ[degeneracies[[k]]] && Length[degeneracies[[k]]] === k &&
      AllTrue[faces[[k]], simplicialMatrixShapeQ[#, shape] &] &&
      AllTrue[degeneracies[[k]], simplicialMatrixShapeQ[#, Reverse[shape]] &]
    ]]

simplicialBlockShapesQ[___] := False

(* Close the supplied vertex words under deleting entries. Adjacent equal entries
   mark the degeneracies present in this finite collection. *)
SimplicialSet[input: {___List}, OptionsPattern[]] := 
  Module[{filteredInput, givenSimplices, d, faceAndDegeneracyBlocks, faceBlocks, degeneracyBlocks, includeDegeneracies, flattenMultiplicities},
    (* Filter out empty subsets *)
    filteredInput = DeleteCases[input, {}];
    
    (* Early exit if nothing is left *)
    If[filteredInput === {},
      Return[SimplicialData[{}, {}, {}]]
    ];
    
    includeDegeneracies = OptionValue["IncludeDegeneracies"];
    flattenMultiplicities = OptionValue["FlattenMultiplicities"];

    (* Label given simplices and group them by their dimension:
        { d -> <| simplex1 -> {1}, simplex2 -> {2}, ... |>, d-1 -> ... } *)
    givenSimplices = Normal[
      Merge[Catenate] @* MapIndexed[Rule] /@
        KeySortBy[Minus]@
          Merge[{#, AssociationMap[Function[x, {}], Range[0, Max[Keys[#], 0]]]}, First] &@
            KeySelect[# >= 0 &]@
              GroupBy[(Length[#] - 1) &]@
                If[flattenMultiplicities, DeleteDuplicates[filteredInput], filteredInput]
    ];

    (* Handle edge cases: no simplices or only 0-simplices *)
    d = Length[givenSimplices];
    Which[
      d == 0, 
        Return[SimplicialData[{}, {}, {}]],
      d == 1,
        Return[SimplicialData[{Max[Values[Last[First[givenSimplices]]]]}, {}, {}]]
    ];

    (* Construct face and degeneracy matrices by folding over pairs of dimensions (d, d-1)
       and inductively completing the Delta-set by adding induced boundaries. *)
    faceAndDegeneracyBlocks = FoldPairList[determineFaceAndDegeneracyBlocks[#1, #2, includeDegeneracies] &, givenSimplices];

    (* { { d^1_0, d^1_1 }, ..., { d^d_0,...,d^d_(d+1) } } *) 
    faceBlocks = Reverse @ faceAndDegeneracyBlocks[[All,1]]; 
    (* { { s^0_0 }, ..., { s^(d-1)_0,...,s^(d-1)_(d-1) } } *)
    degeneracyBlocks = Reverse @ faceAndDegeneracyBlocks[[All,2]];

    SimplicialData[faceBlocks, degeneracyBlocks]
  ]

determineFaceAndDegeneracyBlocks[simplices_, faces_, includeDegeneracies_: True] := 
  Module[{labeledSimplices, k, labeledFaces, maxFaceLabel, maxDeclaredFaceLabel, maxSimplexLabel, boundaryRules},
    k = First[simplices]; (* Simplex dimension *)
    labeledSimplices = Last[simplices]; (* Labeled k-simplices *)
    labeledFaces = Last[faces];  (* Labeled (k-1)-simplices (faces) *)
    If[Length[labeledSimplices] === 0, Return[{{}, {}, k - 1 -> labeledFaces}]];
    maxSimplexLabel = Max[labeledSimplices];
    maxDeclaredFaceLabel = maxFaceLabel = Max[labeledFaces, 0];
    (* Constructs d^k_i : {k-simplex label, (i+1)-th face label} -> True|False (degeneracy)
    for each face-relation, grouped by i. If includeDegeneracies is False, all values are False. *)
    boundaryRules = Table[Flatten[KeyValueMap[{simplex, simplexLabels}|->
        (Thread[Tuples[{simplexLabels, #}] -> 
          includeDegeneracies && i <= k && simplex[[i]] === simplex[[i + 1]]]) &@
        First[Lookup[labeledFaces, {#},
          AssociateTo[labeledFaces, # -> {++maxFaceLabel}];
          {maxFaceLabel}]] &@ Drop[simplex, {i}],
        labeledSimplices], 1],
      {i, 1, k + 1}];
    (* Converts into block matrices { { d^k_0,...,d^k_(k+1) }, { s^(k-1)_0,...,s^(k-1)_(k-1) } } *)
    {{SparseArray[#, {maxFaceLabel, maxSimplexLabel}]& @* Map[Reverse@First[#] -> 1 &] /@ boundaryRules,
      SparseArray[#, {maxSimplexLabel, maxFaceLabel}]& @* Map[Boole] /@ Most[boundaryRules]},
      k - 1 -> labeledFaces}
  ]

(* ::Subsection:: *)
(* Properties of simplicial set *)

sd_SimplicialData[prop_String, args___] := SimplicialDataProps[sd, prop, args];

SimplicialDataProps[SimplicialData[dimensions_, _, _], "Dimension", ___] := Length[dimensions] - 1;
SimplicialDataProps[SimplicialData[dimensions_, _, _], "Dimensions", ___] := dimensions;

(* Face maps in different formats *)
SimplicialDataProps[SimplicialData[_, faceBlocks_, _], "FaceBlocks", ___] := faceBlocks;

SimplicialDataProps[SimplicialData[dimensions_, faceBlocks_, _], "FaceMapsBlocks", ___] := 
  With[{d = Length[dimensions] - 1}, Table[faceBlocks[[Max[k, 1];;d, k + 1]], {k, 0, d}]];

SimplicialDataProps[SimplicialData[dimensions_, faceBlocks_, _], "FaceMaps", ___] := 
  Module[ {d, totalDim, offsets},
    d = Length[dimensions] - 1;
    If[d < 0, Return[{SparseArray[{}, {0, 0}]}]];
    totalDim = Total[dimensions];
    offsets = Accumulate[Prepend[Most[dimensions], 0]];
    Table[ Module[{matrix = SparseArray[{}, {totalDim, totalDim}],
      blocks = faceBlocks[[ Max[k, 1];;d, k + 1 ]]},
      MapIndexed[{block, i} |-> (matrix = insertSparseArrayAt[matrix, block, 
        {offsets[[Max[k,1] + First[i] - 1]], offsets[[Max[k,1] + First[i]]]}]), blocks];
      matrix
    ], {k, 0, d}]
  ];

(* Degeneracy maps in different formats *)
SimplicialDataProps[SimplicialData[_, _, degeneracyBlocks_], "DegeneracyBlocks", ___] := degeneracyBlocks;

SimplicialDataProps[SimplicialData[dimensions_, _, degeneracyBlocks_], "DegeneracyMapsBlocks", ___] := 
  With[{d = Length[dimensions] - 1}, Table[degeneracyBlocks[[k;;d, k]], {k, 1, d}]];

SimplicialDataProps[SimplicialData[dimensions_, _, degeneracyBlocks_], "DegeneracyMaps", ___] := 
  Module[ {d, totalDim, offsets},
    d = Length[dimensions] - 1;
    If[d < 0, Return[{SparseArray[{}, {0, 0}]}]];
    totalDim = Total[dimensions];
    offsets = Accumulate[Prepend[Most[dimensions], 0]];
    Table[Module[{matrix = SparseArray[{}, {totalDim, totalDim}],
      blocks = degeneracyBlocks[[k;;d, k]]},
      MapIndexed[{block, i} |-> (matrix = insertSparseArrayAt[matrix, block, 
        {offsets[[ k + First[i]]], offsets[[ k + First[i] - 1]]}]), blocks];
      matrix
    ], {k, 1, d}]
  ];
    
insertSparseArrayAt[target_SparseArray, source_SparseArray, {rowOffset_, colOffset_}] :=
  Module[{sourceRules = Most[ArrayRules[source]], shiftedRules},
    shiftedRules = ({#[[1, 1]] + rowOffset, #[[1, 2]] + colOffset} -> #[[2]]) & /@ sourceRules;
    SparseArray[Join[Most[ArrayRules[target]], shiftedRules], Dimensions[target]]
  ];

SimplicialDataProps[_, "Properties", ___] := {
	"Dimensions", "Dimension", 
	"FaceBlocks", "FaceMapsBlocks", "FaceMaps",
	"DegeneracyBlocks", "DegeneracyMapsBlocks", "DegeneracyMaps"
};

(* ::Subsection:: *)
(* Rendering of simplicial data *)

SimplicialData /: MakeBoxes[sd : HoldPattern[SimplicialData[dimensions_, faceBlocks_, degeneracyBlocks_]], form_] :=
    BoxForm`ArrangeSummaryBox[
      "SimplicialData",
      sd,
      None,
      {
        {BoxForm`SummaryItem[{"Dimension:  ", Length[dimensions] - 1}]},
        {BoxForm`SummaryItem[{"Simplices:  ", dimensions}]}
      },
      {},
      form,
      "Interpretable" -> Automatic
  ]

(* ::Subsection:: *)
(* Additional functions *)

Options[SimplicialSetQ] = {"AllowImplicitDegeneracies" -> True};

SimplicialSetQ[sd : SimplicialData[_, _, _], OptionsPattern[]] :=
  simplicialGenerators[sd, OptionValue["AllowImplicitDegeneracies"]] =!= $Failed

SimplicialSetQ[_, OptionsPattern[]] := False

(* Return the nondegenerate generators of the free completion in each
   stored degree. $Failed means that no such presentation is valid. *)
simplicialGenerators[SimplicialData[dimensions_, faceBlocks_, degeneracyBlocks_], allowImplicit_] :=
  Module[{faces, degeneracies},
    If[!simplicialBlockShapesQ[dimensions, faceBlocks, degeneracyBlocks], Return[$Failed]];
    If[dimensions === {}, Return[{}]];
    faces = Map[setMapTargets, faceBlocks, {2}];
    degeneracies = Map[setMapTargets[#, True] &, degeneracyBlocks, {2}];
    If[!FreeQ[{faces, degeneracies}, $Failed] || !simplicialFaceIdentitiesQ[faces], Return[$Failed]];
    Which[
      FreeQ[degeneracies, 0],
        If[simplicialDegeneracyIdentitiesQ[degeneracies] && simplicialMixedIdentitiesQ[faces, degeneracies],
          simplicesOutsideImages[dimensions, Flatten /@ degeneracies], $Failed],
      !TrueQ[allowImplicit], $Failed,
      (* A semisimplicial set embeds into its free degeneracy completion. *)
      AllTrue[Flatten[degeneracies], # === 0 &], Range /@ dimensions,
      True, implicitSimplexGenerators[dimensions, faces, degeneracies]
    ]
  ]

simplicesOutsideImages[dimensions_, images_] :=
  Prepend[MapThread[Complement, {Range /@ Rest[dimensions], images}], Range[First[dimensions]]]

DeltaComplexQ[SimplicialData[dimensions_, faceBlocks_, degeneracyBlocks_]] :=
  simplicialBlockShapesQ[dimensions, faceBlocks, degeneracyBlocks] &&
    AllTrue[Flatten[degeneracyBlocks, 1], zeroBasedBlock[#]["NonzeroValues"] === {} &] &&
    With[{faces = Map[setMapTargets, faceBlocks, {2}]},
      FreeQ[faces, $Failed] && simplicialFaceIdentitiesQ[faces]
    ]

DeltaComplexQ[_] := False

zeroBasedBlock[block_] := SparseArray[block, Dimensions[block], 0]

(* Entry x is the target of simplex x. A zero represents a missing image
   only when a partially specified map is allowed. *)
setMapTargets[block_, allowMissing_ : False] :=
  Module[{matrix = zeroBasedBlock[block], positions, columns, targets},
    positions = matrix["NonzeroPositions"];
    columns = Last /@ positions;
    If[!MatchQ[matrix["NonzeroValues"], {1 ...}] || !DuplicateFreeQ[columns],
      Return[$Failed]
    ];
    targets = ConstantArray[0, Last[Dimensions[matrix]]];
    If[!allowMissing && Length[columns] =!= Length[targets], Return[$Failed]];
    If[columns =!= {}, targets[[columns]] = First /@ positions];
    targets
  ]

(* An occurrence {i, x, y} records s_i(x) = y, with one-based i.
   Each face of y forces a lower occurrence or a retraction identity. *)
forcedFaceDegeneracies[faces_, k_, {i_, x_, y_}] :=
  With[{boundary = faces[[k, All, y]]},
    If[boundary[[{i, i + 1}]] =!= {x, x}, Throw[$Failed, implicitSimplexGenerators]];
    Join[
      Table[{i - 1, faces[[k - 1, j, x]], boundary[[j]]}, {j, i - 1}],
      Table[{i, faces[[k - 1, j - 1, x]], boundary[[j]]}, {j, i + 2, k + 1}]
    ]
  ]

(* The normal form is the generator's index and an ordinal surjection onto
   its degree. Applying s_i repeats the i-th entry of that surjection. *)
degeneracyNormalForm[lowerForms_, {i_, x_, y_}] :=
  With[{form = lowerForms[[x]]},
    {First[form], Insert[Last[form], Last[form][[i]], i]}
  ]

implicitSimplexGenerators[dimensions_, faces_, degeneracies_] := Catch[
  Module[{relations, forced, forms, candidates, choices},
    relations = Table[
      Join @@ Table[
        MapIndexed[If[#1 === 0, Nothing, {i, First[#2], #1}] &, degeneracies[[k, i]]],
        {i, k}],
      {k, Length[faces]}];

    Do[
      forced = Catenate[forcedFaceDegeneracies[faces, k, #] & /@ relations[[k]]];
      If[k > 1, relations[[k - 1]] = Union[relations[[k - 1]], forced]],
      {k, Length[faces], 1, -1}];

    forms = Table[{x, {1}}, {x, First[dimensions]}];
    Do[
      candidates = GroupBy[relations[[k]], Last -> (degeneracyNormalForm[forms, #] &)];
      forms = Table[
        choices = Lookup[candidates, y, {}];
        Which[
          choices === {}, {y, Range[k + 1]},
          SameQ @@ choices, First[choices],
          True, Throw[$Failed, implicitSimplexGenerators]],
        {y, dimensions[[k + 1]]}];
      If[!DuplicateFreeQ[forms], Throw[$Failed, implicitSimplexGenerators]],
      {k, Length[faces]}];
    simplicesOutsideImages[dimensions, Map[Last, relations, {2}]]
  ],
  implicitSimplexGenerators
]

(* Composition of set maps is indexing their target vectors. k indexes the
   block between X_(k-1) and X_k; operator indices here are one-based. *)
simplicialFaceIdentitiesQ[faces_] := And @@ Flatten[Table[
  faces[[k, i]][[faces[[k + 1, j]]]] === faces[[k, j - 1]][[faces[[k + 1, i]]]],
  {k, Length[faces] - 1}, {i, k + 1}, {j, i + 1, k + 2}
]]

simplicialDegeneracyIdentitiesQ[degeneracies_] := And @@ Flatten[Table[
  degeneracies[[k + 1, j]][[degeneracies[[k, i]]]] ===
    degeneracies[[k + 1, i]][[degeneracies[[k, j - 1]]]],
  {k, Length[degeneracies] - 1}, {i, k}, {j, i + 1, k + 1}
]]

simplicialMixedIdentitiesQ[faces_, degeneracies_] :=
  And @@ Flatten[Table[
    With[{targets = degeneracies[[k, j]], identity = Range[Length[degeneracies[[k, j]]]]},
      faces[[k, j]][[targets]] === identity && faces[[k, j + 1]][[targets]] === identity
    ],
    {k, Length[faces]}, {j, k}
  ]] && And @@ Flatten[Table[
    faces[[k + 1, j]][[degeneracies[[k + 1, i + 1]]]] ===
      degeneracies[[k, i]][[faces[[k, j]]]] &&
    faces[[k + 1, i + 2]][[degeneracies[[k + 1, j]]]] ===
      degeneracies[[k, j]][[faces[[k, i + 1]]]],
    {k, Length[faces] - 1}, {i, k}, {j, i}
  ]]

SimplicialComplexQ[sd : SimplicialData[_, faceBlocks_, _]] :=
  DeltaComplexQ[sd] &&
    Module[ {totalFace, kSimplexCount, totalBoundary, elements},
        AllTrue[ Range[ Length[faceBlocks] ], { k } |-> (
            kSimplexCount = Last @ Dimensions[ First @ faceBlocks[[k]] ];
            totalFace = Total[zeroBasedBlock /@ faceBlocks[[k]]];
            totalBoundary = If[ k == 1, totalFace, totalBoundary = totalBoundary . totalFace ];
            elements = (Sort @* Flatten @* (totalBoundary[[All, #]]["NonzeroPositions"]&)) /@ Range[kSimplexCount]; 

            And[
                (* Check that each k-simplex has k+1 unique faces *) 
                AllTrue[ Range[kSimplexCount], totalFace[[All, #]]["NonzeroValues"] === ConstantArray[1, k+1]& ],

                (* Check that each k-simplex has boundary consisting of a unique combination of k+1 elements  *) 
                AllTrue[ elements , Length[#] === k + 1& ],
                Length @ Union[elements] === kSimplexCount 
            ] )
        ]
    ]

SimplicialComplexQ[_] := False
