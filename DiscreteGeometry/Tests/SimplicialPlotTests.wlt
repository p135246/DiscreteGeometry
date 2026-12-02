Needs["WolframInstitute`DiscreteGeometry`"];

VerificationTest[
  With[{g = SimplicialIncidenceGraph[SimplicialSet[{{1,1}}, "IncludeDegeneracies" -> False]]},
    {Sort[VertexList[g]], Sort[EdgeList[g]]}],
  {{{0,1},{1,1}}, {DirectedEdge[{1,1},{0,1},{"Face",0}], DirectedEdge[{1,1},{0,1},{"Face",1}]}},
  TestID -> "SimplicialIncidenceGraph-KeepsTwoLoopFaces"
]

VerificationTest[
  With[{g = SimplicialIncidenceGraph[SimplicialSet[{{1,1}}]]},
    {VertexCount[g], EdgeCount[g], MemberQ[EdgeList[g], DirectedEdge[{0,1},{1,1},{"Degeneracy",0}]]}],
  {2,3,True}, TestID -> "SimplicialIncidenceGraph-IndexedDegeneracyPointsUp"
]

VerificationTest[
  With[{g = SimplicialIncidenceGraph[SimplicialSet[{{1},{2},{3}}], VertexLabels -> None]},
    {VertexCount[g], EdgeCount[g], VertexLabels /. Options[g, VertexLabels]}],
  {3,0,{None}}, TestID -> "SimplicialIncidenceGraph-IsolatedVerticesAndOptions"
]

VerificationTest[
  With[{sd = SimplicialSet[{{1,1}}, "IncludeDegeneracies" -> False]},
    {Head[SimplicialGluingDiagram[sd]], Head[SimplicialGluingDiagram[SimplicialIncidenceGraph[sd]]]}],
  {Graphics,Graphics}, TestID -> "SimplicialGluingDiagram-LoopFromDataAndGraph"
]

VerificationTest[
  With[{sd = SimplicialSet[{{1,2,3},{4,5},{6}}]},
    With[{a = SimplicialGluingDiagram[sd], b = SimplicialGluingDiagram[SimplicialIncidenceGraph[sd]]},
      {Head[a], Count[a,_Polygon,Infinity], Count[a,_Inset,Infinity], a === b}]],
  {Graphics,1,1,True}, TestID -> "SimplicialGluingDiagram-TriangleAndSeparateEdgeAndPoint"
]

VerificationTest[
  With[{one = {{1}}, row = {{1,1}}, first = {{1},{0}}},
    With[{sd = SimplicialData[{{one,one},{row,row,row}},{{one},{first,first}}]},
      Count[SimplicialGluingDiagram[sd], Row[{"collapse to ",_}],Infinity]]],
  3, TestID -> "SimplicialGluingDiagram-ThreeSidesCollapsedToOneVertex"
]

VerificationTest[
  {Quiet[SimplicialGluingDiagram[Graph[{1->2}]],SimplicialGluingDiagram::data],
   Quiet[SimplicialGluingDiagram[SimplicialSet[{{0,1,2,3}}]],SimplicialGluingDiagram::dim]},
  {$Failed,$Failed}, TestID -> "SimplicialGluingDiagram-RejectsUntaggedGraphAndDimensionThree"
]

VerificationTest[
  Module[{sd, g, rebuilt},
    sd = SimplicialSet[Select[Tuples[{0,1},3], OrderedQ]];
    g = SimplicialIncidenceGraph[sd]; rebuilt = SimplicialData[g];
    {rebuilt["Dimensions"], And @@ (Normal[sd[#]] === Normal[rebuilt[#]] & /@
        {"FaceMaps", "DegeneracyMaps"}), HomologyGroups[rebuilt] === HomologyGroups[sd],
     SimplicialSetQ[rebuilt, "AllowImplicitDegeneracies" -> False]}],
  {{2,3,4},True,True,True}, TestID -> "SimplicialData-IncidenceGraphRecoversEveryOperator"
]

VerificationTest[
  With[{sd = SimplicialSet[{{1,1}}, "IncludeDegeneracies" -> False]},
    With[{g = SimplicialIncidenceGraph[sd]},
      {Homology[SimplicialData[g],1], Quiet[SimplicialData[EdgeDelete[g,First[EdgeList[g]]]],SimplicialData::invalid]}]],
  {{1,{}},$Failed}, TestID -> "SimplicialData-IncidenceGraphLoopAndMissingFace"
]
