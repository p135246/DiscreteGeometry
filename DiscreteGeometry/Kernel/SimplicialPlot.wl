(* ::Package:: *)
Package["WolframInstitute`DiscreteGeometry`"]

PackageExport[SimplicialIncidenceGraph]
PackageExport[SimplicialGluingDiagram]

Options[SimplicialIncidenceGraph] = Options[Graph]
Options[SimplicialGluingDiagram] = Options[Graphics]

SimplicialIncidenceGraph::data = "The simplex counts and incidence blocks must have matching dimensions.";
SimplicialGluingDiagram::data = "A consistent simplicial presentation or its indexed incidence graph is required.";
SimplicialGluingDiagram::dim = "The presentation has nondegenerate simplices above dimension two.";

simplexVertices[ranks_] := Catenate[MapIndexed[
  Function[{size, degree}, Table[{First[degree] - 1, j}, {j, size}]], ranks]]

operatorEdges[blocks_, kind_] := Flatten[Table[
  With[{degrees = If[kind === "Face", {k, k - 1}, {k - 1, k}], matrix = blocks[[k, i]]},
    DirectedEdge[{First[degrees], Last[#]}, {Last[degrees], First[#]}, {kind, i - 1}] & /@
      SparseArray[matrix, Dimensions[matrix], 0]["NonzeroPositions"]],
  {k, Length[blocks]}, {i, Length[blocks[[k]]]}]]

operatorLabel[edge_] := With[{tag = edge[[3]], n = edge[[1, 1]]},
  edge -> Placed[Subscript[If[First[tag] === "Face", "d", "s"], Last[tag]], (Last[tag] + 1)/(n + 2)]]

SimplicialIncidenceGraph[SimplicialData[ranks_, faces_, degeneracies_], opts : OptionsPattern[]] := Module[
  {vertices, edges, coordinates, rowOffset},
  If[!simplicialBlockShapesQ[ranks, faces, degeneracies], Message[SimplicialIncidenceGraph::data]; Return[$Failed]];
  vertices = simplexVertices[ranks];
  edges = Join[operatorEdges[faces, "Face"], operatorEdges[degeneracies, "Degeneracy"]];
  (* A single cell in each grade would otherwise yield a vertical drawing of zero width. *)
  rowOffset = If[Max[ranks, 0] === 1, 1, 0];
  coordinates = If[vertices =!= {} && FilterRules[Flatten[{opts}], {VertexCoordinates, GraphLayout}] === {},
    {VertexCoordinates -> ({#[[2]] - (ranks[[#[[1]] + 1]] + 1)/2 + rowOffset #[[1]], #[[1]]} & /@ vertices)}, {}];
  EdgeTaggedGraph[vertices, edges, opts, Sequence @@ coordinates,
    VertexLabels -> "Name", EdgeLabels -> (operatorLabel /@ edges)]
]

(* In a graph presentation both the degree and the within-degree cell index
   are part of the vertex name. Each operator has its own edge tag. *)
validOperatorEdgeQ[DirectedEdge[{r_, _}, {s_, _}, {kind_, i_Integer}]] := Switch[kind,
  "Face", r === s + 1 && 0 <= i <= r,
  "Degeneracy", s === r + 1 && 0 <= i <= r,
  _, False]
validOperatorEdgeQ[_] := False

incidenceData[g_Graph] := Module[{vertices = Sort[VertexList[g]], edges = EdgeList[g], ranks, entries, block},
  If[vertices === {}, Return[SimplicialData[{}, {}, {}]]];
  If[!MatchQ[vertices, {{_Integer?NonNegative, _Integer?Positive} ..}], Return[$Failed]];
  ranks = Length /@ GatherBy[vertices, First];
  If[vertices =!= simplexVertices[ranks] || !AllTrue[edges, validOperatorEdgeQ] || !DuplicateFreeQ[edges], Return[$Failed]];
  entries = GroupBy[edges, Function[e, {Max[e[[1, 1]], e[[2, 1]]], e[[3]]}] ->
    Function[e, {e[[2, 2]], e[[1, 2]]} -> 1]];
  block[k_, kind_, i_, shape_] := SparseArray[Lookup[entries, Key[{k, {kind, i}}], {}], shape];
  SimplicialData[ranks,
    Table[block[k, "Face", i, ranks[[k ;; k + 1]]], {k, Length[ranks] - 1}, {i, 0, k}],
    Table[block[k, "Degeneracy", i, Reverse[ranks[[k ;; k + 1]]]], {k, Length[ranks] - 1}, {i, 0, k - 1}]]
]

SimplicialData[g_Graph] := With[{sd = incidenceData[g]},
  If[sd === $Failed || !SimplicialSetQ[sd], Message[SimplicialData::invalid]; $Failed, sd]]

cellLabel[{k_, j_}] := Subscript[{"v", "e", "t"}[[k + 1]], j]

(* Each copy of a triangle is drawn in vertex order 0,1,2. A side points
   from d1(e) to d0(e), so equally named arrows specify the gluing map. *)
triangleChart[t_, face_, edgeGenerators_] := Module[{corners, center, edges, vertices, sides, labels},
  corners = {{0, 0}, {1, 0}, {1/2, Sqrt[3]/2}};
  center = Mean[corners];
  edges = Table[face[t, i], {i, 0, 2}];
  vertices = {face[edges[[3]], 1], face[edges[[3]], 0], face[edges[[1]], 0]};
  sides = Table[With[{points = Delete[corners, i], edge = edges[[i]]},
    With[{mid = Mean[points], nondegenerate = MemberQ[edgeGenerators, Last[edge]]},
      {If[nondegenerate,
          {GrayLevel[.55], Line[points], GrayLevel[.18],
           Arrow[{.70 First[points] + .30 Last[points], .30 First[points] + .70 Last[points]}]},
          {Dashed, Line[points]}],
       Text[If[nondegenerate, cellLabel[edge], Row[{"collapse to ", cellLabel[face[edge, 0]]}]],
         mid + .12 Normalize[mid - center], {-Sign[First[mid - center]], 0}]}]], {i, 3}];
  labels = MapThread[Text[cellLabel[#1], #2 + .12 Normalize[#2 - center]] &, {vertices, corners}];
  {FaceForm[RGBColor[.91,.95,.98]], EdgeForm[None], Polygon[corners],
   GrayLevel[.18], Arrowheads[.026], sides, PointSize[.017], Point[corners], labels,
   Text[Style[cellLabel[t], 14, Bold], center]}
]

realizationGraph[vertices_, edges_, face_] := EdgeTaggedGraph[vertices,
  (DirectedEdge[face[#, 1], face[#, 0], cellLabel[#]] & /@ edges),
  VertexLabels -> (Rule[#, cellLabel[#]] & /@ vertices), EdgeLabels -> "EdgeTag"]

renderGluing[g_, sd_, opts___] := Module[{generators, degree, target, face, vertices, edges, triangles,
    usedEdges, usedVertices, residualEdges, residualVertices, charts, columns},
  generators = simplicialGenerators[sd, True];
  If[generators === $Failed, Message[SimplicialGluingDiagram::data]; Return[$Failed]];
  degree = Length[Drop[generators, -LengthWhile[Reverse[generators], # === {} &]]] - 1;
  If[degree > 2, Message[SimplicialGluingDiagram::dim]; Return[$Failed]];
  If[degree < 0, Return[Graphics[{}, opts]]];
  target = Association[Cases[EdgeList[g], DirectedEdge[source_, dest_, {"Face", i_}] :> ({source, i} -> dest)]];
  face[cell_, i_] := target[{cell, i}];
  vertices = {0, #} & /@ First[generators];
  edges = If[degree >= 1, {1, #} & /@ generators[[2]], {}];
  If[degree < 2, Return[Show[realizationGraph[vertices, edges, face], opts]]];
  triangles = {2, #} & /@ generators[[3]];
  usedEdges = Union[Catenate[Table[face[t, i], {t, triangles}, {i, 0, 2}]]];
  usedVertices = Union[Catenate[Table[face[e, i], {e, usedEdges}, {i, 0, 1}]]];
  residualEdges = Complement[edges, usedEdges];
  residualVertices = Union[Complement[vertices, usedVertices],
    Catenate[Table[face[e, i], {e, residualEdges}, {i, 0, 1}]]];
  charts = triangleChart[#, face, generators[[2]]] & /@ triangles;
  If[residualVertices =!= {}, AppendTo[charts, {Inset[realizationGraph[residualVertices, residualEdges, face],
    {.5, .4}, Center, {1.35, .9}]}]];
  columns = Ceiling[Sqrt[Length[charts]]];
  Graphics[MapIndexed[Translate[#1, {1.8 Mod[First[#2] - 1, columns], -1.55 Quotient[First[#2] - 1, columns]}] &, charts],
    opts, PlotRange -> All, PlotRangePadding -> Scaled[.12], ImageSize -> Min[800, 230 columns]]
]

SimplicialGluingDiagram[sd_SimplicialData, opts : OptionsPattern[]] := With[{g = SimplicialIncidenceGraph[sd]},
  If[GraphQ[g], renderGluing[g, sd, opts], $Failed]]

SimplicialGluingDiagram[g_Graph, opts : OptionsPattern[]] := With[{sd = incidenceData[g]},
  If[sd === $Failed, Message[SimplicialGluingDiagram::data]; $Failed, renderGluing[g, sd, opts]]]
