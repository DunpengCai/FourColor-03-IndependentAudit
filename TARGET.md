# Independent audit target

For every type V in any universe, every instance of Finite V, and every SimpleGraph V,
assume only the existence of the drawing described below. Then the graph admits a proper
vertex coloring by Fin 4. Disconnected and empty graphs and isolated vertices are included.

A drawing supplies an injective point map into the product of two real lines and a
continuous injective path with the specified endpoints for every adjacency. No
nonendpoint vertex lies on an edge path. Two different unordered edges may meet only
at the image of a common endpoint. The paths of the two orientations of each edge
may initially be chosen independently. The equivalence proof imposes reverse
parameterization by selecting and reusing one orientation, with no new geometry
or coloring assumptions.

The semantic bridge may use the existing reference drawing, its connectedness
conventions, and the pinned Mathlib SimpleGraph coloring API. The conditional
map-to-graph check can use the existing bridge, with the map theorem as its one
stated premise. The independent global corollary reuses the actual unconditional
graph endpoint and therefore the complete existing map proof, including all 633
certificates. This direction audits and reproduces that proof chain.
