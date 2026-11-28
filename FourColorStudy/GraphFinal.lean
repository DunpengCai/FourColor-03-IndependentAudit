import FourColorStudy.Final
import FourColorStudy.GraphBridge

namespace FourColorStudy

universe u

/-- Every finite simple graph admitting a plane drawing by non-intersecting
arcs has a proper vertex coloring with at most four colors. -/
theorem fourColorGraph : GraphFourColorStatement.{u} :=
  graphFourColorStatement_of_mapFourColor fourColorMap

end FourColorStudy
