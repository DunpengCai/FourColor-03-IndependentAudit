import FourColorStudy.MapTarget
import Solution

namespace FourColorStudy

/-- The pinned real-plane map theorem, restated at the project entry point. -/
theorem fourColorMap : MapFourColorStatement :=
  FourColor.RealPlane.four_color

end FourColorStudy
