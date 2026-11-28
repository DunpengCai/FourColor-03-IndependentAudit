import FourColor.RealPlane

namespace FourColorStudy

/-- Every simple map of the real plane admits a coloring with at most four colors. -/
def MapFourColorStatement : Prop :=
  ∀ m : FourColor.RealPlane.Map,
    FourColor.RealPlane.SimpleMap m → FourColor.RealPlane.ColorableWith 4 m

end FourColorStudy
