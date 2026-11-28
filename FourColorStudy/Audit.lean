import FourColorStudy.Final
import FourColorStudy.AuditCommands

open FourColor.RealPlane

-- Check the public conclusion against the expanded statement independently of its name.
example : ∀ (m : Map), SimpleMap m → ColorableWith 4 m :=
  FourColorStudy.fourColorMap

set_option pp.all true in
#check @FourColorStudy.fourColorMap
set_option pp.all true in
#check @FourColor.RealPlane.four_color
set_option pp.all true in
#check @FourColor.RealPlane.four_color_finite
set_option pp.all true in
#check @FourColor.four_color_hypermap
set_option pp.all true in
#check @FourColor.reducibility_holds

#print FourColorStudy.MapFourColorStatement
#print FourColor.RealPlane.Point
#print FourColor.RealPlane.Region
#print FourColor.RealPlane.Map
#print FourColor.RealPlane.PlainMap
#print FourColor.RealPlane.SimpleMap
#print FourColor.RealPlane.FiniteSimpleMap
#print FourColor.RealPlane.Subregion
#print FourColor.RealPlane.Meet
#print FourColor.RealPlane.Open
#print FourColor.RealPlane.closure
#print FourColor.RealPlane.Connected
#print FourColor.RealPlane.Adjacent
#print FourColor.RealPlane.border
#print FourColor.RealPlane.cornerMap
#print FourColor.RealPlane.notCorner
#print FourColor.RealPlane.cover
#print FourColor.RealPlane.Submap
#print FourColor.RealPlane.Coloring
#print FourColor.RealPlane.ColorableWith
#print FourColor.RealPlane.AtMostRegions
#print FourColor.Hypermap.PlanarBridgeless
#print FourColor.Hypermap.Planar
#print FourColor.Hypermap.Bridgeless
#print FourColor.Hypermap.FourColorable
#print FourColor.Reducibility
#print FourColor.ReducibleInRange

#print axioms FourColor.reducibility_holds
#require_standard_axioms FourColor.reducibility_holds
#print axioms FourColor.four_color_hypermap
#require_standard_axioms FourColor.four_color_hypermap
#print axioms FourColor.RealPlane.four_color_finite
#require_standard_axioms FourColor.RealPlane.four_color_finite
#print axioms FourColor.RealPlane.four_color
#require_standard_axioms FourColor.RealPlane.four_color
#print axioms FourColorStudy.fourColorMap
#require_standard_axioms FourColorStudy.fourColorMap
