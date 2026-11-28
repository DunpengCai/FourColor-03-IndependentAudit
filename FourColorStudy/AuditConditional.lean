import FourColor.Combinatorial4ct
import FourColorStudy.MapTarget
import FourColorStudy.AuditCommands

open FourColor.RealPlane

-- This stage reports what the structural development proves before certificate checking.
example : FourColor.Reducibility → FourColorStudy.MapFourColorStatement :=
  FourColor.RealPlane.four_color_of_reducibility

set_option pp.all true in
#check @FourColor.RealPlane.four_color_of_reducibility
set_option pp.all true in
#check @FourColor.RealPlane.four_color_finite_of_reducibility
set_option pp.all true in
#check @FourColor.four_color_hypermap_of_reducibility
set_option pp.all true in
#check @FourColor.unavoidability
set_option pp.all true in
#check @FourColor.RealPlane.discretize_to_hypermap
set_option pp.all true in
#check @FourColor.RealPlane.compactness_extension

#print FourColorStudy.MapFourColorStatement
#print FourColor.Reducibility
#print FourColor.ReducibleInRange

#print axioms FourColor.RealPlane.four_color_of_reducibility
#require_standard_axioms FourColor.RealPlane.four_color_of_reducibility
#print axioms FourColor.RealPlane.four_color_finite_of_reducibility
#require_standard_axioms FourColor.RealPlane.four_color_finite_of_reducibility
#print axioms FourColor.four_color_hypermap_of_reducibility
#require_standard_axioms FourColor.four_color_hypermap_of_reducibility
#print axioms FourColor.unavoidability
#require_standard_axioms FourColor.unavoidability
#print axioms FourColor.RealPlane.discretize_to_hypermap
#require_standard_axioms FourColor.RealPlane.discretize_to_hypermap
#print axioms FourColor.RealPlane.compactness_extension
#require_standard_axioms FourColor.RealPlane.compactness_extension
