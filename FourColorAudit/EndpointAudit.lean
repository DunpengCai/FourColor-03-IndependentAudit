import FourColorAudit.StatementMatch
import FourColorStudy.GraphFinal
import FourColorStudy.AuditCommands

namespace FourColorAudit

universe u

/-- The existing graph theorem meets the independent geometric specification. -/
theorem fourColor_independent : FourColorStatement.{u} :=
  fourColor_iff_baseline.mpr FourColorStudy.fourColorGraph

/-- Expanded statement of the existing map endpoint. -/
example : ∀ m : FourColor.RealPlane.Map,
    FourColor.RealPlane.SimpleMap m → FourColor.RealPlane.ColorableWith 4 m :=
  FourColorStudy.fourColorMap

/-- Expanded statement of the existing graph endpoint. -/
example : ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    FourColorStudy.IsPlaneEmbeddable G →
      ∃ c : V → Fin 4, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v :=
  @FourColorStudy.fourColorGraph.{u}

end FourColorAudit
