module

public import ClarFries.Torus.Frame
public import ClarFries.Map.Labelled

/-!
# Exactness in a component of the frame cover

A component of the frame cover is labelled by the second coordinate of its darts
(`compLabelling`), so `CMap.Labelling.exact` applies to it.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Nanotorus

variable (T : Nanotorus G) (y₀ : G.Dart × ZMod 6)

/-- The labelling of a component of the frame cover by the second coordinate. -/
noncomputable def compLabelling : (T.comp y₀).Labelling where
  lab y := y.1.2
  lab_rot _ := rfl
  lab_rev _ := rfl
  period_rot := T.comp_period_rot y₀
  period_faceNext := T.comp_period_faceNext y₀

@[simp] theorem compLabelling_lab (y : T.FDart y₀) : (T.compLabelling y₀).lab y = y.1.2 := rfl

theorem labelSum_comp (t : ZMod 6) (c : T.FDart y₀ → ℚ) :
    (T.compLabelling y₀).labelSum t c =
      ∑ y ∈ (Finset.univ.filter fun y : T.FDart y₀ => y.1.2 = t), c y := by
  rw [CMap.Labelling.labelSum_apply]
  rfl

instance (T : Nanotorus G) (y₀ : G.Dart × ZMod 6) : Nonempty (T.FDart y₀) :=
  ⟨⟨y₀, (T.frame.mem_compSet).2 Relation.ReflTransGen.refl⟩⟩

/-- **Exactness in a component of the frame cover.** -/
theorem comp_exact {c : T.FDart y₀ → ℚ} (hc : (T.comp y₀).IsClosed c)
    (h0 : (T.compLabelling y₀).labelSum 0 c = 0) (h2 : (T.compLabelling y₀).labelSum 2 c = 0) :
    ∃ h, (T.comp y₀).cob h = c :=
  (T.compLabelling y₀).exact (CMap.comp_connected _ _) hc h0 h2

end Nanotorus

end ClarFries
