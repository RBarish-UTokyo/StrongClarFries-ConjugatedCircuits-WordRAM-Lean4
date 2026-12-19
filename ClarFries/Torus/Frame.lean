module

public import ClarFries.Torus.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-!
# The frame cover of a nanotorus

The *frame cover* has darts `G.Dart × ZMod 6`, rotation `(x, a) ↦ (rot x, a + 2)` and reversal
`(x, a) ↦ (x.symm, a + 3)`. The second coordinate of a dart records a direction (`a mod 3`) and
a colour (`a mod 2`) of its bond; the cover is the space of such local labellings, and its
components are the ways to propagate one labelling.

On a nanotorus every vertex orbit of the cover has 3 darts and every face orbit 6, so every
component `T'` satisfies `#V + #F = #E`. Within `T'` the face of a dart meets every value of the
label exactly once (`card_filter_face`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A permutation of `M` with `π ∘ σ̂ = σ ∘ π` and `σ̂^p y = y` for the period `p` of `π y` has
period `p` at `y`. -/
theorem period_eq_of_proj {D D' : Type*} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] (σ' : Equiv.Perm D') (σ : Equiv.Perm D) (π : D' → D)
    (hπ : ∀ y, π (σ' y) = σ (π y)) (y : D') (h : (σ' ^ period σ (π y)) y = y) :
    period σ' y = period σ (π y) :=
  le_antisymm (period_le _ _ (period_pos _ _) h)
    (Nat.le_of_dvd (period_pos _ _) (period_dvd_proj σ' σ π hπ y))

namespace HexSystem

variable (P : HexSystem G)

theorem zmod6_add_three_add_three (a : ZMod 6) : a + 3 + 3 = a := by
  rw [add_assoc]; exact add_eq_left.2 (by decide)

/-- The frame cover. -/
def frame : CMap (G.Dart × ZMod 6) where
  rot := Equiv.prodCongr P.rot (Equiv.addRight 2)
  rev := Equiv.prodCongr (dartReverse G) (Equiv.addRight 3)
  rev_rev y := Prod.ext (show y.1.symm.symm = y.1 from y.1.symm_symm)
    (show y.2 + 3 + 3 = y.2 from zmod6_add_three_add_three y.2)
  rev_ne y h := y.1.symm_ne (congrArg Prod.fst h)

@[simp] theorem frame_rot (y : G.Dart × ZMod 6) : P.frame.rot y = (P.rot y.1, y.2 + 2) := rfl

@[simp] theorem frame_rev (y : G.Dart × ZMod 6) : P.frame.rev y = (y.1.symm, y.2 + 3) := rfl

@[simp] theorem frame_faceNext (y : G.Dart × ZMod 6) :
    P.frame.faceNext y = (faceNext P.rot y.1, y.2 + 5) := by
  simp only [CMap.faceNext_apply, frame_rot, frame_rev, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [add_assoc]; rfl

theorem frame_rot_pow (n : ℕ) (y : G.Dart × ZMod 6) :
    (P.frame.rot ^ n) y = ((P.rot ^ n) y.1, y.2 + 2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, frame_rot, pow_succ', Equiv.Perm.mul_apply]
    simp only [Prod.mk.injEq, true_and]
    push_cast; ring

theorem frame_faceNext_pow (n : ℕ) (y : G.Dart × ZMod 6) :
    (P.frame.faceNext ^ n) y = ((faceNext P.rot ^ n) y.1, y.2 + 5 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, frame_faceNext, pow_succ', Equiv.Perm.mul_apply]
    simp only [Prod.mk.injEq, true_and]
    push_cast; ring

end HexSystem

namespace Nanotorus

variable (T : Nanotorus G)
include T

theorem frame_period_rot (y : G.Dart × ZMod 6) : period T.frame.rot y = 3 := by
  rw [period_eq_of_proj T.frame.rot T.rot Prod.fst (fun _ => rfl) y, T.period_rot]
  rw [T.period_rot, HexSystem.frame_rot_pow]
  have h := pow_period T.rot y.1
  rw [T.period_rot] at h
  refine Prod.ext h ?_
  show y.2 + 2 * ((3 : ℕ) : ZMod 6) = y.2
  rw [add_eq_left]; decide

theorem frame_period_faceNext (y : G.Dart × ZMod 6) : period T.frame.faceNext y = 6 := by
  rw [period_eq_of_proj T.frame.faceNext (faceNext T.rot) Prod.fst (fun _ => rfl) y,
    T.period_faceNext]
  rw [T.period_faceNext, HexSystem.frame_faceNext_pow]
  have h := pow_period (faceNext T.rot) y.1
  rw [T.period_faceNext] at h
  refine Prod.ext h ?_
  show y.2 + 5 * ((6 : ℕ) : ZMod 6) = y.2
  rw [add_eq_left]; decide

/-! ### A component of the frame cover -/

variable (y₀ : G.Dart × ZMod 6)

/-- The darts of the component of `y₀`. -/
abbrev FDart := {y // y ∈ T.frame.compSet y₀}

/-- The component of `y₀`, a combinatorial map. -/
noncomputable abbrev comp : CMap (T.FDart y₀) := T.frame.comp y₀

theorem comp_period_rot (y : T.FDart y₀) : period (T.comp y₀).rot y = 3 := by
  rw [CMap.period_comp_rot, T.frame_period_rot]

theorem comp_period_faceNext (y : T.FDart y₀) : period (T.comp y₀).faceNext y = 6 := by
  rw [CMap.period_comp_faceNext, T.frame_period_faceNext]

theorem comp_euler :
    (T.comp y₀).vertices.card + (T.comp y₀).faces.card + 2 = (T.comp y₀).orient.card + 2 := by
  have h1 := card_orbits_mul (T.comp y₀).rot (T.comp_period_rot y₀)
  have h2 := card_orbits_mul (T.comp y₀).faceNext (T.comp_period_faceNext y₀)
  have h3 := (T.comp y₀).card_orient
  simp only [CMap.vertices, CMap.faces] at *
  omega

theorem comp_rot_pow_val (n : ℕ) (y : T.FDart y₀) :
    (((T.comp y₀).rot ^ n) y).1 = ((T.rot ^ n) y.1.1, y.1.2 + 2 * n) := by
  rw [CMap.comp_rot_pow_val, HexSystem.frame_rot_pow]

theorem comp_faceNext_pow_val (n : ℕ) (y : T.FDart y₀) :
    (((T.comp y₀).faceNext ^ n) y).1 = ((faceNext T.rot ^ n) y.1.1, y.1.2 + 5 * n) := by
  rw [CMap.comp_faceNext_pow_val, HexSystem.frame_faceNext_pow]

/-- The face of a dart of the component meets every label exactly once. -/
theorem card_filter_face (y : T.FDart y₀) (t : ZMod 6) :
    ((T.comp y₀).face y |>.filter (fun w => w.1.2 = t)).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  set i₀ : ℕ := (5 * (t - y.1.2)).val
  refine ⟨((T.comp y₀).faceNext ^ i₀) y, ?_⟩
  have hface : (T.comp y₀).face y =
      (range 6).image (fun i => ((T.comp y₀).faceNext ^ i) y) := by
    rw [CMap.face, orbitOf_eq_image, T.comp_period_faceNext]
  ext w
  simp only [mem_filter, hface, mem_image, mem_range, mem_singleton]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hw⟩
    rw [T.comp_faceNext_pow_val] at hw
    simp only at hw
    -- `y.2 + 5 i = t`, so `i = 5 (t - y.2)` in `ZMod 6`
    have hi' : (i : ZMod 6) = 5 * (t - y.1.2) := by
      rw [← hw]; ring_nf
      have : (25 : ZMod 6) = 1 := by decide
      rw [this, mul_one]
    have : i = i₀ := by
      have h1 : ((i : ZMod 6)).val = i := ZMod.val_natCast_of_lt hi
      rw [← h1, hi']
    rw [this]
  · rintro rfl
    refine ⟨⟨i₀, ZMod.val_lt _, rfl⟩, ?_⟩
    rw [T.comp_faceNext_pow_val]
    simp only [i₀, ZMod.natCast_val, ZMod.cast_id', id]
    ring_nf
    have : (25 : ZMod 6) = 1 := by decide
    have h24 : (24 : ZMod 6) = 0 := by decide
    rw [this, h24]; ring

end Nanotorus

end ClarFries
