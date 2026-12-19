module

public import ClarFries.Torus.FrameExact

/-!
# Trivial holonomy: nanotori are bipartite and their bonds have three directions

Every component of the frame cover projects onto the darts of `G`. If a component contained two
darts `(x, a)`, `(x, b)` with `a ≠ b`, the shift by `b - a` would preserve it. Every closed
cochain of `G`, pulled back to the component, would then have vanishing label sums, hence be a
coboundary there (`comp_exact`); averaging over the fibres makes it a coboundary in `G`. On the
torus that is impossible (`CMap.exists_closed_not_cob`). So each component meets each fibre
once, and choosing one gives `frameLabel : G.Dart → ZMod 6` with
`frameLabel (rot x) = frameLabel x + 2` and `frameLabel x.symm = frameLabel x + 3`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A function on `ZMod 6` that is invariant under a non-zero shift, changes sign under the
shift by 3 and sums to zero over the even labels vanishes at `0` and `2`. -/
theorem zmod6_aux (d : ZMod 6 → ℚ) (j : ZMod 6) (hj0 : j ≠ 0) (hj : ∀ t, d (t + j) = d t)
    (h3 : ∀ t, d (t + 3) = - d t) (hs : d 0 + d 2 + d 4 = 0) : d 0 = 0 ∧ d 2 = 0 := by
  fin_cases j
  · exact absurd rfl hj0
  · have a0 : d 1 = d 0 := hj 0
    have a1 : d 2 = d 1 := hj 1
    have a2 : d 3 = d 2 := hj 2
    have b0 : d 3 = -d 0 := h3 0
    constructor <;> linarith
  · have a0 : d 2 = d 0 := hj 0
    have a2 : d 4 = d 2 := hj 2
    constructor <;> linarith
  · have a0 : d 3 = d 0 := hj 0
    have b0 : d 3 = -d 0 := h3 0
    have a2 : d 5 = d 2 := hj 2
    have b2 : d 5 = -d 2 := h3 2
    constructor <;> linarith
  · have a0 : d 4 = d 0 := hj 0
    have a4 : d 2 = d 4 := hj 4
    constructor <;> linarith
  · have a0 : d 5 = d 0 := hj 0
    have a5 : d 4 = d 5 := hj 5
    have a4 : d 3 = d 4 := hj 4
    have a3 : d 2 = d 3 := hj 3
    have b0 : d 3 = -d 0 := h3 0
    constructor <;> linarith

namespace Nanotorus

variable (T : Nanotorus G)
include T

/-- Every dart has a lift in the component of `y₀`. -/
theorem frame_cover (y₀ : G.Dart × ZMod 6) (x : G.Dart) :
    ∃ a, (x, a) ∈ T.frame.compSet y₀ := by
  have hreach : T.cmap.Reach y₀.1 x := T.cmap_connected y₀.1 x
  induction hreach with
  | refl => exact ⟨y₀.2, (T.frame.mem_compSet).2 Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨a, ha⟩ := ih
    rw [CMap.mem_compSet] at ha
    rcases hbc with rfl | rfl
    · exact ⟨a + 2, (CMap.mem_compSet _).2 (ha.tail (Or.inl rfl))⟩
    · exact ⟨a + 3, (CMap.mem_compSet _).2 (ha.tail (Or.inr rfl))⟩

/-- Shift of the label. -/
def shift (j : ZMod 6) (y : G.Dart × ZMod 6) : G.Dart × ZMod 6 := (y.1, y.2 + j)

theorem reach_shift (j : ZMod 6) {u v : G.Dart × ZMod 6} (h : T.frame.Reach u v) :
    T.frame.Reach (shift j u) (shift j v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine ih.tail ?_
    rcases hbc with rfl | rfl
    · left; simp [shift, add_right_comm]
    · right; simp [shift, add_right_comm]

theorem shift_mem (y₀ : G.Dart × ZMod 6) {x : G.Dart} {a b : ZMod 6}
    (ha : (x, a) ∈ T.frame.compSet y₀) (hb : (x, b) ∈ T.frame.compSet y₀)
    {y : G.Dart × ZMod 6} (hy : y ∈ T.frame.compSet y₀) :
    shift (b - a) y ∈ T.frame.compSet y₀ := by
  rw [CMap.mem_compSet] at *
  have h1 : T.frame.Reach (x, a) y := T.frame.reach_trans (T.frame.reach_symm ha) hy
  have h2 := T.reach_shift (b - a) h1
  have e : shift (b - a) (x, a) = (x, b) := by simp [shift]
  rw [e] at h2
  exact T.frame.reach_trans hb h2

variable (y₀ : G.Dart × ZMod 6)

/-- The fibre of `x` in the component. -/
noncomputable def fibre (x : G.Dart) : Finset (T.FDart y₀) := univ.filter fun y => y.1.1 = x

theorem fibre_nonempty (x : G.Dart) : (T.fibre y₀ x).Nonempty := by
  obtain ⟨a, ha⟩ := T.frame_cover y₀ x
  exact ⟨⟨(x, a), ha⟩, by simp [fibre]⟩

/-- Transport of sums along a permutation of the component that covers `σ`. -/
theorem sum_fibre_perm (σ' : Equiv.Perm (T.FDart y₀)) (σ : Equiv.Perm G.Dart)
    (hσ : ∀ y, (σ' y).1.1 = σ y.1.1) (x : G.Dart) (F : T.FDart y₀ → ℚ) :
    ∑ y ∈ T.fibre y₀ (σ x), F y = ∑ y ∈ T.fibre y₀ x, F (σ' y) := by
  symm
  refine Finset.sum_nbij' (fun y => σ' y) (fun y => σ'.symm y) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [fibre, mem_filter, mem_univ, true_and] at hy ⊢
    rw [hσ, hy]
  · intro y hy
    simp only [fibre, mem_filter, mem_univ, true_and] at hy ⊢
    apply σ.injective
    rw [← hσ, Equiv.apply_symm_apply, hy]
  · intro y _; simp
  · intro y _; simp
  · intro y _; rfl

theorem card_fibre_perm (σ' : Equiv.Perm (T.FDart y₀)) (σ : Equiv.Perm G.Dart)
    (hσ : ∀ y, (σ' y).1.1 = σ y.1.1) (x : G.Dart) :
    (T.fibre y₀ (σ x)).card = (T.fibre y₀ x).card := by
  have := T.sum_fibre_perm y₀ σ' σ hσ x (fun _ => 1)
  simpa using this

variable {T y₀}

/-- The average of `g ∘ face` over the fibre of `x`. -/
noncomputable def fibreAvg (g : (T.comp y₀).faces → ℚ) (x : G.Dart) : ℚ :=
  (∑ y ∈ T.fibre y₀ x, g ⟨(T.comp y₀).face y, (T.comp y₀).face_mem y⟩) / (T.fibre y₀ x).card

variable (T y₀)

theorem fibreAvg_faceNext (g : (T.comp y₀).faces → ℚ) (x : G.Dart) :
    fibreAvg g (faceNext T.rot x) = fibreAvg g x := by
  have hσ : ∀ y : T.FDart y₀, ((T.comp y₀).faceNext y).1.1 = faceNext T.rot y.1.1 :=
    fun _ => rfl
  unfold fibreAvg
  rw [T.sum_fibre_perm y₀ _ _ hσ, T.card_fibre_perm y₀ _ _ hσ]
  simp only [CMap.face_faceNext]

theorem fibreAvg_eq_of_face (g : (T.comp y₀).faces → ℚ) {x x' : G.Dart}
    (h : T.cmap.face x = T.cmap.face x') : fibreAvg g x = fibreAvg g x' := by
  have hs : (faceNext T.rot).SameCycle x x' := (orbitOf_eq_iff _).1 h
  obtain ⟨n, -, rfl⟩ := hs.exists_nat_pow_eq
  clear h hs
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih, pow_succ', Equiv.Perm.mul_apply, T.fibreAvg_faceNext]

/-- If the component meets a fibre twice, every closed cochain of `G` is a coboundary. -/
theorem all_closed_cob {x : G.Dart} {a b : ZMod 6} (hab : a ≠ b)
    (ha : (x, a) ∈ T.frame.compSet y₀) (hb : (x, b) ∈ T.frame.compSet y₀)
    {c : G.Dart → ℚ} (hc : T.cmap.IsClosed c) : ∃ h, T.cmap.cob h = c := by
  classical
  set M := T.comp y₀ with hM
  let pc : T.FDart y₀ → ℚ := fun y => c y.1.1
  have hcr : ∀ d, c d.symm = - c d := hc.1
  -- the pull-back is closed
  have hpc : M.IsClosed pc := by
    refine ⟨fun y => hcr y.1.1, fun y => ?_⟩
    have := sum_orbitOf_proj M.rot T.rot (fun w : T.FDart y₀ => w.1.1) (fun _ => rfl) y
      (by rw [T.comp_period_rot, T.period_rot]) c
    rw [CMap.vert, this]
    exact hc.2 y.1.1
  -- label sums of the pull-back
  set d : ZMod 6 → ℚ := fun t => (T.compLabelling y₀).labelSum t pc with hd
  have shift_perm : ∀ j : ZMod 6, (∀ y ∈ T.frame.compSet y₀, shift j y ∈ T.frame.compSet y₀) →
      (∀ y ∈ T.frame.compSet y₀, shift (-j) y ∈ T.frame.compSet y₀) →
      ∀ t, d (t + j) = d t := by
    intro j hj hj' t
    simp only [hd, labelSum_comp]
    symm
    refine Finset.sum_nbij' (fun y => ⟨shift j y.1, hj _ y.2⟩)
      (fun y => ⟨shift (-j) y.1, hj' _ y.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and, shift] at hy ⊢
      rw [hy]
    · intro y hy
      simp only [mem_filter, mem_univ, true_and, shift] at hy ⊢
      rw [hy]; ring
    · intro y _; apply Subtype.ext; simp [shift]
    · intro y _; apply Subtype.ext; simp [shift]
    · intro y _; rfl
  have hj := shift_perm (b - a) (fun y hy => T.shift_mem y₀ ha hb hy)
    (fun y hy => by have := T.shift_mem y₀ hb ha hy; rwa [neg_sub])
  have h3 : ∀ t, d (t + 3) = - d t := by
    intro t
    simp only [hd, labelSum_comp]
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_nbij' (fun y => M.rev y) (fun y => M.rev y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      show y.1.2 + 3 = t + 3
      rw [hy]
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      show y.1.2 + 3 = t
      rw [hy, HexSystem.zmod6_add_three_add_three]
    · intro y _; exact M.rev_rev y
    · intro y _; exact M.rev_rev y
    · intro y _; exact (hcr y.1.1).symm
  have hrot : ∀ t, d (t + 2) = ∑ y ∈ (univ.filter fun y : T.FDart y₀ => y.1.2 = t),
      pc (M.rot y) := by
    intro t
    simp only [hd, labelSum_comp]
    symm
    refine Finset.sum_nbij' (fun y => M.rot y) (fun y => M.rot.symm y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      show y.1.2 + 2 = t + 2
      rw [hy]
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      have e : (M.rot (M.rot.symm y)).1.2 = (M.rot.symm y).1.2 + 2 := rfl
      rw [Equiv.apply_symm_apply, hy] at e
      calc (M.rot.symm y).1.2 = (M.rot.symm y).1.2 + 2 - 2 := by ring
        _ = t := by rw [← e]; ring
    · intro y _; simp
    · intro y _; simp
    · intro y _; rfl
  have hsum : d 0 + d 2 + d 4 = 0 := by
    have e2 := hrot 0
    rw [zero_add] at e2
    have e4 := hrot 2
    have e4' : ∑ y ∈ (univ.filter fun y : T.FDart y₀ => y.1.2 = 2), pc (M.rot y) =
        ∑ y ∈ (univ.filter fun y : T.FDart y₀ => y.1.2 = 0), pc (M.rot (M.rot y)) := by
      refine Finset.sum_nbij' (fun y => M.rot.symm y) (fun y => M.rot y) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy ⊢
        have e : (M.rot (M.rot.symm y)).1.2 = (M.rot.symm y).1.2 + 2 := rfl
        rw [Equiv.apply_symm_apply, hy] at e
        calc (M.rot.symm y).1.2 = (M.rot.symm y).1.2 + 2 - 2 := by ring
          _ = 0 := by rw [← e]; ring
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy ⊢
        show y.1.2 + 2 = 2
        rw [hy]; ring
      · intro y _; simp
      · intro y _; simp
      · intro y _; simp
    have h22 : (2 : ZMod 6) + 2 = 4 := by decide
    rw [h22] at e4
    rw [e2, e4, e4', hd]
    simp only [labelSum_comp, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hv := hpc.2 y
    rw [CMap.vert, orbitOf_eq_image, T.comp_period_rot, Finset.sum_image] at hv
    · simpa [Finset.sum_range_succ, pow_succ, Equiv.Perm.mul_apply] using hv
    · intro i hi j hj hij
      exact pow_injOn M.rot y (by rw [T.comp_period_rot]; simpa using hi)
        (by rw [T.comp_period_rot]; simpa using hj) hij
  -- all label sums vanish
  have hzero : d 0 = 0 ∧ d 2 = 0 :=
    zmod6_aux d (b - a) (sub_ne_zero.2 (Ne.symm hab)) hj h3 hsum
  obtain ⟨g, hg⟩ := T.comp_exact y₀ hpc hzero.1 hzero.2
  -- average over the fibres
  let h : T.cmap.faces → ℚ := fun F =>
    fibreAvg g (Classical.choose ((mem_orbits _).1 F.2))
  have hh : ∀ x, h ⟨T.cmap.face x, T.cmap.face_mem x⟩ = fibreAvg g x := by
    intro x
    exact T.fibreAvg_eq_of_face y₀ g (Classical.choose_spec ((mem_orbits _).1
      (T.cmap.face_mem x)))
  refine ⟨h, funext fun x => ?_⟩
  rw [CMap.cob_apply, hh, hh]
  have hrev : ∀ y : T.FDart y₀, (M.rev y).1.1 = (dartReverse G) y.1.1 := fun _ => rfl
  have hx : T.cmap.rev x = (dartReverse G) x := rfl
  rw [hx]
  unfold fibreAvg
  rw [T.sum_fibre_perm y₀ M.rev (dartReverse G) hrev, T.card_fibre_perm y₀ M.rev _ hrev,
    ← sub_div, ← Finset.sum_sub_distrib]
  have hne : ((T.fibre y₀ x).card : ℚ) ≠ 0 := by
    have := (T.fibre_nonempty y₀ x).card_pos
    positivity
  rw [div_eq_iff hne]
  have : ∀ y ∈ T.fibre y₀ x, g ⟨M.face y, M.face_mem y⟩ - g ⟨M.face (M.rev y), M.face_mem _⟩ =
      c x := by
    intro y hy
    have := congrFun hg y
    rw [CMap.cob_apply] at this
    rw [this]
    simp only [fibre, mem_filter, mem_univ, true_and] at hy
    simp [pc, hy]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A component of the frame cover meets each fibre at most once. -/
theorem frame_unique {x : G.Dart} {a b : ZMod 6}
    (ha : (x, a) ∈ T.frame.compSet y₀) (hb : (x, b) ∈ T.frame.compSet y₀) : a = b := by
  by_contra hab
  have : Nonempty G.Dart := ⟨x⟩
  have heuler : T.cmap.vertices.card + T.cmap.faces.card = T.cmap.orient.card := by
    rw [T.cmap_vertices_card T.exists_dart, T.cmap_faces, T.cmap_orient_card]
    exact T.euler
  obtain ⟨c, hc, hnot⟩ := T.cmap.exists_closed_not_cob heuler
  obtain ⟨h, hh⟩ := T.all_closed_cob y₀ hab ha hb hc
  exact hnot h hh

omit T in
/-- **Frame labels.** On a nanotorus there is a labelling of the darts by `ZMod 6` with
`frameLabel (rot x) = frameLabel x + 2` and `frameLabel x.symm = frameLabel x + 3`. -/
theorem exists_frameLabel (T : Nanotorus G) :
    ∃ Φ : G.Dart → ZMod 6, (∀ x, Φ (T.rot x) = Φ x + 2) ∧ (∀ x, Φ x.symm = Φ x + 3) := by
  classical
  rcases isEmpty_or_nonempty G.Dart with hD | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, fun x => (hD.false x).elim, fun x => (hD.false x).elim⟩
  set y₀ : G.Dart × ZMod 6 := (x₀, 0)
  choose Φ hΦ using T.frame_cover y₀
  refine ⟨Φ, fun x => ?_, fun x => ?_⟩
  · have h1 : (T.rot x, Φ x + 2) ∈ T.frame.compSet y₀ :=
      (T.frame.rot_mem_compSet_iff y₀ (x, Φ x)).2 (hΦ x)
    exact T.frame_unique y₀ (hΦ _) h1
  · have h1 : (x.symm, Φ x + 3) ∈ T.frame.compSet y₀ :=
      (T.frame.rev_mem_compSet_iff y₀ (x, Φ x)).2 (hΦ x)
    exact T.frame_unique y₀ (hΦ _) h1

end Nanotorus

end ClarFries
