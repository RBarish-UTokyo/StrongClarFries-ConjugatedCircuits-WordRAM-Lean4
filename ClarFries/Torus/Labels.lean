module

public import ClarFries.Torus.Holonomy
public import Mathlib.Tactic.LinearCombination

/-!
# The labelling of a nanotorus; no discordant cycle

`Nanotorus.label` is a frame labelling of the darts (`Nanotorus.exists_frameLabel`). A dart has a
*black* tail if its label is even; `sgn x = ±1` accordingly. A Kekulé structure `M` is recorded
as the cochain `mval M x ∈ {0, 1}`. The label sums `count M t = labelSum t (mval M)` count the
double bonds of each direction and colour; `count M (t + 3) = count M t`.

**No discordant cycle** (`no_discordant_cycle`). Call a dart *discordant* for `M` if its bond is
single and its tail black, or double and its tail white. If every `count M t` is positive, there is
no closed sequence of discordant darts `x₀, …, x_{n-1}` with the face of `x_i.symm` equal to the
face of `x_{i+1}`. Proof: `σ · (F · mval M - count M ∘ label)` is closed with vanishing label sums,
hence a coboundary, so its sum along the sequence is zero; but every term is negative.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Nanotorus

variable (T : Nanotorus G)

/-- A frame labelling of the darts. -/
noncomputable def label : G.Dart → ZMod 6 := Classical.choose T.exists_frameLabel

theorem label_rot (x : G.Dart) : T.label (T.rot x) = T.label x + 2 :=
  (Classical.choose_spec T.exists_frameLabel).1 x

theorem label_symm (x : G.Dart) : T.label x.symm = T.label x + 3 :=
  (Classical.choose_spec T.exists_frameLabel).2 x

/-- The labelling of the map of `T`. -/
noncomputable def labelling : T.cmap.Labelling where
  lab := T.label
  lab_rot := T.label_rot
  lab_rev := T.label_symm
  period_rot := T.period_rot
  period_faceNext := T.period_faceNext

@[simp] theorem labelling_lab : T.labelling.lab = T.label := rfl

/-- The tail of `x` is black. -/
def IsBlack (x : G.Dart) : Prop := (T.label x).val % 2 = 0

noncomputable instance (x : G.Dart) : Decidable (T.IsBlack x) := by unfold IsBlack; infer_instance

theorem isBlack_rot (x : G.Dart) : T.IsBlack (T.rot x) ↔ T.IsBlack x := by
  unfold IsBlack; rw [T.label_rot]
  generalize T.label x = a
  revert a; decide

theorem isBlack_symm (x : G.Dart) : T.IsBlack x.symm ↔ ¬ T.IsBlack x := by
  unfold IsBlack; rw [T.label_symm]
  generalize T.label x = a
  revert a; decide

/-- `+1` on darts with a black tail, `-1` on the others. -/
noncomputable def sgn (x : G.Dart) : ℚ := if T.IsBlack x then 1 else -1

theorem sgn_rot (x : G.Dart) : T.sgn (T.rot x) = T.sgn x := by
  simp [sgn, T.isBlack_rot]

theorem sgn_symm (x : G.Dart) : T.sgn x.symm = - T.sgn x := by
  by_cases h : T.IsBlack x <;> simp [sgn, T.isBlack_symm, h]

theorem sgn_sq (x : G.Dart) : T.sgn x * T.sgn x = 1 := by
  by_cases h : T.IsBlack x <;> simp [sgn, h]

theorem isBlack_of_label_even {x : G.Dart} {t : ZMod 6} (hx : T.label x = t)
    (ht : t = 0 ∨ t = 2 ∨ t = 4) : T.IsBlack x := by
  unfold IsBlack; rw [hx]
  rcases ht with rfl | rfl | rfl <;> decide

end Nanotorus

/-- `1` if the bond of `x` is a double bond of `M`, `0` otherwise. -/
noncomputable def mval (M : G.Subgraph) (x : G.Dart) : ℚ := by
  classical exact if M.Adj x.fst x.snd then 1 else 0

theorem mval_symm (M : G.Subgraph) (x : G.Dart) : mval M x.symm = mval M x := by
  classical
  simp [mval, M.adj_comm]

/-- In a perfect matching exactly one dart at each vertex is a double bond. -/
theorem sum_mval_fst (M : G.Subgraph) (hM : M.IsPerfectMatching) (v : V) :
    ∑ x ∈ (univ.filter fun x : G.Dart => x.fst = v), mval M x = 1 := by
  classical
  obtain ⟨w, hw, huniq⟩ := hM.1 (hM.2 v)
  have hG : G.Adj v w := M.adj_sub hw
  have : (univ.filter fun x : G.Dart => x.fst = v ∧ M.Adj x.fst x.snd) = {⟨(v, w), hG⟩} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨rfl, hx⟩
      have := huniq _ hx
      ext <;> simp [this]
    · rintro rfl
      exact ⟨rfl, hw⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x : G.Dart => M.Adj x.fst x.snd)]
  rw [Finset.filter_filter, this]
  have h0 : ∑ x ∈ ((univ.filter fun x : G.Dart => x.fst = v).filter
      fun x => ¬ M.Adj x.fst x.snd), mval M x = 0 :=
    Finset.sum_eq_zero fun x hx => by
      simp only [mem_filter] at hx
      simp [mval, hx.2]
  rw [h0, add_zero, Finset.sum_singleton]
  simp [mval, hw]

namespace Nanotorus

variable (T : Nanotorus G)

theorem sum_mval_vert (M : G.Subgraph) (hM : M.IsPerfectMatching) (y : G.Dart) :
    ∑ x ∈ T.cmap.vert y, mval M x = 1 := by
  rw [T.cmap_vert]
  exact sum_mval_fst M hM y.fst

/-- The number of double bonds of `M` among the darts labelled `t`. -/
noncomputable def count (M : G.Subgraph) (t : ZMod 6) : ℚ := T.labelling.labelSum t (mval M)

theorem count_add_three (M : G.Subgraph) (t : ZMod 6) : T.count M (t + 3) = T.count M t := by
  rw [count, T.labelling.labelSum_add_three, count, CMap.Labelling.labelSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact mval_symm M y

theorem count_even (M : G.Subgraph) (hM : M.IsPerfectMatching) :
    T.count M 0 + T.count M 2 + T.count M 4 = T.cmap.faces.card := by
  rw [count, count, count, T.labelling.labelSum_even]
  simp only [T.sum_mval_vert M hM, Finset.sum_const, nsmul_eq_mul, mul_one]
  have := T.labelling.card_label 0
  rw [labelling_lab] at this
  exact_mod_cast this

theorem count_triple (M : G.Subgraph) (hM : M.IsPerfectMatching) (t : ZMod 6) :
    T.count M t + T.count M (t + 2) + T.count M (t + 4) = T.cmap.faces.card := by
  have h := T.count_even M hM
  have i0 : T.count M 3 = T.count M 0 := T.count_add_three M 0
  have i1 : T.count M 4 = T.count M 1 := T.count_add_three M 1
  have i2 : T.count M 5 = T.count M 2 := T.count_add_three M 2
  fin_cases t
  · exact h
  · show T.count M 1 + T.count M 3 + T.count M 5 = _; linarith
  · show T.count M 2 + T.count M 4 + T.count M 0 = _; linarith
  · show T.count M 3 + T.count M 5 + T.count M 1 = _; linarith
  · show T.count M 4 + T.count M 0 + T.count M 2 = _; linarith
  · show T.count M 5 + T.count M 1 + T.count M 3 = _; linarith

/-- A dart is *discordant* for `M`: single with a black tail, or double with a white tail. -/
def Discordant (M : G.Subgraph) (x : G.Dart) : Prop :=
  (T.IsBlack x ∧ ¬ M.Adj x.fst x.snd) ∨ (¬ T.IsBlack x ∧ M.Adj x.fst x.snd)

/-- **No discordant cycle.** If all direction counts of `M` are positive, there is no closed
sequence of discordant darts. -/
theorem no_discordant_cycle (M : G.Subgraph) (hM : M.IsPerfectMatching)
    (hpos : ∀ t, 0 < T.count M t) {n : ℕ} (hn : 0 < n) (x : ℕ → G.Dart)
    (hx : ∀ i < n, T.cmap.face (x i).symm = T.cmap.face (x (i + 1)))
    (hclose : T.cmap.face (x n) = T.cmap.face (x 0)) (hd : ∀ i < n, T.Discordant M (x i)) :
    False := by
  classical
  have : Nonempty G.Dart := ⟨x 0⟩
  set F : ℚ := (T.cmap.faces.card : ℚ)
  let c : G.Dart → ℚ := fun y => T.sgn y * (F * mval M y - T.count M (T.label y))
  have hcl : T.cmap.IsClosed c := by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · show T.sgn y.symm * (F * mval M y.symm - T.count M (T.label y.symm)) = _
      rw [T.sgn_symm, mval_symm, T.label_symm, T.count_add_three]; ring
    · rw [T.labelling.sum_vert]
      have hr : ∀ z, T.cmap.rot z = T.rot z := fun _ => rfl
      have h22 : (2 : ZMod 6) + 2 = 4 := by decide
      have s1 : T.sgn (T.rot y) = T.sgn y := T.sgn_rot y
      have s2 : T.sgn (T.rot (T.rot y)) = T.sgn y := by rw [T.sgn_rot, T.sgn_rot]
      have l1 : T.label (T.rot y) = T.label y + 2 := T.label_rot y
      have l2 : T.label (T.rot (T.rot y)) = T.label y + 4 := by
        rw [T.label_rot, T.label_rot, add_assoc, h22]
      simp only [c, hr]
      rw [s1, s2, l1, l2]
      have h3 := T.count_triple M hM (T.label y)
      have h1 : mval M y + mval M (T.rot y) + mval M (T.rot (T.rot y)) = 1 := by
        have := T.sum_mval_vert M hM y
        rwa [T.labelling.sum_vert] at this
      linear_combination T.sgn y * F * h1 - T.sgn y * h3
  have hzero : ∀ t : ZMod 6, (t = 0 ∨ t = 2) → T.labelling.labelSum t c = 0 := by
    intro t ht
    rw [CMap.Labelling.labelSum_apply]
    have : ∀ y ∈ (univ.filter fun y : G.Dart => T.labelling.lab y = t),
        c y = F * mval M y - T.count M t := by
      intro y hy
      have hy' : T.label y = t := (Finset.mem_filter.1 hy).2
      have hb : T.IsBlack y := T.isBlack_of_label_even hy' (by rcases ht with h | h <;> simp [h])
      simp [c, sgn, hb, hy']
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, T.labelling.card_label t]
    simp only [count, nsmul_eq_mul]
    rw [CMap.Labelling.labelSum_apply]; ring
  obtain ⟨h, hh⟩ := T.labelling.exact T.cmap_connected hcl (hzero 0 (Or.inl rfl))
    (hzero 2 (Or.inr rfl))
  -- the sum of `c` along the sequence telescopes to zero
  have htel : ∑ i ∈ range n, c (x i) = 0 := by
    have : ∀ i ∈ range n, c (x i) = h ⟨T.cmap.face (x i), T.cmap.face_mem _⟩ -
        h ⟨T.cmap.face (x (i + 1)), T.cmap.face_mem _⟩ := by
      intro i hi
      rw [← hh, CMap.cob_apply]
      congr 3
      exact hx i (mem_range.1 hi)
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub']
    rw [sub_eq_zero]
    congr 2
    exact hclose.symm
  -- but every term is negative
  have hneg : ∀ i ∈ range n, c (x i) < 0 := by
    intro i hi
    have hlt : T.count M (T.label (x i)) < F := by
      have := T.count_triple M hM (T.label (x i))
      have := hpos (T.label (x i) + 2)
      have := hpos (T.label (x i) + 4)
      linarith
    rcases hd i (mem_range.1 hi) with ⟨hb, hm⟩ | ⟨hb, hm⟩
    · simp [c, sgn, hb, mval, hm, hpos]
    · simp [c, sgn, hb, mval, hm]; linarith
  have := Finset.sum_lt_sum_of_nonempty (s := range n) ⟨0, mem_range.2 hn⟩
    (g := fun _ => (0 : ℚ)) hneg
  simp only [Finset.sum_const_zero] at this
  linarith

end Nanotorus

end ClarFries
