module

public import ClarFries.Torus.Labels

/-!
# Lifts within a class; the upward step

`T.IsLift M M' Δ`: the function `Δ` on faces satisfies
`sgn x · (M' x - M x) = Δ [x.symm] - Δ [x]` for every dart `x` (`[x]` is the face of `x`).
If `M` and `M'` have the same direction counts, such a `Δ` exists with integer values
(`exists_lift`), and it is unique up to a constant (`lift_unique`).

A hexagon is of *type A* in `M` if none of its darts is discordant (its double bonds are its darts
with black tails), of *type B* if all are. Flipping a hexagon of type A raises the lift by one on
that hexagon (`isLift_flip`).

**The upward step** (`upward_step`). If all direction counts of `M` are positive and `Δ` lifts the
passage from `M` to `M'` and is positive somewhere, some hexagon of type A of `M` has `Δ > 0`
(no sign condition on `Δ` is needed).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem onBoundary_singleton_iff (H : Finset G.Dart) (x : G.Dart) :
    OnBoundary {H} x.fst x.snd ↔ x ∈ H ∨ x.symm ∈ H := by
  simp only [OnBoundary, Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨d, hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left
      have : d = x := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
      rwa [← this]
    · right
      have : d = x.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
      rwa [← this]
  · rintro (h | h)
    · exact ⟨x, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨x.symm, h, Or.inr ⟨rfl, rfl⟩⟩

open Classical in
theorem mval_flip (M : G.Subgraph) (S : Finset (Finset G.Dart)) (x : G.Dart) :
    mval (flip M S) x = if OnBoundary S x.fst x.snd then 1 - mval M x else mval M x := by
  classical
  by_cases hb : OnBoundary S x.fst x.snd <;> by_cases hm : M.Adj x.fst x.snd <;>
    simp [mval, flip, hb, hm, x.adj]

namespace Nanotorus

variable (T : Nanotorus G)

/-- `Δ` lifts the passage from `M` to `M'`. -/
def IsLift (M M' : G.Subgraph) (Δ : T.cmap.faces → ℚ) : Prop :=
  ∀ x : G.Dart, T.sgn x * (mval M' x - mval M x) =
    Δ ⟨T.cmap.face x.symm, T.cmap.face_mem _⟩ - Δ ⟨T.cmap.face x, T.cmap.face_mem _⟩

theorem face_eq_of_mem {F : T.cmap.faces} {x : G.Dart} (hx : x ∈ F.1) : T.cmap.face x = F.1 := by
  obtain ⟨d, hd⟩ := (mem_orbits _).1 F.2
  rw [← hd] at hx ⊢
  exact orbitOf_eq_of_mem _ hx

/-- Within a class (equal direction counts) the passage from `M` to `M'` has an integer lift. -/
theorem exists_lift (M M' : G.Subgraph) (hM : M.IsPerfectMatching) (hM' : M'.IsPerfectMatching)
    (h0 : T.count M 0 = T.count M' 0) (h2 : T.count M 2 = T.count M' 2) :
    ∃ Δ, T.IsLift M M' Δ ∧ ∀ F, ∃ n : ℤ, Δ F = n := by
  classical
  rcases isEmpty_or_nonempty G.Dart with hD | ⟨⟨x₀⟩⟩
  · refine ⟨0, fun x => (hD.false x).elim, fun F => ?_⟩
    obtain ⟨d, _⟩ := (mem_orbits _).1 F.2
    exact (hD.false d).elim
  have hne : Nonempty G.Dart := ⟨x₀⟩
  let c : G.Dart → ℚ := fun x => T.sgn x * (mval M' x - mval M x)
  have hcl : T.cmap.IsClosed c := by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · show T.sgn y.symm * (mval M' y.symm - mval M y.symm) = _
      rw [T.sgn_symm, mval_symm, mval_symm]; ring
    · rw [T.labelling.sum_vert]
      have hr : ∀ z, T.cmap.rot z = T.rot z := fun _ => rfl
      simp only [c, hr, T.sgn_rot]
      have e1 := T.sum_mval_vert M hM y
      have e2 := T.sum_mval_vert M' hM' y
      rw [T.labelling.sum_vert] at e1 e2
      simp only [hr] at e1 e2
      linear_combination T.sgn y * e2 - T.sgn y * e1
  have hzero : ∀ t : ZMod 6, (t = 0 ∨ t = 2) → T.labelling.labelSum t c = 0 := by
    intro t ht
    rw [CMap.Labelling.labelSum_apply]
    have : ∀ y ∈ (univ.filter fun y : G.Dart => T.labelling.lab y = t),
        c y = mval M' y - mval M y := by
      intro y hy
      have hy' : T.label y = t := (Finset.mem_filter.1 hy).2
      have hb : T.IsBlack y := T.isBlack_of_label_even hy' (by rcases ht with h | h <;> simp [h])
      simp [c, sgn, hb]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    have e1 : T.count M' t = ∑ y ∈ (univ.filter fun y : G.Dart => T.labelling.lab y = t),
        mval M' y := CMap.Labelling.labelSum_apply _ _ _
    have e2 : T.count M t = ∑ y ∈ (univ.filter fun y : G.Dart => T.labelling.lab y = t),
        mval M y := CMap.Labelling.labelSum_apply _ _ _
    rw [← e1, ← e2]
    rcases ht with rfl | rfl
    · rw [h0, sub_self]
    · rw [h2, sub_self]
  obtain ⟨h, hh⟩ := T.labelling.exact T.cmap_connected hcl (hzero 0 (Or.inl rfl))
    (hzero 2 (Or.inr rfl))
  -- normalise at the face of `x₀`
  let F₀ : T.cmap.faces := ⟨T.cmap.face x₀, T.cmap.face_mem _⟩
  refine ⟨fun F => h F₀ - h F, fun x => ?_, ?_⟩
  · have := congrFun hh x
    rw [CMap.cob_apply] at this
    show c x = _
    rw [← this]
    simp only
    have : T.cmap.rev x = x.symm := rfl
    rw [this]; ring
  · -- integrality, by connectivity
    have hc_int : ∀ x, ∃ n : ℤ, c x = n := by
      intro x
      refine ⟨(if T.IsBlack x then 1 else -1) *
        ((if M'.Adj x.fst x.snd then 1 else 0) - (if M.Adj x.fst x.snd then 1 else 0)), ?_⟩
      simp only [c, sgn, mval]
      push_cast
      split_ifs <;> norm_num
    have key : ∀ x, ∃ n : ℤ, h F₀ - h ⟨T.cmap.face x, T.cmap.face_mem _⟩ = n := by
      intro x
      induction T.cmap_connected x₀ x with
      | refl => exact ⟨0, by simp [F₀]⟩
      | @tail a b _ hab ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm⟩ := hc_int a
        have hca := congrFun hh a
        rw [CMap.cob_apply] at hca
        rcases hab with rfl | rfl
        · refine ⟨n + m, ?_⟩
          have e : T.cmap.face (T.cmap.rot a) = T.cmap.face (T.cmap.rev a) := T.cmap.face_rot a
          simp only [e]
          push_cast
          linarith
        · refine ⟨n + m, ?_⟩
          push_cast
          linarith
    intro F
    obtain ⟨d, hd⟩ := (mem_orbits _).1 F.2
    obtain ⟨n, hn⟩ := key d
    refine ⟨n, ?_⟩
    have e : (⟨T.cmap.face d, T.cmap.face_mem d⟩ : T.cmap.faces) = F := Subtype.ext hd
    rw [← e]; exact hn

/-- Two lifts of the same passage differ by a constant. -/
theorem lift_unique {M M' : G.Subgraph} {Δ Δ' : T.cmap.faces → ℚ} (h : T.IsLift M M' Δ)
    (h' : T.IsLift M M' Δ') (x y : G.Dart) :
    Δ' ⟨T.cmap.face x, T.cmap.face_mem _⟩ - Δ ⟨T.cmap.face x, T.cmap.face_mem _⟩ =
      Δ' ⟨T.cmap.face y, T.cmap.face_mem _⟩ - Δ ⟨T.cmap.face y, T.cmap.face_mem _⟩ := by
  have h0 : T.cmap.cob (Δ' - Δ) = 0 := by
    funext z
    rw [CMap.cob_apply]
    have e1 := h z
    have e2 := h' z
    simp only [Pi.sub_apply, Pi.zero_apply]
    have : T.cmap.rev z = z.symm := rfl
    rw [this]
    linarith
  exact T.cmap.cob_eq_zero_const T.cmap_connected h0 x y

/-- A lift of the passage from `M` to `M'` that is constant forces `M = M'` on all darts. -/
theorem mval_eq_of_lift_const {M M' : G.Subgraph} {Δ : T.cmap.faces → ℚ}
    (h : T.IsLift M M' Δ) (hc : ∀ F F', Δ F = Δ F') (x : G.Dart) : mval M' x = mval M x := by
  have e := h x
  rw [hc ⟨T.cmap.face x.symm, _⟩ ⟨T.cmap.face x, T.cmap.face_mem _⟩, sub_self] at e
  have hs : T.sgn x ≠ 0 := by unfold sgn; split_ifs <;> norm_num
  have := (mul_eq_zero.1 e).resolve_left hs
  linarith

/-- No dart of `H` is discordant: the double bonds of `H` are its darts with black tails. -/
def TypeA (M : G.Subgraph) (H : Finset G.Dart) : Prop := ∀ x ∈ H, ¬ T.Discordant M x

/-- Every dart of `H` is discordant: the double bonds of `H` are its darts with white tails. -/
def TypeB (M : G.Subgraph) (H : Finset G.Dart) : Prop := ∀ x ∈ H, T.Discordant M x

/-- Flipping a hexagon of type A raises the lift by one on that hexagon. -/
theorem isLift_flip (M : G.Subgraph) (H : T.cmap.faces) (hA : T.TypeA M H.1) :
    T.IsLift M (flip M {H.1}) (fun F => if F = H then 1 else 0) := by
  classical
  intro x
  rw [mval_flip, onBoundary_singleton_iff]
  have hfx : ∀ z, (⟨T.cmap.face z, T.cmap.face_mem _⟩ : T.cmap.faces) = H ↔ z ∈ H.1 := by
    intro z
    constructor
    · intro hz
      rw [← hz]; exact self_mem_orbitOf _ z
    · intro hz; exact Subtype.ext (T.face_eq_of_mem hz)
  by_cases h1 : x ∈ H.1
  · have h2 : x.symm ∉ H.1 := by
      intro h2
      -- a hexagon does not contain both darts of a bond
      have hhex : H.1 ∈ T.hexes := by rw [T.hexes_eq]; rw [← T.cmap_faces]; exact H.2
      have hinj := Finset.card_image_iff.1 (by
        rw [(T.hexagon _ hhex).2, (T.hexagon _ hhex).1] : (H.1.image fun d : G.Dart => d.fst).card = H.1.card)
      have e1 : (faceNext T.rot x).fst = x.symm.fst := by
        rw [T.toHexSystem.faceNext_fst]; rfl
      have hnx : faceNext T.rot x ∈ H.1 := by
        rw [← T.face_eq_of_mem h1]
        show T.cmap.faceNext x ∈ orbitOf T.cmap.faceNext x
        rw [mem_orbitOf]
        exact ⟨1, by rw [zpow_one]⟩
      have := hinj hnx h2 e1
      -- `rot x.symm = x.symm` contradicts degree three
      have hfix : T.rot x.symm = x.symm := this
      have hp := T.period_rot x.symm
      have : period T.rot x.symm ≤ 1 := period_le _ _ one_pos (by simpa using hfix)
      omega
    have hA1 := hA x h1
    simp only [h1, h2, true_or, ite_true, (hfx x).2 h1, (hfx x.symm).not.2 h2, ite_false]
    unfold Discordant at hA1
    by_cases hb : T.IsBlack x <;> by_cases hm : M.Adj x.fst x.snd <;>
      simp_all [sgn, mval]
  · by_cases h2 : x.symm ∈ H.1
    · have hA1 := hA x.symm h2
      simp only [h1, h2, or_true, ite_true, (hfx x).not.2 h1, (hfx x.symm).2 h2, ite_false]
      unfold Discordant at hA1
      rw [T.isBlack_symm] at hA1
      have hadj : M.Adj x.symm.fst x.symm.snd ↔ M.Adj x.fst x.snd := M.adj_comm _ _
      rw [hadj] at hA1
      by_cases hb : T.IsBlack x <;> by_cases hm : M.Adj x.fst x.snd <;>
        simp_all [sgn, mval]
    · simp [h1, h2, (hfx x).not.2 h1, (hfx x.symm).not.2 h2]

/-- Along a discordant dart a lift with `M' ≥ M`-type constraints does not decrease. -/
theorem lift_le_of_discordant {M M' : G.Subgraph} {Δ : T.cmap.faces → ℚ} (h : T.IsLift M M' Δ)
    {x : G.Dart} (hx : T.Discordant M x) :
    Δ ⟨T.cmap.face x, T.cmap.face_mem _⟩ ≤ Δ ⟨T.cmap.face x.symm, T.cmap.face_mem _⟩ := by
  classical
  have e := h x
  have hm' : 0 ≤ mval M' x ∧ mval M' x ≤ 1 := by
    unfold mval; split_ifs <;> norm_num
  rcases hx with ⟨hb, hm⟩ | ⟨hb, hm⟩
  · have hs : T.sgn x = 1 := by simp [sgn, hb]
    have hmx : mval M x = 0 := by simp [mval, hm]
    rw [hs, hmx] at e; linarith [hm'.1]
  · have hs : T.sgn x = -1 := by simp [sgn, hb]
    have hmx : mval M x = 1 := by simp [mval, hm]
    rw [hs, hmx] at e; linarith [hm'.2]

/-- **The upward step.** -/
theorem upward_step (M M' : G.Subgraph) (hM : M.IsPerfectMatching)
    (hpos : ∀ t, 0 < T.count M t) (Δ : T.cmap.faces → ℚ) (hΔ : T.IsLift M M' Δ)
    (hne : ∃ F, 0 < Δ F) : ∃ F, T.TypeA M F.1 ∧ 0 < Δ F := by
  classical
  by_contra hcon
  push Not at hcon
  have hx : ∀ F : T.cmap.faces, 0 < Δ F → ∃ x ∈ F.1, T.Discordant M x := by
    intro F hF
    by_contra hno
    push Not at hno
    exact absurd (hcon F hno) (not_le.2 hF)
  obtain ⟨F₀, hF₀⟩ := hne
  obtain ⟨d₀, -⟩ := (mem_orbits _).1 F₀.2
  have : Nonempty G.Dart := ⟨d₀⟩
  choose! xd hxd hdisc using hx
  let step : T.cmap.faces → T.cmap.faces := fun F => ⟨T.cmap.face (xd F).symm, T.cmap.face_mem _⟩
  let seq : ℕ → T.cmap.faces := fun k => step^[k] F₀
  have hseq_succ : ∀ k, seq (k + 1) = step (seq k) := fun k =>
    Function.iterate_succ_apply' step k F₀
  have hpos_seq : ∀ k, 0 < Δ (seq k) := by
    intro k
    induction k with
    | zero => exact hF₀
    | succ k ih =>
      rw [hseq_succ]
      have hle := T.lift_le_of_discordant hΔ (hdisc _ ih)
      have e : (⟨T.cmap.face (xd (seq k)), T.cmap.face_mem _⟩ : T.cmap.faces) = seq k :=
        Subtype.ext (T.face_eq_of_mem (hxd _ ih))
      rw [e] at hle
      exact lt_of_lt_of_le ih hle
  -- pigeonhole
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (Fintype.card T.cmap.faces + 1)) (t := (univ : Finset T.cmap.faces))
    (f := seq) (by simp) (fun _ _ => mem_univ _)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hface : ∀ k, T.cmap.face (xd (seq k)) = (seq k).1 :=
    fun k => T.face_eq_of_mem (hxd _ (hpos_seq k))
  refine T.no_discordant_cycle M hM hpos (n := j - i) (by omega) (fun k => xd (seq (i + k)))
    (fun k _ => ?_) ?_ (fun k _ => hdisc _ (hpos_seq _))
  · rw [show i + (k + 1) = (i + k) + 1 by ring, hface, hseq_succ]
  · rw [show i + (j - i) = j by omega, add_zero, hface, hface, heq]

end Nanotorus

end ClarFries
