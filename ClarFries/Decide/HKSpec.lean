module

public import ClarFries.Decide.MatchSpec

/-!
# Hopcroft–Karp: the mathematics

`Levels d μ L s`: the levels of a breadth-first search for augmenting paths of the matching `μ`,
stored as `L b = k + 1` for a black atom at level `k` (`0`: unlabelled): the free black atoms are
at level `0`, the mate of a white adjacent to a black atom at level `k < s` is labelled at most
`k + 1`, and no white adjacent to a black atom at level `k < s` is free.

* `deficiency_le`: then every matching matches at most `n / s` more black atoms than `μ`
  (`s · (|ν| - |μ|) ≤ n`): for each level `i ≤ s` the whites first reached at level `i` separate
  the free black atoms from the free whites (`card_le_of_cover_sep`), and these sets are disjoint.
-/

@[expose] public section

namespace ClarFries

namespace Code

open Finset

/-- Levels of a search for augmenting paths, the free whites not reached before level `s`. -/
structure Levels (d : List ℕ) (μ L : ℕ → ℕ) (s : ℕ) : Prop where
  lblack : ∀ b, L b ≠ 0 → IsBlack d b
  root : ∀ b, IsBlack d b → μ b = 0 → L b = 1
  succ : ∀ u w, L u ≠ 0 → L u ≤ s → GAdj d u w → μ w ≠ 0 → L (μ w - 1) ≠ 0 ∧ L (μ w - 1) ≤ L u + 1
  nofree : ∀ u w, L u ≠ 0 → L u ≤ s → GAdj d u w → μ w ≠ 0

section
variable {d : List ℕ} {μ L : ℕ → ℕ} {s : ℕ}

open Classical in
/-- The whites first reached from a black atom labelled `i`. -/
noncomputable def firstAt (d : List ℕ) (L : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  (range (nv d)).filter fun w => (∃ u, L u = i ∧ GAdj d u w) ∧ ¬ ∃ u, 0 < L u ∧ L u < i ∧ GAdj d u w

/-- **Deficiency at one level.** -/
theorem card_le_firstAt (hG : GraphOK d) (hμ : IsMat d μ) (hL : Levels d μ L s) {i : ℕ}
    (hi1 : 1 ≤ i) (his : i ≤ s) {ν : ℕ → ℕ} (hν : IsMat d ν) :
    (matchedB d ν).card ≤ (matchedB d μ).card + (firstAt d L i).card := by
  classical
  have hatom : ∀ u w, GAdj d u w → w < nv d := fun u w h => by
    rcases black_or_white h.1 with hb | hw
    · exact (hG.bip _ _ h hb).1
    · exact (hG.bip' _ _ h hw).1
  refine card_le_of_cover_sep hG hμ (ZB := (range (nv d)).filter fun b => 0 < L b ∧ L b ≤ i)
    (ZW := (range (nv d)).filter fun w => ∃ u, 0 < L u ∧ L u < i ∧ GAdj d u w)
    (fun v hv => ?_) (fun v hv hv0 => ?_) (fun u hu w hw => ?_) (fun w hw => ?_) hν
  · simp only [mem_filter, mem_range] at hv
    exact hL.lblack v (by omega)
  · have := hL.root v hv hv0
    simp only [mem_filter, mem_range]; exact ⟨hv.1, by omega, by omega⟩
  · simp only [mem_filter, mem_range] at hu
    by_cases hlt : L u < i
    · left; simp only [mem_filter, mem_range]; exact ⟨hatom _ _ hw, u, hu.2.1, hlt, hw⟩
    · by_cases hlow : ∃ u', 0 < L u' ∧ L u' < i ∧ GAdj d u' w
      · left; simp only [mem_filter, mem_range]; exact ⟨hatom _ _ hw, hlow⟩
      · right; simp only [firstAt, mem_filter, mem_range]
        exact ⟨hatom _ _ hw, ⟨u, by omega, hw⟩, hlow⟩
  · simp only [mem_filter, mem_range] at hw
    obtain ⟨hwn, u, h1, h2, h3⟩ := hw
    have hm := hL.nofree u w (by omega) (by omega) h3
    obtain ⟨a, b⟩ := hL.succ u w (by omega) (by omega) h3 hm
    refine ⟨hm, ?_⟩
    simp only [mem_filter, mem_range]
    exact ⟨(hL.lblack _ a).1, by omega, by omega⟩

/-- **The deficiency bound.** -/
theorem deficiency_le (hG : GraphOK d) (hμ : IsMat d μ) (hL : Levels d μ L s) {ν : ℕ → ℕ}
    (hν : IsMat d ν) : s * ((matchedB d ν).card - (matchedB d μ).card) ≤ nv d := by
  classical
  -- the sets `firstAt i` for `1 ≤ i ≤ s` are disjoint subsets of the vertices
  have hdisj : ∀ i ∈ Icc 1 s, ∀ j ∈ Icc 1 s, i ≠ j →
      Disjoint (firstAt d L i) (firstAt d L j) := by
    intro i hi' j hj' hij
    have := (mem_Icc.1 hi').1; have := (mem_Icc.1 hj').1
    refine disjoint_left.2 fun w hi hj => ?_
    simp only [firstAt, mem_filter, mem_range] at hi hj
    obtain ⟨-, ⟨u, hu, hadj⟩, hno⟩ := hi
    obtain ⟨-, ⟨u', hu', hadj'⟩, hno'⟩ := hj
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hno' ⟨u, by omega, by omega, hadj⟩
    · exact hno ⟨u', by omega, by omega, hadj'⟩
  have hsum : ∑ i ∈ Icc 1 s, (firstAt d L i).card ≤ nv d := by
    rw [← card_biUnion hdisj]
    refine (card_le_card fun w hw => ?_).trans (card_range (nv d)).le
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hw
    simp only [firstAt, mem_filter] at hi; exact hi.1
  have hle : ∀ i ∈ Icc 1 s, (matchedB d ν).card - (matchedB d μ).card ≤ (firstAt d L i).card :=
    fun i hi => by
      have := card_le_firstAt hG hμ hL (mem_Icc.1 hi).1 (mem_Icc.1 hi).2 hν; omega
  have := sum_le_sum hle
  rw [sum_const_nat (fun _ _ => rfl), Nat.card_Icc, Nat.add_sub_cancel] at this
  omega

/-- An augmenting walk of `μ` with `t + 1` black atoms `b 0, …, b t` and whites `w 0, …, w t`. -/
def AugPath (d : List ℕ) (μ b w : ℕ → ℕ) (t : ℕ) : Prop :=
  IsBlack d (b 0) ∧ μ (b 0) = 0 ∧ (∀ i ≤ t, GAdj d (b i) (w i)) ∧
    (∀ i < t, μ (w i) = b (i + 1) + 1) ∧ μ (w t) = 0

/-- The level paths: augmenting walks of length `s` through the levels. -/
def LevelPath (d : List ℕ) (μ L : ℕ → ℕ) (s : ℕ) (b w : ℕ → ℕ) : Prop :=
  AugPath d μ b w s ∧ ∀ i ≤ s, L (b i) = i + 1

/-- **The shortest augmenting length grows** (Hopcroft–Karp). Let `μ'` be obtained from `μ` by
flipping along disjoint level paths covering the set `U`, a maximal such set: `μ'` agrees with `μ`
off `U`, matches every vertex of `U`, matches a white of `U` to a black atom one level below its
old mate (to a black atom at level `s` if it was free), and matches no black atom of `U` by an
old edge. Then every augmenting walk of `μ'` is longer than `s`. -/
theorem lt_of_augPath_flip (hL : Levels d μ L s) {μ' : ℕ → ℕ} {U : Finset ℕ}
    (hoff : ∀ v, v ∉ U → μ' v = μ v)
    (hU : ∀ v ∈ U, μ' v ≠ 0)
    (hwhite : ∀ v ∈ U, IsWhite d v → (μ v = 0 → L (μ' v - 1) = s + 1) ∧
      (μ v ≠ 0 → L (μ' v - 1) ≠ 0 ∧ L (μ' v - 1) + 1 = L (μ v - 1)))
    (hnew : ∀ x y, μ' x = y + 1 → y ∈ U → μ x ≠ y + 1)
    (hmax : ∀ b w, LevelPath d μ L s b w → ∃ i ≤ s, b i ∈ U ∨ w i ∈ U)
    (hG : GraphOK d) (hμ' : IsMat d μ') {b w : ℕ → ℕ} {t : ℕ} (hP : AugPath d μ' b w t) :
    s + 1 ≤ t := by
  obtain ⟨hb0, hf0, hadj, hm, hft⟩ := hP
  -- colours along the walk
  have hbB : ∀ i ≤ t, IsBlack d (b i) := by
    intro i hi
    induction i with
    | zero => exact hb0
    | succ i ih =>
      have hw := hG.bip _ _ (hadj i (by omega)) (ih (by omega))
      have hne : μ' (w i) ≠ 0 := by rw [hm i (by omega)]; omega
      have := hG.bip' _ _ (hμ'.2 _ hne).1 hw
      rwa [hm i (by omega), Nat.add_sub_cancel] at this
  have hwW : ∀ i ≤ t, IsWhite d (w i) := fun i hi => hG.bip _ _ (hadj i hi) (hbB i hi)
  -- the ends are free for `μ` and outside `U`
  have hb0U : b 0 ∉ U := fun h => hU _ h hf0
  have hb0f : μ (b 0) = 0 := by rw [← hoff _ hb0U]; exact hf0
  have hwtU : w t ∉ U := fun h => hU _ h hft
  have hwtf : μ (w t) = 0 := by rw [← hoff _ hwtU]; exact hft
  -- one step raises the level by at most one, and by one only outside `U`
  have hstep : ∀ i < t, L (b i) ≠ 0 → L (b i) ≤ s →
      L (b (i + 1)) ≠ 0 ∧ L (b (i + 1)) ≤ L (b i) + 1 ∧
        (L (b (i + 1)) = L (b i) + 1 → w i ∉ U) := by
    intro i hi h1 h2
    by_cases hwU : w i ∈ U
    · obtain ⟨ha, hb⟩ := hwhite _ hwU (hwW i hi.le)
      by_cases hmw : μ (w i) = 0
      · exact absurd (hL.nofree _ _ h1 h2 (hadj i hi.le)) (by rw [hmw]; omega)
      · obtain ⟨e0, e⟩ := hb hmw
        rw [hm i hi, Nat.add_sub_cancel] at e e0
        obtain ⟨a, c⟩ := hL.succ _ _ h1 h2 (hadj i hi.le) hmw
        exact ⟨e0, by omega, fun he => by omega⟩
    · have e : μ (w i) = b (i + 1) + 1 := by rw [← hoff _ hwU]; exact hm i hi
      have hmw : μ (w i) ≠ 0 := by rw [e]; omega
      obtain ⟨a, c⟩ := hL.succ _ _ h1 h2 (hadj i hi.le) hmw
      rw [e, Nat.add_sub_cancel] at a c
      exact ⟨a, c, fun _ => hwU⟩
  by_contra hlt
  push Not at hlt
  -- the levels along the walk
  have key : ∀ i ≤ t, L (b i) ≠ 0 ∧ L (b i) ≤ i + 1 := by
    intro i hi
    induction i with
    | zero => rw [hL.root _ hb0 hb0f]; omega
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨a, c, -⟩ := hstep i (by omega) h1 (by omega)
      exact ⟨a, by omega⟩
  obtain ⟨h1, h2⟩ := key t le_rfl
  have hts : t = s := by
    by_contra hne
    exact hL.nofree _ _ h1 (by omega) (hadj t le_rfl) hwtf
  subst hts
  have hLt : L (b t) = t + 1 := by
    by_contra hne
    exact hL.nofree _ _ h1 (by omega) (hadj t le_rfl) hwtf
  -- exact levels, hence every step outside `U`
  have hex' : ∀ k, ∀ i ≤ t, t - i = k → L (b i) = i + 1 := by
    intro k
    induction k with
    | zero => intro i hi hk; obtain rfl : i = t := by omega
              exact hLt
    | succ k ih =>
      intro i hi hk
      have := ih (i + 1) (by omega) (by omega)
      obtain ⟨-, c, -⟩ := hstep i (by omega) (key i hi).1 (by have := (key i hi).2; omega)
      have := (key i hi).2
      omega
  have hex : ∀ i ≤ t, L (b i) = i + 1 := fun i hi => hex' _ i hi rfl
  have hwU : ∀ i < t, w i ∉ U := fun i hi => by
    obtain ⟨-, -, e⟩ := hstep i hi (key i hi.le).1 (by rw [hex i hi.le]; omega)
    exact e (by rw [hex i hi.le, hex (i + 1) hi])
  have hbU : ∀ i ≤ t, b i ∉ U := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hb0U
    · intro hbi
      have e := hm (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at e
      have := hnew _ _ e hbi
      rw [← hoff _ (hwU (i - 1) (by omega))] at this
      exact this e
  obtain ⟨i, hi, h⟩ := hmax b w ⟨⟨hb0, hb0f, hadj, fun i hi => by
    rw [← hoff _ (hwU i hi)]; exact hm i hi, hwtf⟩, hex⟩
  rcases h with h | h
  · exact hbU i hi h
  · rcases Nat.lt_or_ge i t with h' | h'
    · exact hwU i h' h
    · obtain rfl : i = t := by omega
      exact hwtU h

/-- A level walk from the black atom `b` to a free white, avoiding the set `U`. -/
inductive ReachFree (d : List ℕ) (μ L : ℕ → ℕ) (s : ℕ) (U : ℕ → Prop) : ℕ → Prop
  | here {b w : ℕ} : ¬ U b → GAdj d b w → μ w = 0 → ¬ U w → L b = s + 1 → ReachFree d μ L s U b
  | step {b w : ℕ} : ¬ U b → GAdj d b w → μ w ≠ 0 → ¬ U w → L b ≤ s →
      L (μ w - 1) = L b + 1 → ReachFree d μ L s U (μ w - 1) → ReachFree d μ L s U b

theorem ReachFree.mono {U U' : ℕ → Prop} (hU : ∀ x, U x → U' x) {b : ℕ}
    (h : ReachFree d μ L s U' b) : ReachFree d μ L s U b := by
  induction h with
  | here h1 h2 h3 h4 h5 => exact .here (fun h => h1 (hU _ h)) h2 h3 (fun h => h4 (hU _ h)) h5
  | step h1 h2 h3 h4 h5 h6 _ ih =>
    exact .step (fun h => h1 (hU _ h)) h2 h3 (fun h => h4 (hU _ h)) h5 h6 ih

theorem ReachFree.not_mem {U : ℕ → Prop} {b : ℕ} (h : ReachFree d μ L s U b) : ¬ U b := by
  cases h with
  | here h1 => exact h1
  | step h1 => exact h1

/-- A level path avoiding `U` gives a level walk from its first black atom. -/
theorem reachFree_of_levelPath {U : ℕ → Prop} {b w : ℕ → ℕ} (hP : LevelPath d μ L s b w)
    (hav : ∀ i ≤ s, ¬ U (b i) ∧ ¬ U (w i)) : ReachFree d μ L s U (b 0) := by
  obtain ⟨⟨-, -, hadj, hm, hft⟩, hex⟩ := hP
  have key : ∀ j ≤ s, ReachFree d μ L s U (b (s - j)) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.sub_zero]
      exact .here (hav s le_rfl).1 (hadj s le_rfl) hft (hav s le_rfl).2 (hex s le_rfl)
    | succ j ih =>
      have e : s - j = s - (j + 1) + 1 := by omega
      have := ih (by omega)
      rw [e] at this
      have hm' := hm (s - (j + 1)) (by omega)
      refine .step (hav _ (by omega)).1 (hadj _ (by omega)) (by rw [hm']; omega)
        (hav _ (by omega)).2 (by rw [hex _ (by omega)]; omega) ?_ ?_
      · rw [hm', Nat.add_sub_cancel, hex _ (by omega), hex _ (by omega)]
      · rw [hm', Nat.add_sub_cancel]; exact this
  have := key s le_rfl
  rwa [Nat.sub_self] at this

/-- **Maximality from dead and used marks.** If every black atom at level `0` is used or has no
level walk to a free white avoiding the used set `U`, then every level path meets `U`. -/
theorem maximal_of_dead {U : ℕ → Prop}
    (hroot : ∀ b, L b = 1 → U b ∨ ¬ ReachFree d μ L s U b) {b w : ℕ → ℕ}
    (hP : LevelPath d μ L s b w) : ∃ i ≤ s, U (b i) ∨ U (w i) := by
  by_contra hno
  push Not at hno
  have hr := reachFree_of_levelPath hP (fun i hi => hno i hi)
  rcases hroot (b 0) (hP.2 0 (Nat.zero_le _)) with h | h
  · exact (hno 0 (Nat.zero_le _)).1 h
  · exact h hr

/-- The recorded new partners `nm` (`nm x = y + 1` for the new partner `y`, `0` off the used set)
of a set of disjoint level paths. -/
structure NewPartners (d : List ℕ) (μ L : ℕ → ℕ) (s : ℕ) (nm : ℕ → ℕ) : Prop where
  pair : ∀ x, nm x ≠ 0 → nm (nm x - 1) = x + 1 ∧ GAdj d x (nm x - 1)
  white_free : ∀ y, IsWhite d y → nm y ≠ 0 → μ y = 0 → L (nm y - 1) = s + 1
  white_mated : ∀ y, IsWhite d y → nm y ≠ 0 → μ y ≠ 0 →
    nm (μ y - 1) ≠ 0 ∧ L (nm y - 1) ≠ 0 ∧ L (nm y - 1) + 1 = L (μ y - 1)
  black : ∀ x, IsBlack d x → nm x ≠ 0 → μ x = 0 ∨ nm (μ x - 1) ≠ 0

/-- The matching after the flips. -/
def flipNm (μ nm : ℕ → ℕ) (x : ℕ) : ℕ := if nm x ≠ 0 then nm x else μ x

theorem flipNm_isMat (hG : GraphOK d) (hμ : IsMat d μ) {nm : ℕ → ℕ}
    (hN : NewPartners d μ L s nm) : IsMat d (flipNm μ nm) := by
  -- an old partner of an unused vertex is unused
  have hclose : ∀ x, nm x = 0 → μ x ≠ 0 → nm (μ x - 1) = 0 := by
    intro x hx hm
    by_contra hy
    have hadj := (hμ.2 x hm).1
    have hback := (hμ.2 x hm).2
    rcases black_or_white (hμ.1 x hm) with hb | hw
    · -- `μ x - 1` is a used white whose old mate `x` must be used
      have hyw := hG.bip _ _ hadj hb
      have := (hN.white_mated _ hyw hy (by rw [hback]; omega)).1
      rw [hback, Nat.add_sub_cancel] at this; exact this hx
    · have hyb := hG.bip' _ _ hadj hw
      rcases hN.black _ hyb hy with h | h
      · rw [hback] at h; omega
      · rw [hback, Nat.add_sub_cancel] at h; exact h hx
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · unfold flipNm at hv
    split_ifs at hv with h
    · exact (hN.pair v h).2.1
    · exact hμ.1 v hv
  · unfold flipNm at hv ⊢
    by_cases h : nm v ≠ 0
    · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true]
      obtain ⟨e, hadj⟩ := hN.pair v h
      refine ⟨hadj, ?_⟩
      rw [e]; simp
    · push Not at h
      simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hv ⊢
      refine ⟨(hμ.2 v hv).1, ?_⟩
      rw [hclose v h hv]; simp [(hμ.2 v hv).2]

/-- **The flips meet the conditions of `lt_of_augPath_flip`.** -/
theorem flipNm_conditions (hG : GraphOK d) (hμ : IsMat d μ) {nm : ℕ → ℕ}
    (hN : NewPartners d μ L s nm) :
    (∀ v, nm v = 0 → flipNm μ nm v = μ v) ∧ (∀ v, nm v ≠ 0 → flipNm μ nm v ≠ 0) ∧
    (∀ v, nm v ≠ 0 → IsWhite d v → (μ v = 0 → L (flipNm μ nm v - 1) = s + 1) ∧
      (μ v ≠ 0 → L (flipNm μ nm v - 1) ≠ 0 ∧ L (flipNm μ nm v - 1) + 1 = L (μ v - 1))) ∧
    (∀ x y, flipNm μ nm x = y + 1 → nm y ≠ 0 → μ x ≠ y + 1) := by
  refine ⟨fun v h => by simp [flipNm, h], fun v h => by simp [flipNm, h], fun v h hw => ?_,
    fun x y hxy hy hmx => ?_⟩
  · simp only [flipNm, h, ↓reduceIte, ne_eq, not_false_eq_true]
    exact ⟨hN.white_free v hw h, fun hm => (hN.white_mated v hw h hm).2⟩
  · -- `x` is used, since an unused vertex keeps its partner, which would then be unused
    have hx : nm x ≠ 0 := by
      intro h0
      simp only [flipNm, h0, ↓reduceIte, ne_eq, not_true_eq_false] at hxy
      have hm : μ x ≠ 0 := by rw [hxy]; omega
      have hadj := (hμ.2 x hm).1
      rcases black_or_white (hμ.1 x hm) with hb | hw
      · have hyw := hG.bip _ _ hadj hb
        rw [hxy, Nat.add_sub_cancel] at hyw
        have hmy : μ y = x + 1 := by
          have := (hμ.2 x hm).2; rwa [hxy, Nat.add_sub_cancel] at this
        have := (hN.white_mated y hyw hy (by rw [hmy]; omega)).1
        rw [hmy, Nat.add_sub_cancel] at this
        exact this h0
      · have hyb := hG.bip' _ _ hadj hw
        rw [hxy, Nat.add_sub_cancel] at hyb
        rcases hN.black y hyb hy with h | h
        · have := (hμ.2 x hm).2; rw [hxy, Nat.add_sub_cancel, h] at this; omega
        · have := (hμ.2 x hm).2; rw [hxy, Nat.add_sub_cancel] at this
          rw [this, Nat.add_sub_cancel] at h; exact h h0
    simp only [flipNm, hx, ↓reduceIte, ne_eq, not_false_eq_true] at hxy
    -- the old and new partners of `x` coincide: impossible by the levels
    have hpair := (hN.pair x hx).1
    rw [hxy, Nat.add_sub_cancel] at hpair
    have hadj := (hN.pair x hx).2
    rw [hxy, Nat.add_sub_cancel] at hadj
    rcases black_or_white hadj.1 with hb | hw
    · have hyw := hG.bip _ _ hadj hb
      have hmy : μ y = x + 1 := by have := (hμ.2 x (by rw [hmx]; omega)).2; rwa [hmx, Nat.add_sub_cancel] at this
      have := (hN.white_mated y hyw hy (by rw [hmy]; omega)).2.2
      rw [hpair, hmy, Nat.add_sub_cancel] at this; omega
    · have := (hN.white_mated x hw hx (by rw [hmx]; omega)).2.2
      rw [hxy, hmx, Nat.add_sub_cancel] at this; omega

/-- **One Hopcroft–Karp phase makes progress.** If the recorded new partners come from disjoint
level paths and every level-`0` black atom is used or dead, the flipped matching is a matching
whose augmenting walks are all longer than `s`. -/
theorem phase_progress (hG : GraphOK d) (hμ : IsMat d μ) (hL : Levels d μ L s) {nm : ℕ → ℕ}
    (hN : NewPartners d μ L s nm)
    (hroot : ∀ b, L b = 1 → nm b ≠ 0 ∨ ¬ ReachFree d μ L s (fun x => nm x ≠ 0) b) :
    IsMat d (flipNm μ nm) ∧
      ∀ b w t, AugPath d (flipNm μ nm) b w t → s + 1 ≤ t := by
  classical
  have hmat := flipNm_isMat hG hμ hN
  refine ⟨hmat, fun b w t hP => ?_⟩
  obtain ⟨hoff, hU, hwhite, hnew⟩ := flipNm_conditions hG hμ hN
  have hnmlt : ∀ x, nm x ≠ 0 → x < nv d := fun x h => (hN.pair x h).2.1.1
  let U : Finset ℕ := (range (nv d)).filter fun x => nm x ≠ 0
  have hmemU : ∀ x, x ∈ U ↔ nm x ≠ 0 := fun x => by
    simp only [U, mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hnmlt x h, h⟩⟩
  refine lt_of_augPath_flip hL (U := U) (fun v hv => hoff v (by
      by_contra h; exact hv ((hmemU v).2 h))) (fun v hv => hU v ((hmemU v).1 hv))
    (fun v hv hw => hwhite v ((hmemU v).1 hv) hw) (fun x y hxy hy => hnew x y hxy ((hmemU y).1 hy))
    (fun b w hlp => ?_) hG hmat hP
  obtain ⟨i, hi, h⟩ := maximal_of_dead hroot hlp
  exact ⟨i, hi, h.imp (fun h => (hmemU _).2 h) (fun h => (hmemU _).2 h)⟩

end

end Code

end ClarFries
