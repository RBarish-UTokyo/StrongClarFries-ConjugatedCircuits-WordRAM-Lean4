module

public import ClarFries.Decide.Words

/-!
# Bipartite matchings of a graph in compressed form: the mathematics

The vertices `v < nv d` with flag at least `3` are the *atoms* of a bipartite graph, black if the
flag is `3` and white otherwise; the neighbours of an atom `u` are the targets of its slots
`off u ≤ i < off (u + 1)` (`GAdj`). A matching is stored as a function `μ` on the vertices, with
`μ v = w + 1` if `v` is matched to `w` and `μ v = 0` if `v` is free (`IsMat`).

* `card_le_of_cover`: a set `ZB` of black atoms containing the free ones, and a set `ZW` of white
  atoms containing every neighbour of `ZB`, all matched to atoms of `ZB`, certify that no matching
  matches more black atoms than `μ`; hence `perfect_of_cover`: if some matching is perfect, so is
  `μ`.
-/

@[expose] public section

namespace ClarFries

namespace Code

open Finset

/-- An atom of the graph. -/
def IsAtom (d : List ℕ) (v : ℕ) : Prop := v < nv d ∧ 3 ≤ flag d v

/-- A black atom. -/
def IsBlack (d : List ℕ) (v : ℕ) : Prop := v < nv d ∧ flag d v = 3

/-- A white atom. -/
def IsWhite (d : List ℕ) (v : ℕ) : Prop := v < nv d ∧ 4 ≤ flag d v

/-- Adjacency of the graph: a slot of `u` points to `w`. -/
def GAdj (d : List ℕ) (u w : ℕ) : Prop :=
  IsAtom d u ∧ ∃ i, off d u ≤ i ∧ i < off d (u + 1) ∧ tgt d i = w

/-- Well-formed graphs: adjacency is symmetric and joins black to white atoms. -/
structure GraphOK (d : List ℕ) : Prop where
  symm : ∀ u w, GAdj d u w → GAdj d w u
  bip : ∀ u w, GAdj d u w → IsBlack d u → IsWhite d w
  bip' : ∀ u w, GAdj d u w → IsWhite d u → IsBlack d w

/-- `μ` is a matching of the graph. -/
def IsMat (d : List ℕ) (μ : ℕ → ℕ) : Prop :=
  (∀ v, μ v ≠ 0 → IsAtom d v) ∧
    ∀ v, μ v ≠ 0 → GAdj d v (μ v - 1) ∧ μ (μ v - 1) = v + 1

/-- `μ` matches every atom. -/
def IsPerfect (d : List ℕ) (μ : ℕ → ℕ) : Prop := ∀ v, IsAtom d v → μ v ≠ 0

/-- The black atoms matched by `μ`. -/
noncomputable def matchedB (d : List ℕ) (μ : ℕ → ℕ) : Finset ℕ := by
  classical exact (range (nv d)).filter fun v => IsBlack d v ∧ μ v ≠ 0

theorem mem_matchedB {d : List ℕ} {μ : ℕ → ℕ} {x : ℕ} :
    x ∈ matchedB d μ ↔ IsBlack d x ∧ μ x ≠ 0 := by
  classical
  unfold matchedB
  simp only [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem black_atom {d : List ℕ} {v : ℕ} (h : IsBlack d v) : IsAtom d v := ⟨h.1, h.2.ge⟩

theorem white_atom {d : List ℕ} {v : ℕ} (h : IsWhite d v) : IsAtom d v := ⟨h.1, by have := h.2; omega⟩

theorem black_or_white {d : List ℕ} {v : ℕ} (h : IsAtom d v) : IsBlack d v ∨ IsWhite d v := by
  rcases Nat.eq_or_lt_of_le h.2 with h' | h'
  · exact Or.inl ⟨h.1, h'.symm⟩
  · exact Or.inr ⟨h.1, h'⟩

theorem not_black_white {d : List ℕ} {v : ℕ} (hb : IsBlack d v) (hw : IsWhite d v) : False := by
  have := hb.2; have := hw.2; omega

/-- **The cover certificate.** -/
theorem card_le_of_cover {d : List ℕ} (hG : GraphOK d) {μ : ℕ → ℕ} (hμ : IsMat d μ)
    {ZB ZW : Finset ℕ} (hZB : ∀ v ∈ ZB, IsBlack d v) (hfree : ∀ v, IsBlack d v → μ v = 0 → v ∈ ZB)
    (hnb : ∀ u ∈ ZB, ∀ w, GAdj d u w → w ∈ ZW)
    (hZW : ∀ w ∈ ZW, μ w ≠ 0 ∧ μ w - 1 ∈ ZB)
    {ν : ℕ → ℕ} (hν : IsMat d ν) : (matchedB d ν).card ≤ (matchedB d μ).card := by
  classical
  -- the cover: black atoms outside `ZB`, and `ZW`
  let K : Finset ℕ := ((range (nv d)).filter fun v => IsBlack d v ∧ v ∉ ZB) ∪ ZW
  -- every black atom matched by `ν` has a vertex of `K` on its edge
  have h1 : (matchedB d ν).card ≤ K.card := by
    refine card_le_card_of_injOn (fun v => if v ∈ ZB then ν v - 1 else v) (fun v hv => ?_)
      (fun v hv v' hv' h => ?_)
    · simp only [matchedB, coe_filter, Set.mem_ofPred_eq, mem_range] at hv
      simp only [K, coe_union, coe_filter, Set.mem_union, Set.mem_ofPred_eq, mem_range, mem_coe]
      split_ifs with hz
      · right; exact hnb v hz _ (hν.2 v hv.2.2).1
      · left; exact ⟨hv.1, hv.2.1, hz⟩
    · simp only [matchedB, coe_filter, Set.mem_ofPred_eq, mem_range] at hv hv'
      simp only at h
      split_ifs at h with hz hz' hz'
      · have e := (hν.2 v hv.2.2).2; have e' := (hν.2 v' hv'.2.2).2
        rw [h] at e; omega
      · -- `ν v - 1` is white, `v'` is black
        exfalso
        have hw := hG.bip _ _ (hν.2 v hv.2.2).1 hv.2.1
        rw [h] at hw; exact not_black_white hv'.2.1 hw
      · exfalso
        have hw := hG.bip _ _ (hν.2 v' hv'.2.2).1 hv'.2.1
        rw [← h] at hw; exact not_black_white hv.2.1 hw
      · exact h
  -- every vertex of `K` is matched by `μ`, to a black atom determining it
  have h2 : K.card ≤ (matchedB d μ).card := by
    refine card_le_card_of_injOn (fun v => if v ∈ ZW then μ v - 1 else v) (fun v hv => ?_)
      (fun v hv v' hv' h => ?_)
    · simp only [K, coe_union, coe_filter, Set.mem_union, Set.mem_ofPred_eq, mem_range,
        mem_coe] at hv
      simp only [matchedB, coe_filter, Set.mem_ofPred_eq, mem_range]
      split_ifs with hz
      · obtain ⟨hm, hb⟩ := hZW v hz
        have := hZB _ hb
        refine ⟨this.1, this, ?_⟩
        rw [(hμ.2 v hm).2]; omega
      · rcases hv with ⟨hn, hb, hnz⟩ | hv
        · refine ⟨hn, hb, fun h0 => hnz (hfree v hb h0)⟩
        · exact absurd hv hz
    · simp only [K, coe_union, coe_filter, Set.mem_union, Set.mem_ofPred_eq, mem_range,
        mem_coe] at hv hv'
      simp only at h
      split_ifs at h with hz hz' hz'
      · have e := (hμ.2 v (hZW v hz).1).2; have e' := (hμ.2 v' (hZW v' hz').1).2
        rw [h] at e; omega
      · exfalso
        rcases hv' with ⟨-, -, hnz⟩ | hv'
        · exact hnz (h ▸ (hZW v hz).2)
        · exact hz' hv'
      · exfalso
        rcases hv with ⟨-, -, hnz⟩ | hv
        · exact hnz (h.symm ▸ (hZW v' hz').2)
        · exact hz hv
      · exact h
  omega

/-- **The cover certificate with a separating set.** If the neighbours of `ZB` lie in `ZW` or in
`C`, every matching matches at most `|C|` more black atoms than `μ`. -/
theorem card_le_of_cover_sep {d : List ℕ} (hG : GraphOK d) {μ : ℕ → ℕ} (hμ : IsMat d μ)
    {ZB ZW : Finset ℕ} (hZB : ∀ v ∈ ZB, IsBlack d v) (hfree : ∀ v, IsBlack d v → μ v = 0 → v ∈ ZB)
    {C : Finset ℕ} (hnb : ∀ u ∈ ZB, ∀ w, GAdj d u w → w ∈ ZW ∨ w ∈ C)
    (hZW : ∀ w ∈ ZW, μ w ≠ 0 ∧ μ w - 1 ∈ ZB)
    {ν : ℕ → ℕ} (hν : IsMat d ν) : (matchedB d ν).card ≤ (matchedB d μ).card + C.card := by
  classical
  -- the cover: black atoms outside `ZB`, and `ZW`
  let K : Finset ℕ := ((range (nv d)).filter fun v => IsBlack d v ∧ v ∉ ZB) ∪ ZW
  -- every black atom matched by `ν` has a vertex of `K` on its edge
  have h1 : (matchedB d ν).card ≤ (K ∪ C).card := by
    refine card_le_card_of_injOn (fun v => if v ∈ ZB then ν v - 1 else v) (fun v hv => ?_)
      (fun v hv v' hv' h => ?_)
    · simp only [matchedB, coe_filter, Set.mem_ofPred_eq, mem_range] at hv
      simp only [K, coe_union, coe_filter, Set.mem_union, Set.mem_ofPred_eq, mem_range, mem_coe]
      split_ifs with hz
      · rcases hnb v hz _ (hν.2 v hv.2.2).1 with h | h
        · left; right; exact h
        · right; exact h
      · left; left; exact ⟨hv.1, hv.2.1, hz⟩
    · simp only [matchedB, coe_filter, Set.mem_ofPred_eq, mem_range] at hv hv'
      simp only at h
      split_ifs at h with hz hz' hz'
      · have e := (hν.2 v hv.2.2).2; have e' := (hν.2 v' hv'.2.2).2
        rw [h] at e; omega
      · -- `ν v - 1` is white, `v'` is black
        exfalso
        have hw := hG.bip _ _ (hν.2 v hv.2.2).1 hv.2.1
        rw [h] at hw; exact not_black_white hv'.2.1 hw
      · exfalso
        have hw := hG.bip _ _ (hν.2 v' hv'.2.2).1 hv'.2.1
        rw [← h] at hw; exact not_black_white hv.2.1 hw
      · exact h
  -- every vertex of `K` is matched by `μ`, to a black atom determining it
  have h2 : K.card ≤ (matchedB d μ).card := by
    refine card_le_card_of_injOn (fun v => if v ∈ ZW then μ v - 1 else v) (fun v hv => ?_)
      (fun v hv v' hv' h => ?_)
    · simp only [K, coe_union, coe_filter, Set.mem_union, Set.mem_ofPred_eq, mem_range,
        mem_coe] at hv
      simp only [matchedB, coe_filter, Set.mem_ofPred_eq, mem_range]
      split_ifs with hz
      · obtain ⟨hm, hb⟩ := hZW v hz
        have := hZB _ hb
        refine ⟨this.1, this, ?_⟩
        rw [(hμ.2 v hm).2]; omega
      · rcases hv with ⟨hn, hb, hnz⟩ | hv
        · refine ⟨hn, hb, fun h0 => hnz (hfree v hb h0)⟩
        · exact absurd hv hz
    · simp only [K, coe_union, coe_filter, Set.mem_union, Set.mem_ofPred_eq, mem_range,
        mem_coe] at hv hv'
      simp only at h
      split_ifs at h with hz hz' hz'
      · have e := (hμ.2 v (hZW v hz).1).2; have e' := (hμ.2 v' (hZW v' hz').1).2
        rw [h] at e; omega
      · exfalso
        rcases hv' with ⟨-, -, hnz⟩ | hv'
        · exact hnz (h ▸ (hZW v hz).2)
        · exact hz' hv'
      · exfalso
        rcases hv with ⟨-, -, hnz⟩ | hv
        · exact hnz (h.symm ▸ (hZW v' hz').2)
        · exact hz hv
      · exact h
  have := card_union_le K C
  omega

/-- **If some matching is perfect, a matching with a cover certificate is perfect.** -/
theorem perfect_of_cover {d : List ℕ} (hG : GraphOK d) {μ : ℕ → ℕ} (hμ : IsMat d μ)
    {ZB ZW : Finset ℕ} (hZB : ∀ v ∈ ZB, IsBlack d v) (hfree : ∀ v, IsBlack d v → μ v = 0 → v ∈ ZB)
    (hnb : ∀ u ∈ ZB, ∀ w, GAdj d u w → w ∈ ZW)
    (hZW : ∀ w ∈ ZW, μ w ≠ 0 ∧ μ w - 1 ∈ ZB)
    {ν : ℕ → ℕ} (hν : IsMat d ν) (hνp : IsPerfect d ν) : IsPerfect d μ := by
  classical
  have hle := card_le_of_cover hG hμ hZB hfree hnb hZW hν
  -- all black atoms are matched by `μ`
  have hB : ∀ v, IsBlack d v → μ v ≠ 0 := by
    intro v hv h0
    have hsub : matchedB d μ ⊂ matchedB d ν := by
      refine ⟨fun x hx => ?_, fun hsub => ?_⟩
      · simp only [matchedB, mem_filter, mem_range] at hx ⊢
        exact ⟨hx.1, hx.2.1, hνp x (black_atom hx.2.1)⟩
      · have : v ∈ matchedB d ν := by
          simp only [matchedB, mem_filter, mem_range]
          exact ⟨hv.1, hv, hνp v (black_atom hv)⟩
        have := hsub this
        simp only [matchedB, mem_filter, mem_range] at this
        exact this.2.2 h0
    have := card_lt_card hsub
    omega
  -- a free white atom would make the white atoms outnumber the black ones
  intro v hv
  rcases black_or_white hv with hb | hw
  · exact hB v hb
  · intro h0
    -- `ν` pairs the white atoms with the black atoms, `μ` pairs the black atoms into the
    -- matched white atoms
    let Wh : Finset ℕ := (range (nv d)).filter fun x => IsWhite d x
    let Bl : Finset ℕ := (range (nv d)).filter fun x => IsBlack d x
    have a : Wh.card ≤ Bl.card := by
      refine card_le_card_of_injOn (fun x => ν x - 1) (fun x hx => ?_) (fun x hx y hy h => ?_)
      · simp only [Wh, coe_filter, Set.mem_ofPred_eq, mem_range] at hx
        simp only [Bl, coe_filter, Set.mem_ofPred_eq, mem_range]
        have hb := hG.bip' _ _ (hν.2 x (hνp x (white_atom hx.2))).1 hx.2
        exact ⟨hb.1, hb⟩
      · simp only [Wh, coe_filter, Set.mem_ofPred_eq, mem_range] at hx hy
        have e := (hν.2 x (hνp x (white_atom hx.2))).2
        have e' := (hν.2 y (hνp y (white_atom hy.2))).2
        simp only at h; rw [h] at e; omega
    have b : Bl.card < Wh.card := by
      have hsub : Bl.image (fun x => μ x - 1) ⊂ Wh := by
        refine ⟨fun y hy => ?_, fun hsub => ?_⟩
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
          simp only [Bl, mem_filter, mem_range] at hx
          have hw' := hG.bip _ _ (hμ.2 x (hB x hx.2)).1 hx.2
          simp only [Wh, mem_filter, mem_range]; exact ⟨hw'.1, hw'⟩
        · have : v ∈ Bl.image (fun x => μ x - 1) := hsub (by
            simp only [Wh, mem_filter, mem_range]; exact ⟨hw.1, hw⟩)
          obtain ⟨x, hx, hxv⟩ := mem_image.1 this
          simp only [Bl, mem_filter, mem_range] at hx
          have := (hμ.2 x (hB x hx.2)).2
          rw [hxv] at this; omega
      have := card_lt_card hsub
      rw [card_image_of_injOn (fun x hx y hy h => by
        simp only [Bl, coe_filter, Set.mem_ofPred_eq, mem_range] at hx hy
        have e := (hμ.2 x (hB x hx.2)).2
        have e' := (hμ.2 y (hB y hy.2)).2
        rw [h] at e; omega)] at this
      exact this
    omega

end Code

end ClarFries