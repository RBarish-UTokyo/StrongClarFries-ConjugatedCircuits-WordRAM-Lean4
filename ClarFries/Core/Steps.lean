module

public import ClarFries.Core.Reduce

/-!
# Steps 3 and 4 of the configuration lemma

`contacts S H`: the darts of `H` whose reverse lies on a hexagon of `S` (the bonds that `H` shares
with the hexagons of `S`).

* Step 3 (`step3`): if every `s ∈ S` touches some `π s'` with `s' ≠ s`, every new hexagon has at
  least two contacts.
* Step 4 (`step4`): if every `s ∈ S` touches two new hexagons, every `π s` has at least two
  contacts.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable {P : HexSystem G}

open Classical in
/-- The darts of `H` whose reverse lies on a hexagon of `S`. -/
noncomputable def contacts (S : Finset (Finset G.Dart)) (H : Finset G.Dart) : Finset G.Dart :=
  H.filter fun y => ∃ r ∈ S, y.symm ∈ r

theorem mem_contacts {S : Finset (Finset G.Dart)} {H : Finset G.Dart} {y : G.Dart} :
    y ∈ contacts S H ↔ y ∈ H ∧ ∃ r ∈ S, y.symm ∈ r := by
  classical
  simp [contacts]

variable (hc : P.CoreHyp)
include hc

/-- **Step 3.** -/
theorem step3 {N : G.Subgraph} (hN : N.IsPerfectMatching) {S : Finset (Finset G.Dart)}
    {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing N S π)
    (h2 : ∀ s ∈ S, ∃ s' ∈ S, s' ≠ s ∧ Touch s (π s')) {t : Finset G.Dart}
    (ht : t ∈ P.newHexes N S) : 2 ≤ (contacts S t).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y₀, hy₀, s, hs, hy₀s⟩ := new_touch hc hN h.subset h.alt ht
  have hmem : y₀ ∈ contacts S t := mem_contacts.2 ⟨hy₀, s, hs, hy₀s⟩
  have honly : ∀ y ∈ t, (∃ r ∈ S, y.symm ∈ r) → y = y₀ := by
    intro y hy hyr
    have hy' : y ∈ contacts S t := mem_contacts.2 ⟨hy, hyr⟩
    exact Finset.card_le_one.1 (by omega) y hy' y₀ hmem
  obtain ⟨z, hz, hzp⟩ := h.touch s hs
  obtain ⟨s', hs', hne, z', hz', hz'p⟩ := h2 s hs
  have e1 := opposite_contact hc hN h.subset h.alt h.disj ht hy₀ hs hy₀s honly (h.mem s hs)
    (h.not_mem hc hs) (h.palt s hs) hz hzp
  have e2 := opposite_contact hc hN h.subset h.alt h.disj ht hy₀ hs hy₀s honly (h.mem s' hs')
    (h.not_mem hc hs') (h.palt s' hs') hz' hz'p
  have hzz : z = z' := e1.trans e2.symm
  rw [hzz] at hzp
  have := hex_eq_of_mem hc.faces (h.mem s hs) (h.mem s' hs') hzp hz'p
  exact hne (h.inj hs' hs this.symm)

/-- **Step 4.** -/
theorem step4 {N : G.Subgraph} (hN : N.IsPerfectMatching) {S : Finset (Finset G.Dart)}
    {π : Finset G.Dart → Finset G.Dart} (h : P.IsPairing N S π)
    (h1 : ∀ s ∈ S, ∃ t₁ ∈ P.newHexes N S, ∃ t₂ ∈ P.newHexes N S, t₁ ≠ t₂ ∧ Touch t₁ s ∧
      Touch t₂ s) {s : Finset G.Dart} (hs : s ∈ S) : 2 ≤ (contacts S (π s)).card := by
  have hsr := h.subset hs
  have hpr := h.mem s hs
  have hpS := h.not_mem hc hs
  have hpalt := h.palt s hs
  obtain ⟨z, hz, hzp⟩ := h.touch s hs
  have hzd : Dbl N z := alt_touch_dbl hc hN hsr hpr (h.alt s hs) hpalt hz hzp
  have c1 : z.symm ∈ contacts S (π s) :=
    mem_contacts.2 ⟨hzp, s, hs, by rw [SimpleGraph.Dart.symm_symm]; exact hz⟩
  -- it suffices to find a second contact
  suffices hsec : ∃ y ∈ contacts S (π s), y ≠ z.symm by
    obtain ⟨y, hy, hne⟩ := hsec
    exact Finset.one_lt_card.2 ⟨y, hy, z.symm, c1, hne⟩
  -- the darts of `s` by which new hexagons touch it are single, at positions 1, 3, 5 from `z`
  have pos : ∀ t ∈ P.newHexes N S, ∀ y ∈ t, y.symm ∈ s →
      y.symm = (faceNext P.rot ^ 1) z ∨ y.symm = (faceNext P.rot ^ 3) z ∨
        y.symm = (faceNext P.rot ^ 5) z := by
    intro t ht y hy hys
    have hnd := (new_contact hc hN h.subset h.alt h.disj ht hy hs hys).2
    have hz' : z ∈ s := hz
    rw [hex_eq_image hc hsr hz', mem_image] at hys
    obtain ⟨j, hj, hjy⟩ := hys
    rw [mem_range] at hj
    -- alternation: the darts at even positions from `z` are double
    have hpar : ∀ i, Dbl N ((faceNext P.rot ^ i) z) ↔ i % 2 = 0 := by
      intro i
      induction i with
      | zero => simpa using hzd
      | succ i ih =>
        have hm : (faceNext P.rot ^ i) z ∈ s := by
          rw [hex_eq_image hc hsr hz']
          clear ih
          induction i with
          | zero => exact mem_image.2 ⟨0, by simp, rfl⟩
          | succ k _ =>
            have : (faceNext P.rot ^ (k + 1)) z ∈ s := by
              have hk : ∀ k : ℕ, (faceNext P.rot ^ k) z ∈ s := by
                intro k
                induction k with
                | zero => simpa using hz'
                | succ m ihm =>
                  rw [pow_succ', Equiv.Perm.mul_apply]
                  exact next_mem hc.faces hsr ihm
              exact hk _
            rwa [hex_eq_image hc hsr hz'] at this
        have ha := h.alt s hs _ hm
        rw [pow_succ', Equiv.Perm.mul_apply]
        show Dbl N (P.next ((faceNext P.rot ^ i) z)) ↔ _
        have e : Dbl N (P.next ((faceNext P.rot ^ i) z)) ↔ ¬ Dbl N ((faceNext P.rot ^ i) z) := by
          constructor
          · intro h' h''; exact (ha.1 h'') h'
          · intro h'; by_contra h''; exact h' (ha.2 h'')
        rw [e, ih]
        omega
    have : ¬ Dbl N ((faceNext P.rot ^ j) z) := by
      rw [hjy]; exact fun h' => hnd ((dbl_symm N y).1 h')
    rw [hpar] at this
    interval_cases j <;> simp_all
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, ⟨y₁, hy₁, hy₁s⟩, ⟨y₂, hy₂, hy₂s⟩⟩ := h1 s hs
  have hy12 : y₁ ≠ y₂ := by
    rintro rfl
    exact hne (hex_eq_of_mem hc.faces (mem_newHexes.1 ht₁).1 (mem_newHexes.1 ht₂).1 hy₁ hy₂)
  -- one of the two touching darts sits next to `z`
  obtain ⟨t, ht, y, hy, hys, hpos⟩ : ∃ t ∈ P.newHexes N S, ∃ y ∈ t, y.symm ∈ s ∧
      (y.symm = (faceNext P.rot ^ 1) z ∨ y.symm = (faceNext P.rot ^ 5) z) := by
    rcases pos t₁ ht₁ y₁ hy₁ hy₁s with e | e | e
    · exact ⟨t₁, ht₁, y₁, hy₁, hy₁s, Or.inl e⟩
    · rcases pos t₂ ht₂ y₂ hy₂ hy₂s with e' | e' | e'
      · exact ⟨t₂, ht₂, y₂, hy₂, hy₂s, Or.inl e'⟩
      · exfalso; apply hy12
        have := e.trans e'.symm
        rw [← SimpleGraph.Dart.symm_symm y₁, this, SimpleGraph.Dart.symm_symm]
      · exact ⟨t₂, ht₂, y₂, hy₂, hy₂s, Or.inr e'⟩
    · exact ⟨t₁, ht₁, y₁, hy₁, hy₁s, Or.inr e⟩
  have htr := (mem_newHexes.1 ht).1
  have hts : t ≠ s := fun e => new_not_mem hc hN h.subset h.alt ht (e ▸ hs)
  rcases hpos with hp1 | hp5
  · -- `y.symm = next z = rot z.symm`: work at the head of `z`
    set u := y.symm with hu
    have hu1 : u = P.rot z.symm := by rw [hp1]; rfl
    have hut : P.rot u ∈ t := by
      have := next_mem hc.faces htr hy
      rwa [next_eq] at this
    have h3 := rot_three hc hsr htr hts.symm (hu ▸ hys) hut
    set x := P.rot u with hx
    have hxs : x.symm = P.prev z.symm := by
      rw [prev]
      congr 1
      have hz' : z.symm = P.rot.symm u := by rw [hu1, Equiv.symm_apply_apply]
      rw [hz', hx]
      apply P.rot.injective
      rw [Equiv.apply_symm_apply]
      apply P.rot.injective
      rw [Equiv.apply_symm_apply]
      exact h3
    have hxp : x.symm ∈ π s := by rw [hxs]; exact prev_mem hc.faces hpr hzp
    have hnd : ¬ Dbl N x := by
      intro hdx
      have e := eq_of_dbl hN (show x.fst = z.symm.fst by
        rw [hx, P.rot_fst, hu1, P.rot_fst]) hdx ((dbl_symm N z).2 hzd)
      -- `rot u = z.symm = rot⁻¹ u` forces `rot (rot u) = u`
      have e2 : P.rot z.symm = u := hu1.symm
      rw [← e, hx] at e2
      have : P.rot u = u := by
        have h3' := h3
        rw [e2] at h3'
        exact h3'
      exact hc.rot_ne u this
    obtain ⟨r, hr, -, hrp⟩ := mixed_single' hc hN h.subset h.alt h.disj ht hpr hpS hpalt hut hxp hnd
    refine ⟨P.prev x.symm, mem_contacts.2 ⟨prev_mem hc.faces hpr hxp, r, hr, hrp⟩, ?_⟩
    intro e
    rw [hxs] at e
    have := next_next_ne hc hpr hzp
    apply this
    conv_lhs => rw [← e]
    rw [next_prev, next_prev]
  · -- `y.symm = prev z`: work at the tail of `z`
    have h6 := next_pow_six hc hsr hz
    have hyz : y.symm = P.prev z := by
      rw [hp5]
      have : P.next ((faceNext P.rot ^ 5) z) = z := by
        have e : P.next ((faceNext P.rot ^ 5) z) = (faceNext P.rot ^ 6) z := by
          rw [pow_succ' (faceNext P.rot) 5, Equiv.Perm.mul_apply]; rfl
        rw [e, h6]
      calc (faceNext P.rot ^ 5) z = P.prev (P.next ((faceNext P.rot ^ 5) z)) := (prev_next _).symm
        _ = P.prev z := by rw [this]
    have hzr : z = P.rot y := by
      have : P.next y.symm = z := by rw [hyz, next_prev]
      rw [← this, next_eq, SimpleGraph.Dart.symm_symm]
    have h3 := rot_three hc htr hsr hts hy (hzr ▸ hz)
    set x := P.prev y with hx
    have hxt : x ∈ t := prev_mem hc.faces htr hy
    have hxs : x.symm = P.rot z := by
      rw [hx, prev, SimpleGraph.Dart.symm_symm, hzr]
      apply P.rot.injective
      rw [Equiv.apply_symm_apply, h3]
    have hxp : x.symm ∈ π s := by
      rw [hxs]
      have := next_mem hc.faces hpr hzp
      rwa [next_eq, SimpleGraph.Dart.symm_symm] at this
    have hnd : ¬ Dbl N x := by
      intro hdx
      have e := eq_of_dbl hN (show x.symm.fst = z.fst by rw [hxs, P.rot_fst])
        ((dbl_symm N x).2 hdx) hzd
      rw [hxs] at e
      exact hc.rot_ne z e
    obtain ⟨r, hr, -, hrp⟩ := mixed_single hc hN h.subset h.alt h.disj ht hpr hpS hpalt hxt hxp hnd
    have hrx : P.rot x ∈ π s := by
      have := next_mem hc.faces hpr hxp
      rwa [next_eq, SimpleGraph.Dart.symm_symm] at this
    refine ⟨P.rot x, mem_contacts.2 ⟨hrx, r, hr, hrp⟩, ?_⟩
    intro e
    -- `rot x = next (next z.symm) = z.symm` contradicts the hexagon
    have e1 : P.next z.symm = x.symm := by
      rw [hxs, next_eq, SimpleGraph.Dart.symm_symm]
    have e2 : P.next x.symm = P.rot x := by rw [next_eq, SimpleGraph.Dart.symm_symm]
    apply next_next_ne hc hpr hzp
    rw [e1, e2, e]

end HexSystem

end ClarFries
