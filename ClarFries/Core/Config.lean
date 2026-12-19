module

public import ClarFries.Core.Count

/-!
# The configuration lemma

Let `S` be a set of pairwise disjoint hexagons alternating in a perfect matching `N`, with a Hall
pairing `π`, and let `T` be the set of hexagons alternating in `flip N S` but not in `N`. Then
`|T| ≤ |S|` (`config`).

Proof: by strong induction on `|S|`. In a counterexample, Step 1 makes every hexagon of `S` touch
two hexagons of `T`, Step 2 makes every `s` touch some `π s'` with `s' ≠ s`; then Steps 3 and 4 give
every hexagon of `T ∪ π(S)` two contacts with `S`, and the weight count gives
`6 (|T| + |S|) ≤ 12 |S|`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace HexSystem

variable {P : HexSystem G} (hc : P.CoreHyp)
include hc

theorem flip_single_isPerfectMatching {N : G.Subgraph} (hN : N.IsPerfectMatching)
    {s : Finset G.Dart} (hs : s ∈ P.hexes) (ha : P.IsAlternating N s) :
    (flip N {s}).IsPerfectMatching :=
  flip_isPerfectMatching hc hN (by simpa using hs)
    (by intro H hH H' hH' hne; simp at hH hH'; subst hH; subst hH'; exact absurd rfl hne)
    (by intro H hH; simp at hH; subst hH; exact ha)

/-- **The configuration lemma.** -/
theorem config (hp : P.AltProper) : ∀ (n : ℕ) {N : G.Subgraph} {S : Finset (Finset G.Dart)}
    {π : Finset G.Dart → Finset G.Dart}, S.card = n → N.IsPerfectMatching →
      P.IsPairing N S π → (P.newHexes N S).card ≤ S.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N S π hn hN h
  by_contra hlt
  push Not at hlt
  -- Step 1: every hexagon of `S` touches two new hexagons
  have s1 : ∀ s ∈ S, ∃ t₁ ∈ (P.newHexes N S), ∃ t₂ ∈ (P.newHexes N S), t₁ ≠ t₂ ∧ Touch t₁ s ∧ Touch t₂ s := by
    intro s hs
    by_contra hno
    have hle : ((P.newHexes N S).filter fun t => Touch t s).card ≤ 1 := by
      refine Finset.card_le_one.2 fun t₁ h₁ t₂ h₂ => ?_
      rw [mem_filter] at h₁ h₂
      by_contra hne
      exact hno ⟨t₁, h₁.1, t₂, h₂.1, hne, h₁.2, h₂.2⟩
    have hsub := filter_not_touch_subset hc hN h.subset h.alt s
    have ih' := ih (S.erase s).card (by have := Finset.card_pos.2 ⟨s, hs⟩; rw [card_erase_of_mem hs]; omega) rfl hN (h.erase hc s)
    have hcov : P.newHexes N S ⊆
        (P.newHexes N S).filter (fun t => Touch t s) ∪ P.newHexes N (S.erase s) := by
      intro t ht
      by_cases hts : Touch t s
      · exact mem_union_left _ (mem_filter.2 ⟨ht, hts⟩)
      · exact mem_union_right _ (hsub (mem_filter.2 ⟨ht, hts⟩))
    have := (card_le_card hcov).trans (card_union_le _ _)
    have hpos := Finset.card_pos.2 ⟨s, hs⟩
    rw [card_erase_of_mem hs] at ih'
    omega
  -- Step 2: every hexagon of `S` touches some `π s'`, `s' ≠ s`
  have s2 : ∀ s ∈ S, ∃ s' ∈ S, s' ≠ s ∧ Touch s (π s') := by
    intro s hs
    by_contra hno
    push Not at hno
    have hp2 := isPairing_flip_erase hc h hs hno
    have hN2 := flip_single_isPerfectMatching hc hN (h.subset hs) (h.alt s hs)
    have ih' := ih (S.erase s).card (by have := Finset.card_pos.2 ⟨s, hs⟩; rw [card_erase_of_mem hs]; omega) rfl hN2 hp2
    have hsub := step2_subset hc hN h hs hno
    have hone := card_only_s_le_one hc hp hN h hs
    have hcov : P.newHexes N S ⊆ (P.newHexes N S).filter (fun t => ∀ r ∈ S.erase s, ¬ Touch t r) ∪
        P.newHexes (flip N {s}) (S.erase s) := by
      intro t ht
      by_cases hts : ∃ r ∈ S.erase s, Touch t r
      · exact mem_union_right _ (hsub (mem_filter.2 ⟨ht, hts⟩))
      · push Not at hts
        exact mem_union_left _ (mem_filter.2 ⟨ht, hts⟩)
    have := (card_le_card hcov).trans (card_union_le _ _)
    have hpos := Finset.card_pos.2 ⟨s, hs⟩
    rw [card_erase_of_mem hs] at ih'
    omega
  -- Steps 3 and 4
  have s3 : ∀ t ∈ (P.newHexes N S), 2 ≤ (contacts S t).card := fun t ht => step3 hc hN h s2 ht
  have s4 : ∀ s ∈ S, 2 ≤ (contacts S (π s)).card := fun s hs => step4 hc hN h s1 hs
  -- the weight count
  have hM' := flip_isPerfectMatching hc hN h.subset h.disj h.alt
  set T' := P.newHexes N S ∪ S.image π with hT'
  set A := atomsOf S
  have hlow : ∀ t ∈ T', 6 ≤ ∑ v ∈ (atoms t).filter (· ∈ A), weight T' t v := by
    intro t ht
    rcases mem_union.1 ht with htT | htP
    · obtain ⟨htr, h1, -⟩ := mem_newHexes.1 htT
      refine six_le_weight hc hN h ht hM' h1 (fun y hy => ?_) (s3 t htT)
      obtain ⟨hyt, r, hr, hyr⟩ := mem_contacts.1 hy
      exact (new_contact hc hN h.subset h.alt h.disj htT hyt hr hyr).1
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 htP
      refine six_le_weight hc hN h ht hN (h.palt s hs) (fun y hy => ?_) (s4 s hs)
      obtain ⟨hyt, r, hr, hyr⟩ := mem_contacts.1 hy
      exact alt_touch_dbl hc hN (h.mem s hs) (h.subset hr) (h.palt s hs) (h.alt r hr) hyt hyr
  have hcomm : ∑ t ∈ T', ∑ v ∈ (atoms t).filter (· ∈ A), weight T' t v =
      ∑ v ∈ A, ∑ t ∈ T'.filter (fun t => v ∈ atoms t), weight T' t v := by
    apply Finset.sum_comm'
    intro t v
    simp only [mem_filter]
    tauto
  have hup : ∑ v ∈ A, ∑ t ∈ T'.filter (fun t => v ∈ atoms t), weight T' t v ≤ 2 * A.card := by
    calc _ ≤ ∑ _v ∈ A, 2 := Finset.sum_le_sum fun v hv => sum_weight_at_le hc hN h hv
      _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdisjT : Disjoint (P.newHexes N S) (S.image π) := by
    rw [Finset.disjoint_left]
    intro t ht htP
    obtain ⟨s, hs, rfl⟩ := mem_image.1 htP
    exact (mem_newHexes.1 ht).2.2 (h.palt s hs)
  have hcardT' : T'.card = (P.newHexes N S).card + S.card := by
    rw [card_union_of_disjoint hdisjT, card_image_of_injOn h.inj]
  have hA := card_atomsOf hc h.subset h.disj
  have hsum : 6 * T'.card ≤ ∑ t ∈ T', ∑ v ∈ (atoms t).filter (· ∈ A), weight T' t v := by
    calc 6 * T'.card = ∑ _t ∈ T', 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hlow
  rw [hcomm] at hsum
  have := hsum.trans hup
  rw [hcardT', hA] at this
  omega

end HexSystem

end ClarFries
