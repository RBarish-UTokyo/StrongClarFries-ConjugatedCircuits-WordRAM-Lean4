module

public import ClarFries.Core.Contact

/-!
# Opposite contacts

If a new hexagon `t` shares exactly one bond with the hexagons of `S`, namely the bond of `y₀ ∈ t`
with the hexagon `s ∈ S`, then every bond that `s` shares with a hexagon `p` alternating in `N` (not
in `S`) is the bond of `s` opposite to `y₀` (`opposite_contact`): its dart in `s` is
`next³ y₀.symm`.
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

/-- Alternation along a hexagon, by position. -/
theorem dbl_pow_iff {N : G.Subgraph} {H : Finset G.Dart} (hH : H ∈ P.hexes)
    (ha : P.IsAlternating N H) {b : G.Dart} (hb : b ∈ H) (hnb : ¬ Dbl N b) (i : ℕ) :
    Dbl N ((faceNext P.rot ^ i) b) ↔ i % 2 = 1 := by
  induction i with
  | zero => simpa using hnb
  | succ i ih =>
    have hmem : (faceNext P.rot ^ i) b ∈ H := by
      clear ih
      induction i with
      | zero => simpa using hb
      | succ j ihj =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact next_mem hc.faces hH ihj
    have := ha _ hmem
    rw [pow_succ', Equiv.Perm.mul_apply]
    show Dbl N (P.next ((faceNext P.rot ^ i) b)) ↔ _
    have e : Dbl N (P.next ((faceNext P.rot ^ i) b)) ↔ ¬ Dbl N ((faceNext P.rot ^ i) b) := by
      constructor
      · intro h h'; exact (this.1 h') h
      · intro h; by_contra h'; exact h (this.2 h')
    rw [e, ih]
    omega

/-- Two distinct hexagons through an atom force degree three there. -/
theorem rot_three {H H' : Finset G.Dart} (hH : H ∈ P.hexes) (hH' : H' ∈ P.hexes) (hne : H ≠ H')
    {x : G.Dart} (hx : x ∈ H) (hx' : P.rot x ∈ H') : P.rot (P.rot (P.rot x)) = x := by
  rcases hc.deg3 x with h | h
  · exact h
  · rcases hc.sectors H hH H' hH' hne x hx (P.rot x) hx' (P.rot_fst x).symm with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact absurd h.symm h'
    · exact absurd rfl h'

theorem next_next_ne {H : Finset G.Dart} (hH : H ∈ P.hexes) {x : G.Dart} (hx : x ∈ H) :
    P.next (P.next x) ≠ x := by
  intro h
  have h6 : period (faceNext P.rot) x = 6 := by
    rw [← card_orbitOf, ← faceOf_eq_orbitOf, hc.faces H hH x hx]
    exact (P.hexagon H hH).1
  have h' : (faceNext P.rot) ((faceNext P.rot) x) = x := h
  have := period_le (faceNext P.rot) x (by norm_num : 0 < 2)
    (by simpa [pow_succ, Equiv.Perm.mul_apply] using h')
  omega

variable {N : G.Subgraph} (hN : N.IsPerfectMatching) {S : Finset (Finset G.Dart)}
  (hS : S ⊆ P.hexes) (halt : ∀ s ∈ S, P.IsAlternating N s) (hdisj : PairwiseDisjoint S)
include hN hS halt hdisj

/-- **Opposite contacts.** -/
theorem opposite_contact {t : Finset G.Dart} (ht : t ∈ P.newHexes N S) {y₀ : G.Dart}
    (hy₀ : y₀ ∈ t) {s : Finset G.Dart} (hs : s ∈ S) (hy₀s : y₀.symm ∈ s)
    (honly : ∀ y ∈ t, (∃ r ∈ S, y.symm ∈ r) → y = y₀) {p : Finset G.Dart} (hp : p ∈ P.hexes)
    (hpS : p ∉ S) (hpalt : P.IsAlternating N p) {z : G.Dart} (hz : z ∈ s) (hzp : z.symm ∈ p) :
    z = (faceNext P.rot ^ 3) y₀.symm := by
  have htr := (mem_newHexes.1 ht).1
  have hsr := hS hs
  set b := y₀.symm with hbdef
  have hnb : ¬ Dbl N b := fun h =>
    (new_contact hc hN hS halt hdisj ht hy₀ hs hy₀s).2 ((dbl_symm N _).1 h)
  have hzd : Dbl N z := alt_touch_dbl hc hN hsr hp (halt s hs) hpalt hz hzp
  rw [hex_eq_image hc hsr hy₀s] at hz
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
  have hodd := (dbl_pow_iff hc hsr (halt s hs) hy₀s hnb i).1 hzd
  have hts : t ≠ s := fun h => new_not_mem hc hN hS halt ht (h ▸ hs)
  rw [mem_range] at hi
  interval_cases i
  · simp at hodd
  · -- `z = rot y₀`: a second contact at the tail of `y₀`
    exfalso
    have hz1 : (faceNext P.rot ^ 1) b = P.rot y₀ := by
      rw [pow_one]; show P.rot y₀.symm.symm = P.rot y₀; rw [SimpleGraph.Dart.symm_symm]
    rw [hz1] at hzd hzp
    have hrs : P.rot y₀ ∈ s := by rw [← hz1]; exact next_mem hc.faces hsr hy₀s
    have h3 := rot_three hc htr hsr hts hy₀ hrs
    -- `p` leaves the tail of `y₀` by `rot (rot y₀) = (prev y₀).symm`
    have hpq : (P.prev y₀).symm ∈ p := by
      have := next_mem hc.faces hp hzp
      rw [next_eq, SimpleGraph.Dart.symm_symm] at this
      have e : P.rot (P.rot y₀) = (P.prev y₀).symm := by
        apply P.rot.injective
        rw [rot_prev_symm, h3]
      rwa [e] at this
    have hnd : ¬ Dbl N (P.prev y₀) := by
      intro h
      have e := eq_of_dbl hN (by rw [prev_symm_fst, P.rot_fst]) ((dbl_symm N _).2 h) hzd
      have e2 : P.rot (P.rot y₀) = (P.prev y₀).symm := by
        apply P.rot.injective; rw [rot_prev_symm, h3]
      rw [e] at e2
      exact hc.rot_ne y₀ (P.rot.injective e2)
    obtain ⟨r, hr, hr', -⟩ := mixed_single hc hN hS halt hdisj ht hp hpS hpalt
      (prev_mem hc.faces htr hy₀) hpq hnd
    have := honly _ (prev_mem hc.faces htr (prev_mem hc.faces htr hy₀)) ⟨r, hr, hr'⟩
    apply next_next_ne hc htr hy₀
    conv_lhs => rw [← this]
    rw [next_prev, next_prev]
  · simp at hodd
  · rfl
  · simp at hodd
  · -- `z = prev b`: a second contact at the head of `y₀`
    exfalso
    have h6 := next_pow_six hc hsr hy₀s
    have hz5 : (faceNext P.rot ^ 5) b = P.prev b := by
      have : P.next ((faceNext P.rot ^ 5) b) = b := by
        have e : P.next ((faceNext P.rot ^ 5) b) = (faceNext P.rot ^ 6) b := by
          rw [pow_succ' (faceNext P.rot) 5, Equiv.Perm.mul_apply]; rfl
        rw [e, h6]
      calc (faceNext P.rot ^ 5) b = P.prev (P.next ((faceNext P.rot ^ 5) b)) :=
            (prev_next _).symm
        _ = P.prev b := by rw [this]
    rw [hz5] at hzd hzp
    have hx : P.next y₀ ∈ t := next_mem hc.faces htr hy₀
    have e1 : P.next y₀ = P.rot b := rfl
    have h3 := rot_three hc hsr htr hts.symm hy₀s (by rw [← e1]; exact hx)
    -- `p` enters the head of `y₀` along the bond of `next y₀`
    have hpq : (P.next y₀).symm ∈ p := by
      have := prev_mem hc.faces hp hzp
      have e : P.prev (P.prev b).symm = (P.next y₀).symm := by
        rw [e1]; simp only [prev, SimpleGraph.Dart.symm_symm]
        congr 1
        apply P.rot.injective
        rw [Equiv.apply_symm_apply]
        apply P.rot.injective
        rw [Equiv.apply_symm_apply, h3]
      rwa [e] at this
    have hnd : ¬ Dbl N (P.next y₀) := by
      intro h
      have e := eq_of_dbl hN (by rw [prev_symm_fst, e1, P.rot_fst])
        ((dbl_symm N _).2 hzd) h
      rw [e1] at e
      have : P.rot.symm b = P.rot b := by simpa [prev] using e
      have h2 : P.rot (P.rot b) = b := by
        have := congrArg P.rot this; rw [Equiv.apply_symm_apply] at this; exact this.symm
      rw [h2] at h3
      exact hc.rot_ne b h3
    obtain ⟨r, hr, hr', -⟩ := mixed_single' hc hN hS halt hdisj ht hp hpS hpalt hx hpq hnd
    have := honly _ (next_mem hc.faces htr hx) ⟨r, hr, hr'⟩
    exact next_next_ne hc htr hy₀ this

end HexSystem

end ClarFries
