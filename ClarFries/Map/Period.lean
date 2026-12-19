module

public import ClarFries.Map.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Periods and orbit sizes

For a permutation `σ` of a finite type, `period σ d` is the least `p > 0` with `σ^p d = d`. The
orbit of `d` is `{σ^i d | i < period σ d}`, of size `period σ d`. A map `π` with
`π ∘ σ̂ = σ ∘ π` maps orbits onto orbits.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem exists_period (σ : Equiv.Perm D) (d : D) : ∃ p, 0 < p ∧ (σ ^ p) d = d :=
  ⟨orderOf σ, (isOfFinOrder_of_finite σ).orderOf_pos, by rw [pow_orderOf_eq_one]; rfl⟩

open Classical in
/-- The least positive `p` with `σ^p d = d`. -/
noncomputable def period (σ : Equiv.Perm D) (d : D) : ℕ := Nat.find (exists_period σ d)

section

variable (σ : Equiv.Perm D) (d : D)

theorem period_pos : 0 < period σ d := by
  classical
  exact (Nat.find_spec (exists_period σ d)).1

theorem pow_period : (σ ^ period σ d) d = d := by
  classical
  exact (Nat.find_spec (exists_period σ d)).2

theorem period_le {n : ℕ} (hn : 0 < n) (h : (σ ^ n) d = d) : period σ d ≤ n := by
  classical
  exact Nat.find_min' (exists_period σ d) ⟨hn, h⟩

theorem pow_mul_period (k : ℕ) : (σ ^ (period σ d * k)) d = d := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_period, ih]

theorem pow_mod_period (n : ℕ) : (σ ^ n) d = (σ ^ (n % period σ d)) d := by
  conv_lhs => rw [← Nat.mod_add_div n (period σ d), pow_add, Equiv.Perm.mul_apply,
    pow_mul_period]

theorem period_dvd_of_pow {n : ℕ} (h : (σ ^ n) d = d) : period σ d ∣ n := by
  rw [pow_mod_period] at h
  by_contra hnd
  have hpos : 0 < n % period σ d := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have := period_le σ d hpos h
  have := Nat.mod_lt n (period_pos σ d)
  omega

theorem pow_eq_self_iff (n : ℕ) : (σ ^ n) d = d ↔ period σ d ∣ n := by
  refine ⟨period_dvd_of_pow σ d, ?_⟩
  rintro ⟨k, rfl⟩
  exact pow_mul_period σ d k

theorem pow_injOn {i j : ℕ} (hi : i < period σ d) (hj : j < period σ d)
    (h : (σ ^ i) d = (σ ^ j) d) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  have hji : (σ ^ (j - i)) d = d := by
    apply (σ ^ i).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij]
    exact h.symm
  rcases Nat.eq_zero_or_pos (j - i) with h0 | h0
  · omega
  · have := period_le σ d h0 hji
    omega

theorem sameCycle_iff_exists_pow_lt {y : D} :
    σ.SameCycle d y ↔ ∃ i < period σ d, (σ ^ i) d = y := by
  constructor
  · intro h
    obtain ⟨n, -, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨n % period σ d, Nat.mod_lt _ (period_pos σ d), (pow_mod_period σ d n).symm⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, by simp⟩

theorem orbitOf_eq_image : orbitOf σ d = (range (period σ d)).image (fun i => (σ ^ i) d) := by
  ext y
  simp only [mem_orbitOf, sameCycle_iff_exists_pow_lt, mem_image, mem_range]

theorem card_orbitOf : (orbitOf σ d).card = period σ d := by
  rw [orbitOf_eq_image, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact pow_injOn σ d (by simpa using hi) (by simpa using hj) h

theorem pow_card_orbitOf : (σ ^ (orbitOf σ d).card) d = d := by
  rw [card_orbitOf]; exact pow_period σ d

end

/-- If every orbit of `σ` has `p` elements, there are `card D / p` orbits. -/
theorem card_orbits_mul (σ : Equiv.Perm D) {p : ℕ} (hp : ∀ d, period σ d = p) :
    (orbits σ).card * p = Fintype.card D := by
  have h := sum_orbits_sum σ (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  rw [← h, Finset.sum_congr rfl (g := fun _ => p), Finset.sum_const, smul_eq_mul]
  intro O hO
  obtain ⟨d, rfl⟩ := (mem_orbits σ).1 hO
  rw [card_orbitOf, hp]

section Projection

variable {D' : Type*} [Fintype D'] [DecidableEq D']
variable (σ' : Equiv.Perm D') (σ : Equiv.Perm D) (π : D' → D) (hπ : ∀ y, π (σ' y) = σ (π y))
include hπ

theorem proj_pow (n : ℕ) (y : D') : π ((σ' ^ n) y) = (σ ^ n) (π y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hπ, ih, ← Equiv.Perm.mul_apply, ← pow_succ']

theorem period_dvd_proj (y : D') : period σ (π y) ∣ period σ' y := by
  apply period_dvd_of_pow
  rw [← proj_pow σ' σ π hπ, pow_period]

theorem image_orbitOf (y : D') : (orbitOf σ' y).image π = orbitOf σ (π y) := by
  ext x
  simp only [mem_image, mem_orbitOf]
  constructor
  · rintro ⟨y', hy', rfl⟩
    obtain ⟨n, -, rfl⟩ := hy'.exists_nat_pow_eq
    rw [proj_pow σ' σ π hπ]
    exact ⟨n, by simp⟩
  · intro hx
    obtain ⟨n, -, rfl⟩ := hx.exists_nat_pow_eq
    exact ⟨(σ' ^ n) y, ⟨n, by simp⟩, proj_pow σ' σ π hπ n y⟩

/-- If the periods agree, `π` is injective on the orbit and sums can be transported. -/
theorem sum_orbitOf_proj {β : Type*} [AddCommMonoid β] (y : D')
    (hp : period σ' y = period σ (π y)) (g : D → β) :
    ∑ y' ∈ orbitOf σ' y, g (π y') = ∑ x ∈ orbitOf σ (π y), g x := by
  rw [← image_orbitOf σ' σ π hπ y, Finset.sum_image]
  have hcard : ((orbitOf σ' y).image π).card = (orbitOf σ' y).card := by
    rw [image_orbitOf σ' σ π hπ, card_orbitOf, card_orbitOf, hp]
  exact Finset.card_image_iff.1 hcard

end Projection

end ClarFries
