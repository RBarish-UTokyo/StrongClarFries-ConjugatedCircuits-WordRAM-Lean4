module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Algebra.BigOperators.Associated

/-!
# Comparing integers modulo a random prime

Two integers `a ≠ b` with `|a - b| < 2^b` agree modulo at most `b` primes (a nonzero integer of
at most `b` bits has at most `b` prime divisors, `RandomPrime.card_dvd_le`), and there are many
primes: `2^N ≤ (N + 1) · N^π(N)`
(`RandomPrime.two_pow_le`, from Chebyshev's bound on `lcm(1, …, N)`). So comparing `a` and `b`
modulo a prime drawn uniformly from the primes up to `N` errs with probability at most
`b / π(N)` (`RandomPrime.error_le`), and `π(N) ≥ (N - log₂(N + 1)) / log₂ N`.
-/

@[expose] public section

namespace NestedDissection

namespace RandomPrime

open Finset

/-- **A nonzero integer of at most `b` bits has at most `b` prime divisors** in any set of
primes. -/
theorem card_dvd_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {z : ℤ} (hz : z ≠ 0) {b : ℕ}
    (hb : z.natAbs < 2 ^ b) : (S.filter fun p : ℕ => p ∣ z.natAbs).card ≤ b := by
  classical
  set T := S.filter fun p : ℕ => p ∣ z.natAbs
  have hdvd : ∏ p ∈ T, p ∣ z.natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hS p (mem_filter.1 hp).1).prime)
      (fun p hp => (mem_filter.1 hp).2)
  have hle : ∏ p ∈ T, p ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hz) hdvd
  have h2 : 2 ^ T.card ≤ ∏ p ∈ T, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => (hS p (mem_filter.1 hp).1).two_le
  by_contra h
  have : 2 ^ b < 2 ^ T.card := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- **The primes up to `N` are many**: `2^N ≤ (N + 1) · N^π(N)`. -/
theorem two_pow_le (N : ℕ) : 2 ^ N ≤ (N + 1) * N ^ Nat.primeCounting N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  refine (Chebyshev.two_pow_le_mul_lcmUpto N).trans (Nat.mul_le_mul_left _ ?_)
  rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting, ← prod_const]
  exact prod_le_prod' fun p _ => Nat.pow_log_le_self p (by omega)

/-- **The error of a comparison modulo a random prime.** Among the primes up to `N`, those
modulo which two distinct integers `a`, `b` with `|a - b| < 2^k` agree are at most `k`. -/
theorem error_le {a b : ℤ} (hab : a ≠ b) {k : ℕ} (hk : (a - b).natAbs < 2 ^ k) (N : ℕ) :
    ((Nat.primesLE N).filter fun p => (a : ZMod p) = b).card ≤ k := by
  classical
  have e : ((Nat.primesLE N).filter fun p => (a : ZMod p) = b) =
      (Nat.primesLE N).filter fun p : ℕ => p ∣ (a - b).natAbs := by
    refine filter_congr fun p _ => ?_
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm, Int.natCast_dvd]
  rw [e]
  exact card_dvd_le (fun p hp => Nat.prime_of_mem_primesLE hp) (sub_ne_zero.2 hab) hk

end RandomPrime

end NestedDissection
