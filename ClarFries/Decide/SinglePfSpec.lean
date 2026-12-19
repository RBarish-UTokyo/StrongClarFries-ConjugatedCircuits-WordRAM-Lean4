module

public import ClarFries.Decide.SinglePfMain
public import ClarFries.Decide.SinglePfMath
public import ClarFries.Decide.PfaffianRun
public import ClarFries.Decide.Deterministic
public import ClarFries.Decide.Primality

/-!
# The Pfaffian decision as one program: the statement on skeletons

`onePf` with the orientation, ray, chain and primality programs of the library, on the input
`X.pfIn eF eD eV` (the rotation code, the number and the face numbers of the defects in increasing
order, and the template of the chain input), prints `[1]` iff the skeleton has a Kekulé structure
and no conjugated circuit (alternating cycle) encloses a defect.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ClarFries

open Finset WordRAM WordRAM.Machine WordRAM.Machine.Stmt
open Kasteleyn.Orient (pos rotW ofFun getD_ofFun getD_ofFun_ge)
open NestedDissection.DetMod (dim prm bm sS)

section lib

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The listed edges are the edges. -/
theorem Skeleton.length_edList : (edList G).length = G.edgeFinset.card := by
  classical
  rw [edList, Finset.length_toList]
  refine Finset.card_bij (fun x _ => x.edge) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    (fun e he => ?_)
  · simp only [SimpleGraph.mem_edgeFinset]; exact x.edge_mem
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases (SimpleGraph.dart_edge_eq_iff x y).1 hxy with h | h
    · exact h
    · rw [h] at hx; simp at hx; exact absurd hy (lt_asymm hx)
  · rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rcases lt_or_gt_of_ne (G.ne_of_adj he) with h | h
      · exact ⟨⟨(u, v), he⟩, by simp [h], rfl⟩
      · exact ⟨⟨(v, u), he.symm⟩, by simp [h], by simp [SimpleGraph.Dart.edge, Sym2.eq_swap]⟩

variable (X : Skeleton G) (eF : X.toRot.Face ≃ Fin (Fintype.card X.toRot.Face))
  (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V))

/-- The template with the prime, the bits and the counts filled in. -/
theorem Skeleton.setSg_sigIn (A C : List ℕ) (p : ℕ) :
    Single.setSg (X.sigIn eF eD eV 0 (fun _ => 0) (fun _ => 0)) A C p =
      X.sigIn eF eD eV p (fun t => A.getD t 0) (fun t => C.getD t 0) := by
  have h2 : (X.sigIn eF eD eV 0 (fun _ => 0) (fun _ => 0)).getD 2 0 = (edList G).length :=
    Skeleton.bm_sigIn
  have h3 : (X.sigIn eF eD eV 0 (fun _ => 0) (fun _ => 0)).getD 3 0 = Fintype.card G.Dart :=
    Skeleton.sS_sigIn
  have hl : ∀ q a b, (X.sigIn eF eD eV q a b).length =
      4 + 4 * (edList G).length + 2 * Fintype.card G.Dart := fun q a b => by
    simp [Skeleton.sigIn, ofFun]
  apply List.ext_getElem (by rw [Single.length_setSg, hl, hl])
  intro i h1 h2'
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2']
  rw [Single.length_setSg] at h1
  rw [Single.getD_setSg h1, h2, h3]
  rw [hl] at h1
  unfold Skeleton.sigIn
  rw [getD_ofFun h1, getD_ofFun h1]
  unfold Skeleton.sigW
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- The words of the template are at most the word bound of the pipeline for the prime `2`. -/
theorem Skeleton.getD_sigIn_zero_le (i : ℕ) :
    (X.sigIn eF eD eV 0 (fun _ => 0) (fun _ => 0)).getD i 0 ≤ X.pipeW 2 := by
  have hw := (Skeleton.sFull_sigIn (X := X) (eF := eF) (eD := eD) (eV := eV)
    (a := fun _ => 0) (b := fun _ => 0) Nat.prime_two (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _)).word_le i
  refine le_trans ?_ hw
  rcases Nat.lt_or_ge i (4 + 4 * (edList G).length + 2 * Fintype.card G.Dart) with h | h
  · unfold Skeleton.sigIn
    rw [getD_ofFun h, getD_ofFun h]
    unfold Skeleton.sigW
    split_ifs <;> first | omega | exact le_rfl
  · unfold Skeleton.sigIn; rw [getD_ofFun_ge h]; exact Nat.zero_le _

end lib

namespace Spec

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two defects with the same face are equal. -/
theorem Skeleton.defectFace_inj (X : Skeleton G) {D D' : Finset G.Dart} (hD : D ∈ X.defects)
    (hD' : D' ∈ X.defects) (h : X.defectFace hD = X.defectFace hD') : D = D' := by
  classical
  have hF := (mem_erase.1 (X.defects_subset hD)).2
  have hF' := (mem_erase.1 (X.defects_subset hD')).2
  have e1 : faceOf X.rot (X.dartOf hF) = D :=
    (show ∃ a, faceOf X.rot a = D from
      (Finset.mem_image.1 hF).elim fun a ha => ⟨a, ha.2⟩).choose_spec
  have e2 : faceOf X.rot (X.dartOf hF') = D' :=
    (show ∃ a, faceOf X.rot a = D' from
      (Finset.mem_image.1 hF').elim fun a ha => ⟨a, ha.2⟩).choose_spec
  have hs : (faceNext X.rot).SameCycle (X.dartOf hF) (X.dartOf hF') := Quotient.exact h
  rw [← e1, ← e2]
  ext x
  simp only [faceOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => hs.symm.trans hx, fun hx => hs.trans hx⟩

end Spec

/-- The primes below `qs`, when there are `K` of them, are the first `K` primes. -/
theorem prime_lt_iff_nth {qs K : ℕ} (h : Nat.count Nat.Prime qs = K) (q : ℕ) :
    (q < qs ∧ q.Prime) ↔ ∃ i < K, Nat.nth Nat.Prime i = q := by
  constructor
  · rintro ⟨hq, hp⟩
    refine ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hp⟩
    rw [← h]; exact Nat.count_strict_mono hp hq
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.nth_lt_of_lt_count (by rw [h]; exact hi), Nat.prime_nth_prime i⟩

/-- At least `K` primes lie below `16 K² + 1`. -/
theorem le_count_prime (K : ℕ) : K ≤ Nat.count Nat.Prime (K * K * 16 + 1) := by
  rcases K with _ | K
  · simp
  have h1 := nth_prime_le K
  have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime K + 1) = K + 1 := by
    simp [Nat.count_succ, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
      Nat.prime_nth_prime K]
  have h3 := Nat.count_monotone Nat.Prime
    (show Nat.nth Nat.Prime K + 1 ≤ (K + 1) * (K + 1) * 16 + 1 by
      have : 16 * (K + 1) ^ 2 = (K + 1) * (K + 1) * 16 := by ring
      omega)
  omega

end ClarFries

namespace ClarFries

namespace PfArith

/-- The basic bounds, for `N = n + 1`. -/
theorem core {n F S m Q W : ℕ} (hF : F ≤ 3 * n + 2) (hS : S ≤ 3 * n) (hm : m ≤ S)
    (hQ : Q = (m + m + 3) * (m + m + 3) * 16 + 1)
    (hW : W = Q * Q + Q + n * n + 4 * F + 7 * S + 4 * m + 16) :
    Q ≤ 577 * (n + 1) ^ 2 ∧ W ≤ 333600 * (n + 1) ^ 4 ∧ n * n ≤ (n + 1) ^ 2 ∧
      n ^ 2 ≤ (n + 1) ^ 2 ∧ n ^ 3 ≤ (n + 1) ^ 3 ∧ Nat.sqrt Q ≤ 25 * (n + 1) ∧
      12 * n * Nat.log 2 Q ≤ 6924 * (n + 1) ^ 3 ∧
      1 ≤ n + 1 ∧ n + 1 ≤ (n + 1) ^ 2 ∧ (n + 1) ^ 2 ≤ (n + 1) ^ 3 ∧
      (n + 1) ^ 3 ≤ (n + 1) ^ 4 ∧ (n + 1) ^ 4 ≤ (n + 1) ^ 5 ∧ (n + 1) ^ 5 ≤ (n + 1) ^ 7 := by
  have p : ∀ a b, a ≤ b → (n + 1) ^ a ≤ (n + 1) ^ b := fun a b h =>
    Nat.pow_le_pow_right (by omega) h
  have e2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := by ring
  have hK : (m + m + 3) * (m + m + 3) ≤ (6 * (n + 1)) * (6 * (n + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e36 : (6 * (n + 1)) * (6 * (n + 1)) = 36 * (n + 1) ^ 2 := by ring
  have h1 : Q ≤ 577 * (n + 1) ^ 2 := by
    have := p 0 2 (by omega); simp at this; omega
  have hQQ : Q * Q ≤ (577 * (n + 1) ^ 2) * (577 * (n + 1) ^ 2) := Nat.mul_le_mul h1 h1
  have e4 : (577 * (n + 1) ^ 2) * (577 * (n + 1) ^ 2) = 332929 * (n + 1) ^ 4 := by ring
  have hnn : n * n ≤ (n + 1) ^ 2 := by rw [e2]; exact Nat.mul_le_mul (by omega) (by omega)
  have h24 := p 2 4 (by omega)
  have h14 := p 1 4 (by omega)
  have h04 := p 0 4 (by omega)
  simp only [pow_one, pow_zero] at h14 h04
  have hsq : Nat.sqrt Q ≤ 25 * (n + 1) := by
    have : Q ≤ (25 * (n + 1)) * (25 * (n + 1)) := by
      have : (25 * (n + 1)) * (25 * (n + 1)) = 625 * (n + 1) ^ 2 := by ring
      omega
    have := Nat.sqrt_le_sqrt this
    rwa [Nat.sqrt_eq] at this
  have hlog : Nat.log 2 Q ≤ 577 * (n + 1) ^ 2 :=
    (Nat.log_le_self 2 Q).trans h1
  have h12 : 12 * n * Nat.log 2 Q ≤ (12 * (n + 1)) * (577 * (n + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) hlog
  have e3 : (12 * (n + 1)) * (577 * (n + 1) ^ 2) = 6924 * (n + 1) ^ 3 := by ring
  refine ⟨h1, by omega, hnn, Nat.pow_le_pow_left (by omega) 2,
    Nat.pow_le_pow_left (by omega) 3, hsq, by omega, by omega, ?_, p 2 3 (by omega),
    p 3 4 (by omega), p 4 5 (by omega), p 5 7 (by omega)⟩
  have := p 1 2 (by omega); simpa using this

end PfArith

end ClarFries

namespace ClarFries

namespace PfArith

/-- The word bound for the loops. -/
theorem bigL {lo lr ls lb ld li Lo Lr Ls Lb Ld Li r0 sg d S3 W Q Tq Tr Ts Tb Td L n F S m : ℕ}
    (hL : L = 4 * lo + 4 * lr + 4 * ls + 4 * lb + 4 * ld + 4 * li + Lo + Lr + Ls + Lb + Ld +
      Li + 1)
    (hr0 : r0 = 4 + F + 3 * S) (hsg : sg = 4 + 4 * m + 2 * S) (hS3 : S3 = S)
    (hd : d ≤ 3 * n) (hF : F ≤ 3 * n + 2) (hS : S ≤ 3 * n) (hm : m ≤ S)
    (hQ : Q = (m + m + 3) * (m + m + 3) * 16 + 1)
    (hW : W = Q * Q + Q + n * n + 4 * F + 7 * S + 4 * m + 16)
    (hTq : Tq = 8 * Nat.sqrt Q + 16) (hTr : Tr = 26 * F + 37 * S + 34) (hTs : Ts = 28 * m + 18)
    (hTb : Tb = 9 * (n * n) + 22 * m + 21)
    (hTd : Td = 11 * n ^ 3 + 37 * n ^ 2 + 12 * n * Nat.log 2 Q + 62 * n + 17) :
    (4 * lo + 4 * lr + 4 * ls + 4 * lb + 4 * ld + 4 * li + r0 + Lo + 2 * W + 3 + S3) +
      Q * (Li + 2 * W + 10 + (d + 1) *
        (r0 + sg + Lr + Ls + Lb + Ld + 8 * W + Tr + Ts + Tb + 30)) + Li +
      2 * W + Tq + 10 + (d + 1) * (r0 + sg + Lr + Ls + Lb + Ld + 8 * W + Tr + Ts + Tb + 30) +
      2 * r0 + sg + Lr + Ls + Lb + Ld + 8 * W + Tr + Ts + Tb + Td + d + 60 ≤
      10 ^ 11 * L * (n + 1) ^ 7 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := core hF hS hm hQ hW
  set N := n + 1 with hN
  have hL1 : 1 ≤ L := by omega
  have a4 : N ^ 4 ≤ L * N ^ 4 := Nat.le_mul_of_pos_left _ hL1
  have a5 : N ^ 5 ≤ L * N ^ 5 := Nat.le_mul_of_pos_left _ hL1
  have a7 : N ^ 7 ≤ L * N ^ 7 := Nat.le_mul_of_pos_left _ hL1
  have b4 : L ≤ L * N ^ 4 := Nat.le_mul_of_pos_right _ (by omega)
  have b45 : L * N ^ 4 ≤ L * N ^ 5 := Nat.mul_le_mul_left _ c12
  have b57 : L * N ^ 5 ≤ L * N ^ 7 := Nat.mul_le_mul_left _ c13
  have hMu : r0 + sg + Lr + Ls + Lb + Ld + 8 * W + Tr + Ts + Tb + 30 ≤ 2669401 * (L * N ^ 4) :=
    by omega
  have hP1 : (d + 1) * (r0 + sg + Lr + Ls + Lb + Ld + 8 * W + Tr + Ts + Tb + 30) ≤
      8008203 * (L * N ^ 5) := by
    have := Nat.mul_le_mul (show d + 1 ≤ 3 * N by omega) hMu
    have e : 3 * N * (2669401 * (L * N ^ 4)) = 8008203 * (L * N ^ 5) := by ring
    omega
  have hMo : Li + 2 * W + 10 + (d + 1) *
      (r0 + sg + Lr + Ls + Lb + Ld + 8 * W + Tr + Ts + Tb + 30) ≤ 8700000 * (L * N ^ 5) := by
    omega
  have hP2 := Nat.mul_le_mul c1 hMo
  have e2 : 577 * N ^ 2 * (8700000 * (L * N ^ 5)) = 5019900000 * (L * N ^ 7) := by ring
  have e3 : 10 ^ 11 * L * N ^ 7 = 100000000000 * (L * N ^ 7) := by ring
  rw [e3]
  omega

/-- The word bound before the loops. -/
theorem bigP {lo lr ls lb ld li Lo Lr Ls Lb Ld Li r0 sg d S3 W Q To L n F S m : ℕ}
    (hL : L = 4 * lo + 4 * lr + 4 * ls + 4 * lb + 4 * ld + 4 * li + Lo + Lr + Ls + Lb + Ld +
      Li + 1)
    (hr0 : r0 = 4 + F + 3 * S) (hsg : sg = 4 + 4 * m + 2 * S) (hS3 : S3 = S)
    (hd : d ≤ 3 * n) (hF : F ≤ 3 * n + 2) (hS : S ≤ 3 * n) (hm : m ≤ S)
    (hQ : Q = (m + m + 3) * (m + m + 3) * 16 + 1)
    (hW : W = Q * Q + Q + n * n + 4 * F + 7 * S + 4 * m + 16)
    (hTo : To = 36 * F + 39 * S + 27) :
    4 * lo + 4 * lr + 4 * ls + 4 * lb + 4 * ld + 4 * li + 4 * r0 + sg + d + Lo + Lr + Ls +
      Lb + Ld + Li + 12 * W + To + S3 + 100 ≤ 10 ^ 11 * L * (n + 1) ^ 7 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := core hF hS hm hQ hW
  set N := n + 1 with hN
  have hL1 : 1 ≤ L := by omega
  have a7 : N ^ 7 ≤ L * N ^ 7 := Nat.le_mul_of_pos_left _ hL1
  have b7 : L ≤ L * N ^ 7 := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : 10 ^ 11 * L * N ^ 7 = 100000000000 * (L * N ^ 7) := by ring
  rw [e3]
  omega

theorem bigQ {Q L n m S : ℕ} (hL : 1 ≤ L) (hS : S ≤ 3 * n) (hm : m ≤ S)
    (hQ : Q = (m + m + 3) * (m + m + 3) * 16 + 1) : Q + 1 ≤ 10 ^ 11 * L * (n + 1) ^ 7 ∧
      16 ≤ 10 ^ 11 * L * (n + 1) ^ 7 := by
  have hK : (m + m + 3) * (m + m + 3) ≤ (6 * (n + 1)) * (6 * (n + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e : (6 * (n + 1)) * (6 * (n + 1)) = 36 * (n + 1) ^ 2 := by ring
  have p : (n + 1) ^ 2 ≤ (n + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have p0 : 1 ≤ (n + 1) ^ 7 := Nat.one_le_pow _ _ (by omega)
  have a7 : (n + 1) ^ 7 ≤ L * (n + 1) ^ 7 := Nat.le_mul_of_pos_left _ hL
  have e3 : 10 ^ 11 * L * (n + 1) ^ 7 = 100000000000 * (L * (n + 1) ^ 7) := by ring
  rw [e3]
  omega

/-- The time bound. -/
theorem time {lo lr ls lb ld li r0 sg d dc S3 Q K To Tq Tr Ts Tb Td L n F S m W k : ℕ}
    (hL : 4 * (lo + lr + ls + lb + ld + li) + 1 ≤ L)
    (hr0 : r0 = 4 + F + 3 * S) (hsg : sg = 4 + 4 * m + 2 * S) (hS3 : S3 = S)
    (hd : d ≤ dc) (hF : F ≤ 3 * n + 2) (hS : S ≤ 3 * n) (hm : m ≤ S)
    (hQ : Q = (m + m + 3) * (m + m + 3) * 16 + 1) (hK : K = m + m + 3)
    (hW : W = Q * Q + Q + n * n + 4 * F + 7 * S + 4 * m + 16)
    (hTo : To = 36 * F + 39 * S + 27)
    (hTq : Tq = 8 * Nat.sqrt Q + 16) (hTr : Tr = 26 * F + 37 * S + 34) (hTs : Ts = 28 * m + 18)
    (hTb : Tb = 9 * (n * n) + 22 * m + 21)
    (hTd : Td = 11 * n ^ 3 + 37 * n ^ 2 + 12 * n * Nat.log 2 Q + 62 * n + 17)
    (hk : k ≤ 12 * (lo + lr + ls + lb + ld + li) + 7 * r0 + 60 * To + (60 * Tq + 57) * Q +
      ((d + 1) * (7 * r0 + 7 * sg + 14 * S3 + 60 * (Tr + Ts + Tb + Td) + 282) + 20) * K +
      200) :
    k + 1 ≤ 10 ^ 11 * L * (dc + 1) * (n + 1) ^ 4 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := core hF hS hm hQ hW
  set N := n + 1 with hN
  have hL1 : 1 ≤ L := by omega
  have hCu : 7 * r0 + 7 * sg + 14 * S3 + 60 * (Tr + Ts + Tb + Td) + 282 ≤ 451000 * N ^ 3 := by
    omega
  have hP1 := Nat.mul_le_mul (show d + 1 ≤ dc + 1 by omega) hCu
  have hP2 := Nat.mul_le_mul (show (d + 1) * (7 * r0 + 7 * sg + 14 * S3 +
    60 * (Tr + Ts + Tb + Td) + 282) + 20 ≤ (dc + 1) * (451000 * N ^ 3) + 20 from
      Nat.add_le_add_right hP1 20)
    (show K ≤ 6 * N by omega)
  have e1 : ((dc + 1) * (451000 * N ^ 3) + 20) * (6 * N) =
      2706000 * ((dc + 1) * N ^ 4) + 120 * N := by ring
  have hT := Nat.mul_le_mul (show 60 * Tq + 57 ≤ 13017 * N by omega) c1
  have e2 : 13017 * N * (577 * N ^ 2) = 7510809 * N ^ 3 := by ring
  have f1 : N ^ 3 ≤ (dc + 1) * N ^ 4 := c11.trans (Nat.le_mul_of_pos_left _ (by omega))
  have f2 : N ≤ (dc + 1) * N ^ 4 := (c9.trans c10).trans f1
  have f3 : 1 ≤ (dc + 1) * N ^ 4 := by omega
  have g1 : (dc + 1) * N ^ 4 ≤ L * ((dc + 1) * N ^ 4) := Nat.le_mul_of_pos_left _ hL1
  have g2 : L ≤ L * ((dc + 1) * N ^ 4) := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : 10 ^ 11 * L * (dc + 1) * N ^ 4 = 100000000000 * (L * ((dc + 1) * N ^ 4)) := by
    ring
  rw [e3]
  omega

end PfArith

end ClarFries

namespace ClarFries

namespace PfArith

theorem entry {L n F S m : ℕ} (hL : 1 ≤ L) (hF : F ≤ 3 * n + 2) (hS : S ≤ 3 * n) (hm : m ≤ S) :
    4 * F + 5 * S + 8 + n * n + 4 * m + 2 * S + 3 * n + 16 ≤ 10 ^ 11 * L * (n + 1) ^ 7 := by
  have hnn : n * n ≤ (n + 1) ^ 7 := by
    have : (n + 1) ^ 2 ≤ (n + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    have e : (n + 1) ^ 2 = (n + 1) * (n + 1) := by ring
    have := Nat.mul_le_mul (show n ≤ n + 1 by omega) (show n ≤ n + 1 by omega)
    omega
  have p1 : n + 1 ≤ (n + 1) ^ 7 := by
    have := Nat.pow_le_pow_right (show 0 < n + 1 by omega) (show 1 ≤ 7 by omega)
    simpa using this
  have a7 : (n + 1) ^ 7 ≤ L * (n + 1) ^ 7 := Nat.le_mul_of_pos_left _ hL
  have e3 : 10 ^ 11 * L * (n + 1) ^ 7 = 100000000000 * (L * (n + 1) ^ 7) := by ring
  rw [e3]
  omega

/-- Reading a concatenation. -/
theorem getD_append_le {l₁ l₂ : List ℕ} {B : ℕ} (h₁ : ∀ i, l₁.getD i 0 ≤ B)
    (h₂ : ∀ i, l₂.getD i 0 ≤ B) (i : ℕ) : (l₁ ++ l₂).getD i 0 ≤ B := by
  rcases Nat.lt_or_ge i l₁.length with h | h
  · rw [List.getD_append _ _ _ _ h]; exact h₁ i
  · rw [List.getD_append_right _ _ _ _ h]; exact h₂ _

end PfArith

end ClarFries

namespace ClarFries

section main
open WordRAM WordRAM.Machine WordRAM.Machine.Stmt Skeleton Kasteleyn Kasteleyn.Orient

set_option maxHeartbeats 400000 in
/-- **The Pfaffian decision as one program** (`Spec.PfaffianDecision`). -/
theorem pfaffian_single : Spec.PfaffianDecision := by
  classical
  obtain ⟨po, hpoE⟩ : ∃ p, p = compile Orient.orient 0 ++ [Instr.halt] := ⟨_, rfl⟩
  obtain ⟨pr, hprE⟩ : ∃ p, p = compile Orient.ray 0 ++ [Instr.halt] := ⟨_, rfl⟩
  obtain ⟨psg, hpsE⟩ : ∃ p, p = compile NestedDissection.DetMod.signs 0 ++ [Instr.halt] :=
    ⟨_, rfl⟩
  obtain ⟨pb, hpbE⟩ : ∃ p, p = compile NestedDissection.DetMod.build 0 ++ [Instr.halt] :=
    ⟨_, rfl⟩
  obtain ⟨pdm, hpdE⟩ : ∃ p, p = compile NestedDissection.DetMod.detMod 0 ++ [Instr.halt] :=
    ⟨_, rfl⟩
  obtain ⟨pip, hpiE⟩ : ∃ p, p = Primality.isPrime := ⟨_, rfl⟩
  have hpo : po.IsWord := hpoE ▸ Stmt.isWord_compile_halt (by kernel_rfl)
  have hpr : pr.IsWord := hprE ▸ Stmt.isWord_compile_halt (by kernel_rfl)
  have hps : psg.IsWord := hpsE ▸ Stmt.isWord_compile_halt (by kernel_rfl)
  have hpb : pb.IsWord := hpbE ▸ Stmt.isWord_compile_halt (by kernel_rfl)
  have hpd : pdm.IsWord := hpdE ▸ Stmt.isWord_compile_halt (by kernel_rfl)
  have hpI : pip.IsWord := hpiE ▸ Stmt.isWord_compile_halt (by kernel_rfl)
  obtain ⟨L, hL⟩ : ∃ L, L = 4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length +
      4 * pdm.length + 4 * pip.length + Interp.progLit po + Interp.progLit pr +
      Interp.progLit psg + Interp.progLit pb + Interp.progLit pdm + Interp.progLit pip + 1 :=
    ⟨_, rfl⟩
  refine ⟨compile (Single.onePf po pr psg pb pdm pip) 0 ++ [Instr.halt], 10 ^ 11 * L, 7,
    Stmt.isWord_compile_halt (Single.wordOnly_onePf po pr psg pb pdm pip), ?_⟩
  intro V _ _ G _ X eF eD eV
  obtain ⟨o, P, hO, hbit, hK, hR, hS⟩ := parity_pipeline (X := X.toLib) (eF := eF) (eD := eD)
    (eV := eV)
  have hZ := fun (p : ℕ) (hp : p.Prime) => X.toLib.z1_pipeline eF eD eV hbit hK hp
  rw [← hpoE] at hO
  simp only [← hprE] at hR
  simp only [← hpsE, ← hpbE, ← hpdE] at hS hZ
  have hP : ∀ D ∈ X.defects, X.toLib.DualPath D (P D) X.toLib.outer := fun D hD => (hR D hD).1
  set m := (edList G).length with hm
  have hF3 : (Fintype.card X.toLib.toRot.Face) ≤ 3 * (Fintype.card V) + 2 := card_face_le X.toLib
  have hS3 : (Fintype.card G.Dart) ≤ 3 * (Fintype.card V) := card_dart_le X.toLib
  have hmS : m ≤ (Fintype.card G.Dart) := edList_length_le (G := G)
  have hmE : m = G.edgeFinset.card := Skeleton.length_edList
  set R0 := Spec.rotEnc X.rot eF eD X.outerFace with hR0
  set DN := X.defNums eF with hDN
  set Sg := X.toLib.sigIn eF eD eV 0 (fun _ => 0) (fun _ => 0) with hSg
  set A := (List.range (Fintype.card G.Dart)).map o with hA
  -- the parts of the input
  have hR0L : R0 = Kasteleyn.Orient.rotEnc X.toLib.toRot eF eD X.toLib.outerFace :=
    (PfaffianRun.toLib_rotEnc X eF eD).symm
  have hR00 : R0.getD 0 0 = (Fintype.card X.toLib.toRot.Face) := by rw [hR0L]; exact Orient.nf_enc
  have hR01 : R0.getD 1 0 = (Fintype.card G.Dart) := by rw [hR0L]; exact Orient.nd_enc
  have hR0l : R0.length = 4 + R0.getD 0 0 + 3 * R0.getD 1 0 := by
    rw [hR00, hR01, hR0L]; exact Orient.length_enc
  have hSg0 : Sg.getD 0 0 = (Fintype.card V) := Skeleton.dim_sigIn
  have hSg2 : Sg.getD 2 0 = m := Skeleton.bm_sigIn
  have hSg3 : Sg.getD 3 0 = (Fintype.card G.Dart) := Skeleton.sS_sigIn
  have hSgL : Sg.length = 4 + 4 * m + 2 * (Fintype.card G.Dart) := by
    simp [hSg, ClarFries.Skeleton.sigIn, ofFun]; rfl
  have hSgl : Sg.length = 4 + 4 * Sg.getD 2 0 + 2 * Sg.getD 3 0 := by
    rw [hSgL, hSg2, hSg3]
  have hSgz : ∀ i, 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 ≤ i → i < Sg.length → Sg.getD i 0 = 0 := by
    intro i h1 h2
    rw [hSg2, hSg3] at h1; rw [hSgL] at h2
    rw [hSg]; unfold ClarFries.Skeleton.sigIn; rw [getD_ofFun (by omega)]
    unfold ClarFries.Skeleton.sigW
    split_ifs <;> first | omega | rfl
  have hAl : A.length = Sg.getD 3 0 := by rw [hSg3]; simp [hA]
  -- the defects
  have hDNmem : ∀ x, x ∈ DN ↔ ∃ D, ∃ hD : D ∈ X.defects, (eF (X.defectFace hD) : ℕ) = x := by
    intro x
    simp only [hDN, Spec.Skeleton.defNums, Finset.mem_sort, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
  have hDNl : DN.length ≤ X.defects.card := by
    rw [hDN, Spec.Skeleton.defNums, Finset.length_sort]
    exact (Finset.card_image_le).trans (by rw [Finset.card_attach])
  let Dsel : ℕ → Finset G.Dart := fun j =>
    if h : ∃ D, ∃ hD : D ∈ X.defects, (eF (X.defectFace hD) : ℕ) = DN.getD j 0 then h.choose
    else ∅
  have hDsel : ∀ j < DN.length, ∃ hD : Dsel j ∈ X.defects,
      (eF (X.defectFace hD) : ℕ) = DN.getD j 0 := by
    intro j hj
    have hex : ∃ D, ∃ hD : D ∈ X.defects, (eF (X.defectFace hD) : ℕ) = DN.getD j 0 :=
      (hDNmem _).1 (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    have e : Dsel j = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
    rw [e]; exact hex.choose_spec
  have hDall : ∀ D ∈ X.defects, ∃ j < DN.length, Dsel j = D := by
    intro D hD
    obtain ⟨j, hj, hjD⟩ := List.mem_iff_getElem.1 ((hDNmem _).2 ⟨D, hD, rfl⟩)
    refine ⟨j, hj, ?_⟩
    obtain ⟨hD', he⟩ := hDsel j hj
    rw [List.getD_eq_getElem _ _ hj, hjD] at he
    exact X.defectFace_inj hD' hD (eF.injective (Fin.ext he))
  -- the bounds of the runs
  have hK' : Single.pfK Sg = m + m + 3 := by simp only [Single.pfK, hSg2]
  have hQ' : Single.pfQ Sg = (m + m + 3) * (m + m + 3) * 16 + 1 := by
    simp only [Single.pfQ, hK']
  have hW' : Single.pfW R0 Sg = Single.pfQ Sg * Single.pfQ Sg + Single.pfQ Sg
      + (Fintype.card V) * (Fintype.card V) + 4 * (Fintype.card X.toLib.toRot.Face) +
      7 * (Fintype.card G.Dart) + 4 * m + 16 := by
    simp only [Single.pfW, hSg0, hR00, hSg3, hSg2]
  have hQ3 : 3 ≤ Single.pfQ Sg := by rw [hQ']; have := Nat.le_mul_self (m + m + 3); omega
  have hrotW : rotW X.toLib.toRot ≤ Single.pfW R0 Sg := by
    rw [hW']; unfold rotW; omega
  have hpipeW : ∀ q ≤ Single.pfQ Sg, X.toLib.pipeW q ≤ Single.pfW R0 Sg := by
    intro q hq
    have := Nat.mul_le_mul hq hq
    rw [hW']; unfold Skeleton.pipeW rotW; omega
  set Td := 11 * (Fintype.card V) ^ 3 + 37 * (Fintype.card V) ^ 2
      + 12 * (Fintype.card V) * Nat.log 2 (Single.pfQ Sg) + 62 * (Fintype.card V) + 17 with hTd
  have hdet : ∀ q ≤ Single.pfQ Sg, ∀ c : ℕ → ℕ,
      NestedDissection.DetMod.detCost (X.toLib.sigIn eF eD eV q o c) + 1 ≤ Td := by
    intro q hq c
    have h1 := PfaffianRun.detCost_le _ (Skeleton.dim_sigIn (X := X.toLib) (eF := eF) (eD := eD)
      (eV := eV) (p := q) (a := o) (b := c)) Skeleton.prm_sigIn
    have h2 := Nat.mul_le_mul_left (12 * (Fintype.card V)) (Nat.log_mono_right hq (b := 2))
    omega
  have hset : ∀ (C : List ℕ) (c : ℕ → ℕ) (q : ℕ), (∀ t < (Fintype.card G.Dart), C.getD t 0 = c t) →
      Single.setSg Sg A C q = X.toLib.sigIn eF eD eV q o c := by
    intro C c q hC
    refine (Skeleton.setSg_sigIn (X := X.toLib) (eF := eF) (eD := eD) (eV := eV) A C q).trans ?_
    exact PfaffianRun.sigIn_congr X eF eD eV q (fun t ht => PfaffianRun.getD_map_range _ ht) hC
  -- the values
  let BV : ℕ → ℕ := fun q => if q.Prime then 1 else 0
  have hBV : ∀ q, 0 < BV q ↔ q.Prime := fun q => by by_cases h : q.Prime <;> simp [BV, h]
  let V1 : ℕ → ℕ := fun q => ((kmatK (oDec X.toLib eF eD o) [] 1).det : ZMod q).val
  let V2 : ℕ → ℕ → ℕ := fun q j =>
    ((kmatK (oDec X.toLib eF eD o) (P (Dsel j)) (-1)).det : ZMod q).val
  let Ray : ℕ → ℕ → List ℕ := fun q j =>
    (List.range (Fintype.card G.Dart)).map (cnt X.toLib eF eD (-1) (P (Dsel j)))
  have rI : ∀ q < Single.pfQ Sg, RunsWithin pip ⟨[q], fun _ => 0⟩ (Single.pfW R0 Sg)
      (8 * Nat.sqrt (Single.pfQ Sg) + 16) [BV q] := by
    intro q hq
    have h3 := Nat.mul_le_mul_right (Single.pfQ Sg) hQ3
    rw [hpiE]
    refine RunsWithin.mono (Primality.isPrime_runsWithin q (W := Single.pfW R0 Sg)
      (by rw [hW']; omega)) le_rfl ?_
    have := Nat.sqrt_le_sqrt hq.le
    omega
  have hprime : ∀ q < Single.pfQ Sg, 0 < BV q →
      (∃ s1 b1, RunsWithin psg ⟨Single.setSg Sg A [] q, fun _ => 0⟩ (Single.pfW R0 Sg)
          (28 * m + 18) s1 ∧
        RunsWithin pb ⟨s1, fun _ => 0⟩ (Single.pfW R0 Sg) (9 * ((Fintype.card V) * (Fintype.card V))
            + 22 * m + 21) b1 ∧
        RunsWithin pdm ⟨b1, fun _ => 0⟩ (Single.pfW R0 Sg) Td [V1 q]) ∧
      ∀ j < DN.length, (Ray q j).length = Sg.getD 3 0 ∧
        RunsWithin pr ⟨R0 ++ [DN.getD j 0], fun _ => 0⟩ (Single.pfW R0 Sg)
          (26 * (Fintype.card X.toLib.toRot.Face) + 37 * (Fintype.card G.Dart) + 34) (Ray q j) ∧
        ∃ s b, RunsWithin psg ⟨Single.setSg Sg A (Ray q j) q, fun _ => 0⟩ (Single.pfW R0 Sg)
            (28 * m + 18) s ∧
          RunsWithin pb ⟨s,
              fun _ => 0⟩ (Single.pfW R0 Sg) (9 * ((Fintype.card V) * (Fintype.card V)) + 22 * m
              + 21) b ∧
          RunsWithin pdm ⟨b, fun _ => 0⟩ (Single.pfW R0 Sg) Td [V2 q j] := by
    intro q hq hb
    have hp := (hBV q).1 hb
    refine ⟨?_, fun j hj => ?_⟩
    · obtain ⟨r1, r2, r3⟩ := hZ q hp
      rw [hset [] (fun _ => 0) q (fun t _ => by simp)]
      exact ⟨_, _, RunsWithin.mono r1 (hpipeW q hq.le) le_rfl,
        RunsWithin.mono r2 (hpipeW q hq.le) le_rfl,
        RunsWithin.mono r3 (hpipeW q hq.le) (hdet q hq.le _)⟩
    · obtain ⟨hD, hnum⟩ := hDsel j hj
      refine ⟨by rw [hSg3]; simp [Ray], ?_, ?_⟩
      · rw [← hnum, hR0L]
        exact RunsWithin.mono (hR (Dsel j) hD).2 hrotW le_rfl
      · obtain ⟨r1, r2, r3⟩ := hS q hp (Dsel j) hD (-1) (Or.inr rfl)
        rw [hset (Ray q j) (cnt X.toLib eF eD (-1) (P (Dsel j))) q
          (fun t ht => PfaffianRun.getD_map_range _ ht)]
        exact ⟨_, _, RunsWithin.mono r1 (hpipeW q hq.le) le_rfl,
          RunsWithin.mono r2 (hpipeW q hq.le) le_rfl,
          RunsWithin.mono r3 (hpipeW q hq.le) (hdet q hq.le _)⟩
  have hcount : ∀ k, Nat.count (fun x => 0 < BV x) k = Nat.count Nat.Prime k := fun k => by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact congrArg Finset.card (Finset.filter_congr fun x _ => hBV x)
  have hKc : Single.pfK Sg ≤ Nat.count (fun x => 0 < BV x) (Single.pfQ Sg) := by
    rw [hcount, hK', hQ']; exact le_count_prime (m + m + 3)
  have ro : RunsWithin po ⟨R0, fun _ => 0⟩ (Single.pfW R0 Sg)
      (36 * (Fintype.card X.toLib.toRot.Face) + 39 * (Fintype.card G.Dart) + 27) A := by
    rw [hR0L]; exact RunsWithin.mono hO hrotW le_rfl
  have hdc : X.defects.card ≤ 3 * (Fintype.card V) := by
    have h1 := Finset.card_le_card X.defects_subset
    have h2 := Finset.card_erase_le (s := Spec.faces X.rot) (a := X.outer)
    have h3 : (Spec.faces X.rot).card ≤ Fintype.card G.Dart := by
      unfold Spec.faces; exact Finset.card_image_le.trans (by rw [Finset.card_univ])
    omega
  have hd3 : DN.length ≤ 3 * (Fintype.card V) := hDNl.trans hdc
  have hr0 : R0.length = 4 + (Fintype.card X.toLib.toRot.Face) + 3 * (Fintype.card G.Dart) := by
    rw [hR0l, hR00, hR01]
  have hL1 : 1 ≤ L := by omega
  have hinW : ∀ i, (Spec.inp (X.pfIn eF eD eV)).data.getD i 0 ≤
      10 ^ 11 * L * ((Fintype.card V) + 1) ^ 7 := by
    have hent := PfArith.entry hL1 hF3 hS3 hmS
    have hR0w : ∀ i, R0.getD i 0 ≤ rotW X.toLib.toRot := fun i => by
      rw [hR0L]
      exact (Orient.oEnc_rotEnc (M := X.toLib.toRot) (eF := eF) (eD := eD)
        X.toLib.twoConnected.2.1 X.toLib.outerFace).word_le i
    have hDNw : ∀ i, DN.getD i 0 ≤ (Fintype.card X.toLib.toRot.Face) := fun i => by
      rcases Nat.lt_or_ge i DN.length with h | h
      · rw [List.getD_eq_getElem _ _ h]
        obtain ⟨D, hD, he⟩ := (hDNmem _).1 (List.getElem_mem h)
        rw [← he]; exact (eF (X.defectFace hD)).2.le
      · rw [List.getD_eq_default _ _ h]; exact Nat.zero_le _
    have hSgw : ∀ i, Sg.getD i 0 ≤ X.toLib.pipeW 2 := fun i =>
      Skeleton.getD_sigIn_zero_le X.toLib eF eD eV i
    have hpW2 : X.toLib.pipeW 2 ≤ 4 * (Fintype.card X.toLib.toRot.Face) +
        5 * (Fintype.card G.Dart) + 8 + (Fintype.card V) * (Fintype.card V) + 4 * m +
        2 * (Fintype.card G.Dart) + 3 * (Fintype.card V) + 16 := by
      unfold Skeleton.pipeW rotW; omega
    have hrW : rotW X.toLib.toRot = 4 * (Fintype.card X.toLib.toRot.Face) +
        5 * (Fintype.card G.Dart) + 8 := rfl
    refine PfArith.getD_append_le (PfArith.getD_append_le (PfArith.getD_append_le
      (fun i => (hR0w i).trans (by omega)) (fun i => ?_)) (fun i => (hDNw i).trans (by omega)))
      (fun i => (hSgw i).trans (by omega))
    rcases i with _ | i
    · simp only [List.getD_cons_zero]; exact hd3.trans (by omega)
    · simp
  have hbQ := PfArith.bigQ (L := L) hL1 hS3 hmS hQ'
  obtain ⟨e', k, ex, hk, qs, hqs, hcnt, hout⟩ := Single.onePf_exec
    (P := Spec.inp (X.pfIn eF eD eV)) (W' := 10 ^ 11 * L * ((Fintype.card V) + 1) ^ 7)
    hpo hpr hps hpb hpd hpI (R0 := R0) (DN := DN) (Sg := Sg) (A := A) (BV := BV) (V1 := V1)
    (V2 := V2) (Ray := Ray) rfl hR0l hSgl hSgz ro hAl rI hprime hKc hinW
    (PfArith.bigP hL hr0 hSgL hSg3 hd3 hF3 hS3 hmS hQ' hW' rfl)
    (PfArith.bigL hL hr0 hSgL hSg3 hd3 hF3 hS3 hmS hQ' hW' rfl rfl rfl rfl hTd) hbQ.1 hbQ.2
  have hrun := runsWithin_of_exec_output ex hout
  -- the answer
  have hcnt' : Nat.count Nat.Prime qs = 2 * G.edgeFinset.card + 3 := by
    rw [← hcount, hcnt, hK', hmE]; ring
  have hnth := prime_lt_iff_nth hcnt'
  have hdec := X.toLib.pf_single_decision hK P hP
  have hkey : ((∃ M : G.Subgraph, M.IsPerfectMatching) ∧ X.Unenclosed) ↔
      ((∃ q < qs, 0 < BV q ∧ 0 < V1 q) ∧
        ∀ q < qs, 0 < BV q → ∀ j < DN.length, V1 q = V2 q j) := by
    refine hdec.trans (and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
    · rintro ⟨i, hi, hv⟩
      obtain ⟨hq, hp⟩ := (hnth _).2 ⟨i, by omega, rfl⟩
      exact ⟨_, hq, (hBV _).2 hp, Nat.pos_of_ne_zero hv⟩
    · rintro ⟨q, hq, hb, hv⟩
      obtain ⟨i, hi, rfl⟩ := (hnth q).1 ⟨hq, (hBV q).1 hb⟩
      exact ⟨i, by omega, Nat.pos_iff_ne_zero.1 hv⟩
    · intro hall q hq hb j hj
      obtain ⟨i, hi, rfl⟩ := (hnth q).1 ⟨hq, (hBV q).1 hb⟩
      obtain ⟨hD, -⟩ := hDsel j hj
      exact hall i (by omega) (Dsel j) hD
    · intro hall i hi D hD
      obtain ⟨hq, hp⟩ := (hnth _).2 ⟨i, by omega, rfl⟩
      obtain ⟨j, hj, rfl⟩ := hDall D hD
      exact hall _ hq ((hBV _).2 hp) j hj
  rw [show ([if (∃ M : G.Subgraph, M.IsPerfectMatching) ∧ X.Unenclosed then 1 else 0] :
      List ℕ) = [if (∃ q < qs, 0 < BV q ∧ 0 < V1 q) ∧
        ∀ q < qs, 0 < BV q → ∀ j < DN.length, V1 q = V2 q j then 1 else 0] from
    by rw [if_congr hkey rfl rfl]]
  refine RunsWithin.mono hrun le_rfl ?_
  exact PfArith.time (by omega) hr0 hSgL hSg3 hDNl hF3 hS3 hmS hQ' hK' hW' rfl rfl rfl rfl rfl
    hTd hk

end main

end ClarFries
