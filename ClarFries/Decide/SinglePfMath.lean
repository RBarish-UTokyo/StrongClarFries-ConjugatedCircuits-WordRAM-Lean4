module

public import ClarFries.Decide.PfaffianRun
public import ClarFries.Decide.Deterministic

/-!
# Kekulé structures and the determinants modulo the first primes

For a Kasteleyn orientation `o` of a skeleton, `det K(1)` (all weights `1`) is the square of the
number of Kekulé structures (`Skeleton.det_kmatK_one`), at most `4 ^ #E`; so a Kekulé structure
exists exactly when `det K(1)` is nonzero modulo one of the first `2 #E + 3` primes
(`Skeleton.kekule_iff_val`). The weights of `K(1)` do not depend on the crossing list
(`Skeleton.kmatK_one`), and the `z = 1` chain of the parity pipeline runs on the input with zero
counts whether or not there is a defect (`Skeleton.z1_pipeline`).
`Skeleton.pf_single_decision` combines these with `Skeleton.parity_decision`: a Kekulé structure
exists and no conjugated circuit encloses a defect exactly when some of the `z = 1` values are
nonzero and the values for `z = 1` and `z = -1` agree for every defect, over the first `2 #E + 3`
primes.
-/

@[expose] public section

namespace ClarFries

open Finset Equiv Kasteleyn Parity WordRAM WordRAM.Machine WordRAM.Machine.Stmt
open Kasteleyn.Orient (pos rotEnc rotW pos_lt pos_injective)
open NestedDissection.DetMod (dim prm bm sS su sv si sj sa sb ss sgn Simple Listed SEnc SFull)

universe u

variable {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

variable (X : Skeleton G)

theorem kmatK_one (o : G.Dart → Bool) (L L' : List G.Dart) : kmatK o L 1 = kmatK o L' 1 := by
  unfold kmatK; simp only [one_pow]

theorem det_kmatK_one {o : G.Dart → Bool} {f₀ : X.toRot.Face} (ho : X.toRot.IsKasteleyn o f₀)
    (L : List G.Dart) : (kmatK o L 1).det = ((pms G).card : ℤ) ^ 2 := by
  unfold kmatK
  rw [← pf_sq (signedAdj_diag o _) (fun i j => signedAdj_antisymm ho.1 _ i j)]
  obtain ⟨ε, hε, h⟩ :=
    pf_signedAdj_eq (R := ℤ) X.toRot_isPlane ho (fun e => (1 : ℤ) ^ edgeCrossings L e)
  rw [h, mul_pow]
  simp only [prod_edgeCrossings, one_pow, sum_const, nsmul_eq_mul, mul_one]
  rcases hε with rfl | rfl <;> simp [pms, graphPerfectMatchings]

theorem exists_pm_iff : (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ (pms G).Nonempty :=
  ⟨fun ⟨_, hM⟩ => ⟨_, pmPerm_mem hM⟩, fun ⟨_, hμ⟩ => ⟨_, pmOf_isPerfectMatching hμ⟩⟩

/-- **A Kekulé structure exists iff `det K(1)` is nonzero modulo one of the first `2 #E + 3`
primes.** -/
theorem kekule_iff_val {o : G.Dart → Bool} {f₀ : X.toRot.Face} (ho : X.toRot.IsKasteleyn o f₀)
    (L : List G.Dart) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∃ i ≤ 2 * G.edgeFinset.card + 2,
        (((kmatK o L 1).det : ZMod (Nat.nth Nat.Prime i))).val ≠ 0 := by
  classical
  rw [exists_pm_iff]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    have hpos : 0 < (pms G).card := card_pos.2 hne
    have hdet : (kmatK o L 1).det ≠ 0 := by
      rw [X.det_kmatK_one ho]; positivity
    set K := 2 * G.edgeFinset.card + 2 with hK
    set N := 16 * (2 * G.edgeFinset.card + 3) ^ 2
    have hb := X.natAbs_det_K ho L (z := 1) (Or.inl rfl)
    have h4 : (kmatK o L 1).det - 0 = (kmatK o L 1).det := sub_zero _
    have hlt : ((kmatK o L 1).det - 0).natAbs < 2 ^ K := by
      rw [h4]
      have e : (2 : ℕ) ^ K = 4 * 4 ^ G.edgeFinset.card := by
        rw [hK, pow_add, pow_mul]; norm_num; ring
      rw [e]
      have : 0 < 4 ^ G.edgeFinset.card := by positivity
      omega
    have herr := NestedDissection.RandomPrime.error_le hdet hlt N
    have hsub : (Finset.range (K + 1)).image (Nat.nth Nat.Prime) ⊆
        (Nat.primesLE N).filter fun p => ((kmatK o L 1).det : ZMod p) = ((0 : ℤ) : ZMod p) := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      have hiK : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hle : Nat.nth Nat.Prime i ≤ N := by
        have hmono : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime K :=
          Nat.nth_monotone Nat.infinite_setOfPred_prime hiK
        have := nth_prime_le K
        rw [show K + 1 = 2 * G.edgeFinset.card + 3 by omega] at this
        omega
      refine Finset.mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hle, Nat.prime_nth_prime i⟩, ?_⟩
      have := hall i hiK
      rw [ZMod.val_eq_zero] at this
      rw [this]; simp
    have hcard : ((Finset.range (K + 1)).image (Nat.nth Nat.Prime)).card = K + 1 := by
      rw [Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),
        Finset.card_range]
    have := Finset.card_le_card hsub
    omega
  · rintro ⟨i, -, hi⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [X.det_kmatK_one ho, hne] at hi
    simp at hi

/-- **The decision.** -/
theorem pf_single_decision {o : G.Dart → Bool} {f₀ : X.toRot.Face}
    (ho : X.toRot.IsKasteleyn o f₀) (P : Finset G.Dart → List G.Dart)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) :
    ((∃ M : G.Subgraph, M.IsPerfectMatching) ∧ X.Unenclosed) ↔
      (∃ i ≤ 2 * G.edgeFinset.card + 2,
        (((kmatK o [] 1).det : ZMod (Nat.nth Nat.Prime i))).val ≠ 0) ∧
      ∀ i ≤ 2 * G.edgeFinset.card + 2, ∀ D ∈ X.defects,
        (((kmatK o [] 1).det : ZMod (Nat.nth Nat.Prime i))).val =
          (((kmatK o (P D) (-1)).det : ZMod (Nat.nth Nat.Prime i))).val := by
  classical
  have hiff := X.unenclosed_iff_det_K P hP ho
  have hmc := X.parity_test_mod_K P hP ho (16 * (2 * G.edgeFinset.card + 3) ^ 2)
  rw [X.kekule_iff_val ho []]
  refine and_congr Iff.rfl ⟨fun hU i _ D hD => ?_, fun hall => ?_⟩
  · rw [kmatK_one o [] (P D), hmc.1 hU _ D hD]
  · by_contra hnc
    set K := 2 * G.edgeFinset.card + 2 with hK
    set N := 16 * (2 * G.edgeFinset.card + 3) ^ 2
    have hbound := hmc.2 hnc
    have hsub : (Finset.range (K + 1)).image (Nat.nth Nat.Prime) ⊆
        (Nat.primesLE N).filter fun p => ∀ D ∈ X.defects,
          ((kmatK o (P D) 1).det : ZMod p) = (kmatK o (P D) (-1)).det := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      have hiK : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hle : Nat.nth Nat.Prime i ≤ N := by
        have hmono : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime K :=
          Nat.nth_monotone Nat.infinite_setOfPred_prime hiK
        have := nth_prime_le K
        rw [show K + 1 = 2 * G.edgeFinset.card + 3 by omega] at this
        omega
      refine Finset.mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hle, Nat.prime_nth_prime i⟩,
        fun D hD => ?_⟩
      have hNZ : NeZero (Nat.nth Nat.Prime i) := ⟨(Nat.prime_nth_prime i).ne_zero⟩
      have := hall i hiK D hD
      rw [kmatK_one o [] (P D)] at this
      exact ZMod.val_injective _ this
    have hcard : ((Finset.range (K + 1)).image (Nat.nth Nat.Prime)).card = K + 1 := by
      rw [Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),
        Finset.card_range]
    have := Finset.card_le_card hsub
    omega

/-- **The `z = 1` chain, without a defect.** For the bits `o` printed by `orient` (a Kasteleyn
orientation), `signs`, `build` and `detMod` on the input with zero counts print
`det K(1) mod p`. -/
theorem z1_pipeline (eF : X.toRot.Face ≃ Fin (Fintype.card X.toRot.Face))
    (eD : G.Dart ≃ Fin (Fintype.card G.Dart)) (eV : V ≃ Fin (Fintype.card V)) {o : ℕ → ℕ}
    (hbit : ∀ t < Fintype.card G.Dart, o t ≤ 1)
    (hK : X.toRot.IsKasteleyn (oDec X eF eD o) X.outerFace) {p : ℕ} (hp : p.Prime) :
    RunsWithin (compile NestedDissection.DetMod.signs 0 ++ [Instr.halt])
        (NestedDissection.DetMod.inp (X.sigIn eF eD eV p o (fun _ => 0)))
        (X.pipeW p) (28 * (edList G).length + 18)
        (NestedDissection.DetMod.sout (X.sigIn eF eD eV p o (fun _ => 0))) ∧
      RunsWithin (compile NestedDissection.DetMod.build 0 ++ [Instr.halt])
        (NestedDissection.DetMod.inp
          (NestedDissection.DetMod.sout (X.sigIn eF eD eV p o (fun _ => 0))))
        (X.pipeW p) (9 * (Fintype.card V * Fintype.card V) + 22 * (edList G).length + 21)
        (NestedDissection.DetMod.bout
          (NestedDissection.DetMod.sout (X.sigIn eF eD eV p o (fun _ => 0)))) ∧
      RunsWithin (compile NestedDissection.DetMod.detMod 0 ++ [Instr.halt])
        (NestedDissection.DetMod.inp (NestedDissection.DetMod.bout
          (NestedDissection.DetMod.sout (X.sigIn eF eD eV p o (fun _ => 0)))))
        (X.pipeW p)
        (NestedDissection.DetMod.detCost (X.sigIn eF eD eV p o (fun _ => 0)) + 1)
        [((kmatK (oDec X eF eD o) [] 1).det : ZMod p).val] := by
  have hf := sFull_sigIn (X := X) (eF := eF) (eD := eD) (eV := eV) hp hbit
    (b := fun _ => 0) (fun _ _ => Nat.zero_le _)
  have hdim := dim_sigIn (X := X) (eF := eF) (eD := eD) (eV := eV) (p := p) (a := o)
    (b := fun _ => 0)
  have hM := listed_kmatK (X := X) (eF := eF) (eD := eD) (eV := eV) (p := p) (a := o)
    (b := fun _ => 0) (oDec X eF eD o) hK.1 [] (z := 1) (Or.inl rfl)
    (fun x => ⟨hbit _ (pos_lt x), rfl⟩) (fun x => by simp) hdim
  obtain ⟨h1, h2, h3⟩ := NestedDissection.DetMod.signs_build_detMod hf simple_sigIn hM
  rw [bm_sigIn] at h1 h2
  rw [dim_sigIn] at h2
  rw [det_modMat, val_cast_congr prm_sigIn] at h3
  exact ⟨h1, h2, h3⟩

end Skeleton

end ClarFries
