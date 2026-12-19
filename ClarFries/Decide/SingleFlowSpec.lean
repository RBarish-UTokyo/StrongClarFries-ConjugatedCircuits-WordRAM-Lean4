module

public import ClarFries.Decide.BipartiteFlow
public import ClarFries.Decide.SingleBipSpec
public import ClarFries.Decide.SingleFlowMain

/-!
# The bipartite decision by maximum flow as one program, for skeletons

`Skeleton.fixBk_bkIn`: the drawing that the single program of
`ClarFries/Decide/SingleFlowMain.lean` writes from the drawing with zero colour bits and the code
of the graph with a colouring `col` is the drawing with the colour bits of `col`. With it,
`Single.oneFlow_exec` and the facts of `bipartite_flow_decision` give one word program deciding, on
the encoded skeleton, whether a Kekulé structure exists and no conjugated circuit encloses a defect,
in `O(n log³ n)` steps (`bipartite_flow_single`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Code WordRAM WordRAM.Machine Finset

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (X : Skeleton G)

theorem length_bkIn' (col : V → ZMod 2) :
    (X.bkIn col).length = 3 + 5 * Fintype.card G.Dart + 2 * nB G := by
  simp [bkIn]

theorem getD_bkIn (col : V → ZMod 2) (j : ℕ) :
    (X.bkIn col).getD j 0 = if j < 3 + 5 * Fintype.card G.Dart + 2 * nB G then X.bkW col j
      else 0 := word_bkIn j

/-- **The drawing written by the single program is the drawing with the colour bits.** -/
theorem fixBk_bkIn (col : V → ZMod 2) (hdart : ∀ a : V, ∃ x : G.Dart, x.fst = a) :
    Single.fixBk (X.bkIn (fun _ => 0)) (gcode G col) = X.bkIn col := by
  set D := Fintype.card G.Dart with hD
  have h2 : (X.bkIn (fun _ => 0)).getD 2 0 = D := nd_bkIn
  have hflag : ∀ a : V, (gcode G col).getD (2 + anum G a) 0 = if col a = 0 then 3 else 4 := by
    intro a
    obtain ⟨x, rfl⟩ := hdart a
    change flag (gcode G col) (anum G x.fst) = _
    rw [anum_fst, flag_code (bnum_lt (mem_blocks _)), bat_bnum (mem_blocks _), gFlag_gblk]
  apply List.ext_getElem
  · rw [Single.length_fixBk, length_bkIn', length_bkIn']
  intro j h1 h2'
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2']
  rw [Single.length_fixBk] at h1
  have hjL : j < 3 + 5 * D + 2 * nB G := by rw [length_bkIn'] at h1; exact h1
  rw [Single.getD_fixBk h1, h2]
  split_ifs with q1 q2 q3
  · -- the colour bit of a dart
    obtain ⟨i, rfl⟩ : ∃ i, j = i * 5 + 3 + 4 := ⟨(j - 3) / 5, by omega⟩
    have hi : i < D := by omega
    set x := (dNum (G := G)).symm ⟨i, hi⟩ with hx
    have hxi : (dNum x : ℕ) = i := by rw [hx, Equiv.apply_symm_apply]
    have hw0 := dart_bkIn (X := X) (col := fun _ => 0) x (r := 0) (by omega)
    have hw4 := dart_bkIn (X := X) (col := col) x (r := 4) (by omega)
    rw [hxi] at hw0 hw4
    change PlanarFlow.Feas.word _ _ = _ at hw0
    rw [show i * 5 + 3 + 4 - 4 = i * 5 + 3 + 0 by omega]
    change ((gcode G col).getD (2 + PlanarFlow.Feas.word (X.bkIn fun _ => 0) (i * 5 + 3 + 0)) 0 +
      1) % 2 =
      PlanarFlow.Feas.word (X.bkIn col) (i * 5 + 3 + 4)
    rw [hw0, hw4]
    simp only [bkDW, if_pos, ite_true, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
      show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ite_false]
    rw [hflag, bitc]
    split_ifs <;> rfl
  · -- the colour bit of a vertex
    obtain ⟨v, rfl⟩ : ∃ v, j = 3 + 5 * D + 2 * v := ⟨(j - (3 + 5 * D)) / 2, by omega⟩
    have hv : v < nB G := by omega
    set a := (X.vNum col).symm ⟨v, hv⟩ with ha
    have hav : anum G a = v := by rw [← X.vNum_val col a, ha, Equiv.apply_symm_apply]
    have hw := vert_bkIn (X := X) (col := col) a (r := 0) (by omega)
    rw [nd_bkIn, hav] at hw
    rw [show 3 + 5 * D + 2 * v - (3 + 5 * D) = 2 * v by omega,
      Nat.mul_div_cancel_left _ (by omega), ← hav, hflag]
    change _ = PlanarFlow.Feas.word (X.bkIn col) _
    rw [show 3 + 5 * D + 2 * anum G a = v * 2 + (Fintype.card G.Dart * 5 + 3) + 0 by
      rw [hav]; omega, hw]
    simp only [bkVW, ite_true, bitc]
    split_ifs <;> rfl
  · -- its complement
    obtain ⟨v, rfl⟩ : ∃ v, j = 3 + 5 * D + 2 * v + 1 := ⟨(j - (3 + 5 * D)) / 2, by omega⟩
    have hv : v < nB G := by omega
    set a := (X.vNum col).symm ⟨v, hv⟩ with ha
    have hav : anum G a = v := by rw [← X.vNum_val col a, ha, Equiv.apply_symm_apply]
    have hw := vert_bkIn (X := X) (col := col) a (r := 1) (by omega)
    rw [nd_bkIn, hav] at hw
    rw [show (3 + 5 * D + 2 * v + 1 - (3 + 5 * D)) / 2 = v by omega, ← hav, hflag]
    change _ = PlanarFlow.Feas.word (X.bkIn col) _
    rw [show 3 + 5 * D + 2 * anum G a + 1 = v * 2 + (Fintype.card G.Dart * 5 + 3) + 1 by
      rw [hav]; omega, hw]
    simp only [bkVW, show (1 : ℕ) ≠ 0 by omega, ite_false, bitc]
    split_ifs <;> rfl
  · -- the other words do not depend on the colouring
    change PlanarFlow.Feas.word _ _ = PlanarFlow.Feas.word _ _
    rw [word_bkIn, word_bkIn, if_pos (by omega), if_pos (by omega)]
    by_cases q4 : 3 ≤ j ∧ j < 3 + 5 * D
    · obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 4 ∧ j = i * 5 + 3 + r :=
        ⟨(j - 3) / 5, (j - 3) % 5, by omega, by omega⟩
      have hi : i < D := by omega
      set x := (dNum (G := G)).symm ⟨i, hi⟩ with hx
      have hxi : (dNum x : ℕ) = i := by rw [hx, Equiv.apply_symm_apply]
      have hw0 := dart_bkIn (X := X) (col := fun _ => 0) x (r := r) (by omega)
      have hw1 := dart_bkIn (X := X) (col := col) x (r := r) (by omega)
      rw [hxi] at hw0 hw1
      rw [word_bkIn, if_pos (by omega)] at hw0 hw1
      rw [hw0, hw1]
      unfold bkDW
      split_ifs <;> first | rfl | omega
    · unfold bkW
      split_ifs <;> first | rfl | omega

end Skeleton

namespace FlowArith

/-- The word bound. -/
theorem bigZ {lsum p1 p2 p3 p4 p5 p6 L Ul Hl Bl D n c k Wa T1 T3 T4 T5 T6 T7 : ℕ}
    (hL : lsum + p1 + p2 + p3 + p4 + 2 * p5 + 2 * p6 + 1 ≤ L) (hUl : Ul ≤ 3 + 2 * n + 2 * D)
    (hHl : Hl ≤ 3 + 4 * D)
    (hBl : Bl ≤ 3 + 5 * D + 2 * n) (hD : D ≤ 3 * n)
    (hWa : Wa = c * (84 * D + 14) ^ k + 50 * D + 14) (hT1 : T1 = 115 * n + 30)
    (hT3 : T3 = 105 * n + 34) (hT4 : T4 = 147 * n + 22) (hT5 : T5 = 162 * n + 30)
    (hT6 : T6 = c * (n + 1) * (Nat.log 2 n + 1) ^ 3) (hT7 : T7 = 104 * n + 29) :
    lsum + Ul + 2 * Hl + 2 * Bl + 4 * D + p1 + p2 + p3 + p4 + 2 * p5 + 2 * p6 + 16 * Wa + T1 +
      T5 + 3 * T6 + 3 * T7 + 4 * T3 + 2 * T4 + 200 ≤
      10 ^ 6 * L * (c * 266 ^ k + k + 1) * (n + 1) ^ (k + 4) := by
  set N := n + 1 with hN
  have hpow : (84 * D + 14) ^ k ≤ 266 ^ k * N ^ k := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) k
  have hA1 : c * (84 * D + 14) ^ k ≤ c * 266 ^ k * N ^ k := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left c hpow
  have hlog : (Nat.log 2 n + 1) ^ 3 ≤ N ^ 3 :=
    Nat.pow_le_pow_left (by have := Nat.log_le_self 2 n; omega) 3
  have hT6' : T6 ≤ c * N ^ 4 := by
    rw [hT6, mul_assoc, show N ^ 4 = N * N ^ 3 by ring]
    exact Nat.mul_le_mul_left c (Nat.mul_le_mul_left N hlog)
  set A := c * 266 ^ k with hA
  set M := N ^ (k + 4) with hM
  have hcA : c ≤ A := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hkM : N ^ k ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
  have h4M : N ^ 4 ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
  have h1M : N ≤ M := by
    have := Nat.pow_le_pow_right (show 0 < N by omega) (show 1 ≤ k + 4 by omega)
    simpa using this
  set Z := (A + k + 1) * M with hZ
  have hz1 : A * N ^ k ≤ Z := Nat.mul_le_mul (by omega) hkM
  have hz2 : c * N ^ 4 ≤ Z := Nat.mul_le_mul (by omega) h4M
  have hz3 : M ≤ Z := Nat.le_mul_of_pos_left _ (by omega)
  have hL1 : 1 ≤ L := by omega
  have hl1 : Z ≤ L * Z := Nat.le_mul_of_pos_left _ hL1
  have hl2 : L ≤ L * Z := Nat.le_mul_of_pos_right _ (by omega)
  have e : 10 ^ 6 * L * (A + k + 1) * N ^ (k + 4) = 1000000 * (L * Z) := by
    rw [hZ, hM]; ring
  rw [e]
  omega

/-- The time bound. -/
theorem time {lsum L Ul Hl Bl D n nb c k kk T1 T3 T4 T5 T6 T7 st : ℕ}
    (hL : lsum + 1 ≤ L) (hUl : Ul ≤ 3 + 2 * n + 2 * D) (hHl : Hl ≤ 3 + 4 * D)
    (hBl : Bl ≤ 3 + 5 * D + 2 * n) (hD : D ≤ 3 * n) (hnb : nb ≤ n) (hkk : kk = k)
    (hT1 : T1 = 115 * n + 30) (hT3 : T3 = 105 * n + 34) (hT4 : T4 = 147 * n + 22)
    (hT5 : T5 = 162 * n + 30) (hT6 : T6 = c * (n + 1) * (Nat.log 2 n + 1) ^ 3)
    (hT7 : T7 = 104 * n + 29)
    (hst : st ≤ 12 * lsum + 4 * kk + 7 * Ul + 14 * Hl + 14 * Bl + 64 * D + 13 * nb +
      60 * (T1 + T5 + 2 * T6 + 2 * T7 + 2 * T3 + 2 * T4) + 1000) :
    st + 1 ≤ 10 ^ 6 * L * (c * 266 ^ k + k + 1) * (n + 1) * (Nat.log 2 n + 1) ^ 3 := by
  set N := n + 1 with hN
  set Lg := (Nat.log 2 n + 1) ^ 3 with hLg
  have hLg1 : 1 ≤ Lg := Nat.one_le_pow _ _ (by omega)
  set Y := N * Lg with hY
  have hNY : N ≤ Y := Nat.le_mul_of_pos_right _ (by omega)
  set A := c * 266 ^ k with hA
  have hcA : c ≤ A := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  set Z := (A + k + 1) * Y with hZ
  have hT6' : T6 ≤ Z := by
    rw [hT6, mul_assoc]; exact Nat.mul_le_mul (by omega) le_rfl
  have hYZ : Y ≤ Z := Nat.le_mul_of_pos_left _ (by omega)
  have hkZ : k ≤ Z := (show k ≤ A + k + 1 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hL1 : 1 ≤ L := by omega
  have hl1 : Z ≤ L * Z := Nat.le_mul_of_pos_left _ hL1
  have hl2 : L ≤ L * Z := Nat.le_mul_of_pos_right _ (by omega)
  have e : 10 ^ 6 * L * (A + k + 1) * N * Lg = 1000000 * (L * Z) := by
    rw [hZ, hY]; ring
  rw [e]
  omega

/-- Small words. -/
theorem small {L n c k x : ℕ} (hL : 1 ≤ L) (hx : x ≤ 30 * (n + 1)) :
    x ≤ 10 ^ 6 * L * (c * 266 ^ k + k + 1) * (n + 1) ^ (k + 4) := by
  have h1 : n + 1 ≤ (n + 1) ^ (k + 4) := by
    have := Nat.pow_le_pow_right (show 0 < n + 1 by omega) (show 1 ≤ k + 4 by omega)
    simpa using this
  have h2 : (n + 1) ^ (k + 4) ≤ L * (c * 266 ^ k + k + 1) * (n + 1) ^ (k + 4) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have e : 10 ^ 6 * L * (c * 266 ^ k + k + 1) * (n + 1) ^ (k + 4) =
      1000000 * (L * (c * 266 ^ k + k + 1) * (n + 1) ^ (k + 4)) := by ring
  rw [e]; omega

theorem small_k {L n c k : ℕ} (hL : 1 ≤ L) :
    k ≤ 10 ^ 6 * L * (c * 266 ^ k + k + 1) * (n + 1) ^ (k + 4) := by
  have h1 : 1 ≤ (n + 1) ^ (k + 4) := Nat.one_le_pow _ _ (by omega)
  have h2 : k ≤ L * (c * 266 ^ k + k + 1) := (show k ≤ c * 266 ^ k + k + 1 by omega).trans
    (Nat.le_mul_of_pos_left _ hL)
  have h3 : L * (c * 266 ^ k + k + 1) ≤ L * (c * 266 ^ k + k + 1) * (n + 1) ^ (k + 4) :=
    Nat.le_mul_of_pos_right _ h1
  have e : 10 ^ 6 * L * (c * 266 ^ k + k + 1) * (n + 1) ^ (k + 4) =
      1000000 * (L * (c * 266 ^ k + k + 1) * (n + 1) ^ (k + 4)) := by ring
  rw [e]; omega

end FlowArith

set_option maxHeartbeats 2000000 in
/-- **The bipartite decision by maximum flow as one program** (`Spec.BipartiteFlowDecision`). -/
theorem bipartite_flow_single : Spec.BipartiteFlowDecision := by
  obtain ⟨pc, pe, pf, pq, pd, ps, c, k, ⟨hpc, hpe, hpf, hpq, hpd, hps⟩, hfacts⟩ :=
    bipartite_flow_decision
  obtain ⟨L, hL⟩ : ∃ L, L = 4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length +
      4 * pd.length + 4 * ps.length + Interp.progLit pc + Interp.progLit pe +
      Interp.progLit pf + Interp.progLit pq + 2 * Interp.progLit pd + 2 * Interp.progLit ps + 1 :=
    ⟨_, rfl⟩
  refine ⟨Stmt.compile (Single.oneFlow pc pe pf pq pd ps c k) 0 ++ [Instr.halt],
    10 ^ 6 * L * (c * 266 ^ k + k + 1), k + 4,
    Stmt.isWord_compile_halt (Single.wordOnly_oneFlow pc pe pf pq pd ps c k), ?_⟩
  intro V _ _ G _ X hbip
  have hdart := X.toLib.exists_dart
  set n := Fintype.card V with hn
  set D := Fintype.card G.Dart with hD
  set B := (blocks (faceOf X.toLib.rot)).card with hB
  have hD3 : D ≤ 3 * n := Skeleton.card_dart_le_three X.toLib
  have hBD : B ≤ D := Skeleton.card_blocks_le X.toLib
  have hnB : Skeleton.nB G = n := X.toLib.nB_eq
  have hnv : nv (ucode G) = n := by rw [nv_code]; exact hnB
  -- the facts, for the word bound `W`
  set W := c * (84 * D + 14) ^ k + 28 * D + 8 with hW
  have hWn : c * (84 * n + 14) ^ k ≤ W := by
    have : (84 * n + 14) ^ k ≤ (84 * D + 14) ^ k := by
      have hnD : n ≤ D := Fintype.card_le_of_surjective (fun x : G.Dart => x.fst)
        (fun a => (hdart a).imp fun x hx => hx)
      exact Nat.pow_le_pow_left (by omega) k
    have := Nat.mul_le_mul_left c this
    omega
  have hnD : n ≤ D := Fintype.card_le_of_surjective (fun x : G.Dart => x.fst)
    (fun a => (hdart a).imp fun x hx => hx)
  obtain ⟨col, ee, out, b, μ, c₀, c₁, a₀, a₁, hcol, rc, re, rf, rq, hb1, hbiff, rd₀, rd₁, rs₀,
    rs₁, hflip⟩ := hfacts V G X hbip W (by omega) hWn
  set U := ucode G with hU
  set H := X.toLib.dwHead (fun _ => 0) 0 with hH
  set A := List.ofFn (n := 2 * D) fun j => X.toLib.atW j with hA
  set Bk := X.bkIn (fun _ => 0) with hBk
  have hU0 : U.getD 0 0 = nv (ucode G) := rfl
  have hU1 : U.getD 1 0 = D := ns_code
  have hUl : U.length = 3 + 2 * U.getD 0 0 + 2 * U.getD 1 0 := by
    rw [hU0, hU1, nv_code, length_code]
  have hH0 : H.getD 0 0 = B := nv_code
  have hHl : H.length = 3 + 2 * H.getD 0 0 + 2 * U.getD 1 0 := by
    rw [hH0, hU1, length_code]
  have hAl : A.length = 2 * U.getD 1 0 := by rw [hU1]; simp [hA]
  have hnvU : nv (ucode G) = n := hnv
  have hBkE : X.toLib.bkIn (fun _ => 0) = Bk := Spec.Skeleton.bkIn_eq X _
  have hBk0 : Bk.getD 0 0 = n := by
    rw [← hBkE]; exact (X.toLib.nv_bkIn (col := fun _ => 0)).trans hnB
  have hBk2 : Bk.getD 2 0 = U.getD 1 0 := by
    rw [hU1, ← hBkE]; exact X.toLib.nd_bkIn (col := fun _ => 0)
  have hBkl : Bk.length = 3 + 5 * U.getD 1 0 + 2 * Bk.getD 0 0 := by
    rw [hU1, hBk0, ← hBkE, Skeleton.length_bkIn, Skeleton.nd_bkIn, Skeleton.nv_bkIn, hnB]; ring
  have hBkw : ∀ i, Bk.getD i 0 ≤ D + n := fun i => by
    rw [← hBkE]; exact X.toLib.bkIn_word_le _ i
  have hfix : Single.fixBk Bk (gcode G col) = X.bkIn col := by
    rw [← hBkE, ← Spec.Skeleton.bkIn_eq X col]; exact X.toLib.fixBk_bkIn col hdart
  set Wa := c * (84 * U.getD 1 0 + 14) ^ k + 50 * U.getD 1 0 + 14 with hWa
  have hWaD : Wa = c * (84 * D + 14) ^ k + 50 * D + 14 := by rw [hWa, hU1]
  -- the runs, with the word bound `Wa`
  have rc' := RunsWithin.mono (W' := Wa) rc (by omega) le_rfl
  rw [← hfix] at re rq
  have re' := RunsWithin.mono (W' := Wa) re (by omega) le_rfl
  have rf' := RunsWithin.mono (W' := Wa) rf (by omega) le_rfl
  have rq' := RunsWithin.mono (W' := Wa) rq (by omega) le_rfl
  have hdw : ∀ neg, Single.dwList H A (gcode G col) (b :: μ) neg = X.dwIn col neg (b :: μ) :=
    fun neg => by
      unfold Single.dwList
      rw [Skeleton.fixH_dwHead]; rfl
  have rd₀' := RunsWithin.mono (W' := Wa) rd₀ (by omega) le_rfl
  have rd₁' := RunsWithin.mono (W' := Wa) rd₁ (by omega) le_rfl
  have rs₀' := RunsWithin.mono (W' := Wa) rs₀ (by omega) le_rfl
  have rs₁' := RunsWithin.mono (W' := Wa) rs₁ (by omega) le_rfl
  rw [← hdw 0] at rd₀'
  rw [← hdw 1] at rd₁'
  -- word bounds
  have hatW : ∀ j, X.toLib.atW j ≤ nv (ucode G) := by
    intro j; unfold Skeleton.atW
    split_ifs
    · exact (anum_lt_ucode hdart _).le
    · exact (anum_lt_ucode hdart _).le
    · omega
  have hAw : ∀ i, A.getD i 0 ≤ nv (ucode G) := by
    intro i; change word _ _ ≤ _; rw [word_ofFn]; split_ifs
    · exact hatW i
    · omega
  have hUw : ∀ i, U.getD i 0 ≤ 4 + 2 * nv (ucode G) + 2 * D := by
    intro i; change word _ _ ≤ _
    have := word_code_le (blk := gblk (G := G)) (nxt := fun x : G.Dart => x.symm)
      gblk_mem (fun _ _ h => gblk_eq h) (fv := fun _ => 0) (wv := fun _ => 0)
      (fun _ => by omega) (fun _ => by omega) i
    rw [← nv_code (blk := gblk (G := G)) (nxt := fun x : G.Dart => x.symm) (fv := fun _ => 0)
      (wv := fun _ => 0)] at this
    exact this
  have hHw : ∀ i, H.getD i 0 ≤ 4 + 2 * B + 2 * D := by
    intro i; change word _ _ ≤ _
    exact word_code_le (Skeleton.hmem_face X.toLib) (Skeleton.hblk_face X.toLib)
      (fun f => by unfold rFlag; split_ifs <;> omega) (fun x => by omega) i
  have hGw : ∀ i, (gcode G col).getD i 0 ≤ 4 + 2 * nv (ucode G) + 2 * D := by
    intro i; change word _ _ ≤ _
    have := word_code_le (blk := gblk (G := G)) (nxt := fun x : G.Dart => x.symm)
      gblk_mem (fun _ _ h => gblk_eq h) (fv := gFlag col) (wv := fun _ => 0)
      (fun f => by unfold gFlag; split_ifs <;> omega) (fun _ => by omega) i
    rw [← nv_code (blk := gblk (G := G)) (nxt := fun x : G.Dart => x.symm) (fv := fun _ => 0)
      (wv := fun _ => 0)] at this
    exact this
  have hlenG : (gcode G col).length = 3 + 2 * nv (ucode G) + 2 * D := by
    rw [length_code, ← nv_code (blk := gblk (G := G)) (nxt := fun x : G.Dart => x.symm)
      (fv := fun _ => 0) (wv := fun _ => 0)]
  have hE : (Spec.inp X.flowIn).data = U ++ H ++ A ++ Bk := rfl
  have hL1 : 1 ≤ L := by omega
  obtain ⟨e', st, ex, hst, hout⟩ := Single.oneFlow_exec (P := Spec.inp X.flowIn)
    (W' := 10 ^ 6 * L * (c * 266 ^ k + k + 1) * (n + 1) ^ (k + 4)) hpc hpe hpf hpq hpd hps
    (U := U) (H := H) (A := A) (Bk := Bk) (Gc := gcode G col) (K := b :: μ) (cst := c) (kk := k)
    (T1 := 115 * n + 30) (T3 := 105 * n + 34) (T4 := 147 * n + 22) (T5 := 162 * n + 30)
    (T6 := c * (n + 1) * (Nat.log 2 n + 1) ^ 3) (T7 := 104 * n + 29)
    hE hUl hHl hAl hBkl hBk2 rc' re' rf' rq' rd₀' rs₀' rd₁' rs₁'
    (fun j _ => by have := hAw (2 * j); rw [hlenG]; omega)
    (fun i _ => by have := hBkw (3 + 5 * i); rw [hlenG]; omega)
    (by rw [hBk0, hlenG]; omega) (by simp)
    (fun i => by
      rw [hE]
      refine getD_append_le (getD_append_le (getD_append_le (fun i => ?_) (fun i => ?_))
        (fun i => ?_)) (fun i => ?_) i
      · exact FlowArith.small hL1 (by have := hUw i; omega)
      · exact FlowArith.small hL1 (by have := hHw i; omega)
      · exact FlowArith.small hL1 (by have := hAw i; omega)
      · exact FlowArith.small hL1 (by have := hBkw i; omega))
    (fun i => FlowArith.small hL1 (by have := hGw i; omega))
    (FlowArith.small_k hL1)
    (by
      rw [hU1, hHl, hU1, hH0, hUl, hU0, hU1, hBkl, hU1, hBk0]
      exact FlowArith.bigZ (lsum := 4 * pc.length + 4 * pe.length + 4 * pf.length +
        4 * pq.length + 4 * pd.length + 4 * ps.length)
        (by omega) (by omega) (by omega)
        (by omega) hD3 rfl rfl rfl rfl rfl rfl rfl)
  have hrun := runsWithin_of_exec_output ex hout
  classical
  have hans : [if (b :: μ).getD 0 0 = 1 ∧ a₀ = 1 ∧ a₁ = 1 then 1 else 0] =
      [if (∃ M : G.Subgraph, M.IsPerfectMatching) ∧ X.Unenclosed then 1 else 0] := by
    have hfu : X.FlipConnected ↔ X.Unenclosed := X.toLib.flipConnected_iff_unenclosed
    simp only [List.getD_cons_zero]
    congr 1
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨hbiff.1 h1, hfu.1 (hflip.2 (Or.inr ⟨h2, h3⟩))⟩
    · rintro ⟨hm, hu⟩
      have hb := hbiff.2 hm
      rcases hflip.1 (hfu.2 hu) with h | h
      · omega
      · exact ⟨hb, h⟩
  rw [hans] at hrun
  refine RunsWithin.mono hrun le_rfl ?_
  rw [hUl, hHl, hU1, hH0, hU0, hBkl, hU1, hBk0] at hst
  exact FlowArith.time (lsum := pc.length + pe.length + pf.length + pq.length + pd.length +
    ps.length) (by omega) (by omega) (by omega) (by omega) hD3 le_rfl rfl rfl rfl rfl rfl
    rfl rfl hst

end ClarFries
