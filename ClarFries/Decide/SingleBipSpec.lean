module

public import ClarFries.Decide.Bipartite
public import ClarFries.Decide.SingleBip

/-!
# The bipartite decision as one program, for skeletons

`Skeleton.fixH_dwHead`: the list that the single program of `ClarFries/Decide/SingleBip.lean`
writes from the code of the faces with zero weights, the atoms of the slots and the code of the
graph with a colouring `col` is the code of the faces with the colour bits of `col` (plus `neg`),
the input of the glue program. With it, `Single.oneBip_exec` and the facts of
`bipartite_decision` give one word program deciding, on the encoded skeleton, whether a Kekulé
structure exists and no conjugated circuit encloses a defect (`bipartite_single`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Code WordRAM WordRAM.Machine Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

variable (X : Skeleton G)

theorem getD_code_eq_cw {D : Type*} [Fintype D] [DecidableEq D] (blk : D → Finset D)
    (nxt : D → D) (fv : Finset D → ℕ) (wv : D → ℕ) (i : ℕ) :
    (code blk nxt fv wv).getD i 0 =
      if i < 3 + 2 * (blocks blk).card + 2 * Fintype.card D then cw blk nxt fv wv i else 0 :=
  word_code i

/-- **The list written by the single program is the input of the glue program.** -/
theorem fixH_dwHead (col : V → ZMod 2) (neg : ℕ) :
    Single.fixH (X.dwHead (fun _ => 0) 0)
      (List.ofFn (n := 2 * Fintype.card G.Dart) fun j => X.atW j) (gcode G col) neg =
      X.dwHead col neg := by
  have hm := hmem_face X
  have hb := hblk_face X
  have hgm : ∀ x : G.Dart, x ∈ gblk x := gblk_mem
  have hgb : ∀ x y : G.Dart, y ∈ gblk x → gblk y = gblk x := fun _ _ h => gblk_eq h
  set B := (blocks (faceOf X.rot)).card with hB
  set D := Fintype.card G.Dart with hD
  have hH0 : (X.dwHead (fun _ => 0) 0).getD 0 0 = B := nv_code
  apply List.ext_getElem
  · rw [Single.length_fixH, length_dwHead, length_dwHead]
  intro i h1 h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
  rw [Single.length_fixH] at h1
  have hiL : i < 3 + 2 * B + 2 * D := by rw [length_dwHead] at h1; exact h1
  rw [Single.getD_fixH h1, hH0]
  split_ifs with hw
  · obtain ⟨hge, hev⟩ := hw
    obtain ⟨j, rfl⟩ : ∃ j, i = 4 + 2 * B + 2 * j := ⟨(i - (4 + 2 * B)) / 2, by omega⟩
    have hj : j < D := by omega
    obtain ⟨x, hx⟩ := bslot_surj hm hb hj
    have hA : (List.ofFn (n := 2 * D) fun j => X.atW j).getD (4 + 2 * B + 2 * j - (4 + 2 * B)) 0 =
        anum G x.fst := by
      rw [show 4 + 2 * B + 2 * j - (4 + 2 * B) = 2 * j by omega]
      change word _ _ = _
      rw [word_ofFn, ite_pos' (by omega)]
      unfold atW
      have hex : ∃ y : G.Dart, bslot (faceOf X.rot) y = 2 * j / 2 := ⟨x, by rw [hx]; omega⟩
      simp only [hex, ↓reduceDIte]
      rw [ite_pos' (by omega)]
      rw [bslot_inj hm hb (hex.choose_spec.trans (by rw [hx]; omega))]
    have hG : (gcode G col).getD (2 + anum G x.fst) 0 = if col x.fst = 0 then 3 else 4 := by
      change flag (gcode G col) (anum G x.fst) = _
      rw [anum_fst, flag_code (bnum_lt (mem_blocks _)), bat_bnum (mem_blocks _), gFlag_gblk]
    have hW : (X.dwHead col neg).getD (4 + 2 * B + 2 * j) 0 = (gbit col x + neg) % 2 := by
      have := wt_code hm hb (nxt := fun x : G.Dart => x.symm) (fv := rFlag X.outer X.defects)
        (wv := fun x => (gbit col x + neg) % 2) x
      unfold wt at this
      rw [nv_code, hx] at this
      exact this
    rw [hA, hG, hW]
    unfold gbit
    split_ifs <;> omega
  · rw [getD_code_eq_cw, getD_code_eq_cw, ite_pos' hiL, ite_pos' hiL]
    unfold cw
    split_ifs <;> first | rfl | omega

end Skeleton

theorem getD_append_le {l l' : List ℕ} {M : ℕ} (h : ∀ i, l.getD i 0 ≤ M)
    (h' : ∀ i, l'.getD i 0 ≤ M) (i : ℕ) : (l ++ l').getD i 0 ≤ M := by
  by_cases hi : i < l.length
  · rw [List.getD_append _ _ _ _ hi]; exact h i
  · rw [List.getD_append_right _ _ _ _ (by omega)]; exact h' _

set_option maxHeartbeats 1000000 in
/-- **The bipartite decision as one program** (`Spec.BipartiteDecision`). -/
theorem bipartite_single : Spec.BipartiteDecision := by
  obtain ⟨pc, ph, pd, ps, ⟨hpc, hph, hpd, hps⟩, hfacts⟩ := bipartite_decision
  set Q := Single.codeEnd pc ph pd ps + Interp.progLit pc + Interp.progLit ph +
    Interp.progLit pd + Interp.progLit ps + 1 with hQ
  refine ⟨Stmt.compile (Single.oneBip pc ph pd ps) 0 ++ [Instr.halt], 1000000 * Q, 2,
    Stmt.isWord_compile_halt (Single.wordOnly_oneBip pc ph pd ps), ?_⟩
  intro V _ _ G _ X hbip
  obtain ⟨col, b, μ, c₀, c₁, a₀, a₁, hcol, rc, rh, hb1, hbiff, rd₀, rd₁, rs₀, rs₁, hflip⟩ :=
    hfacts V G X hbip
  have hdart := X.toLib.exists_dart
  set n := Fintype.card V with hn
  set D := Fintype.card G.Dart with hD
  set B := (blocks (faceOf X.toLib.rot)).card with hB
  have hD3 : D ≤ 3 * n := Skeleton.card_dart_le_three X.toLib
  have hnD : n ≤ D := Fintype.card_le_of_surjective (fun x : G.Dart => x.fst)
    (fun a => (hdart a).imp fun x hx => hx)
  have hBD : B ≤ D := Skeleton.card_blocks_le X.toLib
  have hN : nv (ucode G) ≤ n := by
    have := nv_gcode_le hcol hdart; rw [nv_code] at this ⊢; exact this
  have hNg : nv (gcode G col) = nv (ucode G) := by rw [nv_code, nv_code]
  set U := ucode G with hU
  set H := X.toLib.dwHead (fun _ => 0) 0 with hH
  set A := List.ofFn (n := 2 * D) fun j => X.toLib.atW j with hA
  have hU0 : U.getD 0 0 = nv (ucode G) := rfl
  have hU1 : U.getD 1 0 = D := ns_code
  have hUl : U.length = 3 + 2 * U.getD 0 0 + 2 * U.getD 1 0 := by
    rw [hU0, hU1, nv_code, length_code]
  have hH0 : H.getD 0 0 = B := nv_code
  have hHl : H.length = 3 + 2 * H.getD 0 0 + 2 * U.getD 1 0 := by
    rw [hH0, hU1, length_code]
  have hAl : A.length = 2 * U.getD 1 0 := by rw [hU1]; simp [hA]
  set s := Nat.sqrt n with hs
  have hsn : s ≤ n := Nat.sqrt_le_self n
  set Wc := 20 * U.getD 1 0 + 8 with hWc
  have hWcD : Wc = 20 * D + 8 := by rw [hWc, hU1]
  -- the runs, with the word bound `Wc`
  have rc' := RunsWithin.mono (W' := Wc) rc (by omega) le_rfl
  have rh' := RunsWithin.mono (W' := Wc) rh (by omega) le_rfl
  have hdw : ∀ neg, Single.dwList H A (gcode G col) (b :: μ) neg = X.dwIn col neg (b :: μ) :=
    fun neg => by
      unfold Single.dwList
      rw [Skeleton.fixH_dwHead]; rfl
  have rd₀' := RunsWithin.mono (W' := Wc) rd₀ (by omega) le_rfl
  have rd₁' := RunsWithin.mono (W' := Wc) rd₁ (by omega) le_rfl
  have rs₀' := RunsWithin.mono (W' := Wc) rs₀ (by omega) le_rfl
  have rs₁' := RunsWithin.mono (W' := Wc) rs₁ (by omega) le_rfl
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
  -- the bounds as polynomials
  set M := (n + 1) * (n + 1) with hM
  set S := (n + 1) * (s + 1) with hS
  have hT2 : (640 * n + 100) * (2 * s + 3) ≤ 1920 * S := by
    rw [hS]; nlinarith
  have hSM : S ≤ M := Nat.mul_le_mul_left _ (by omega)
  have hQ1 : 1 ≤ Q := by omega
  have hns : n + 1 ≤ S := Nat.le_mul_of_pos_right _ (by omega)
  have hQa : S ≤ Q * S := Nat.le_mul_of_pos_left _ hQ1
  have hQb : M ≤ Q * M := Nat.le_mul_of_pos_left _ hQ1
  have hQc : Q ≤ Q * S := Nat.le_mul_of_pos_right _ (by positivity)
  have hQd : Q * S ≤ Q * M := Nat.mul_le_mul_left _ hSM
  have hW' : 1000000 * Q * (n + 1) ^ 2 = 1000000 * (Q * M) := by rw [hM]; ring
  have hT' : 1000000 * Q * (n + 1) * (s + 1) = 1000000 * (Q * S) := by rw [hS]; ring
  have hE : (Spec.inp X.bipIn).data = U ++ H ++ A := rfl
  have hN' : nv (ucode G) ≤ n := hN
  obtain ⟨e', k, ex, hk, hout⟩ := Single.oneBip_exec (P := Spec.inp X.bipIn)
    (W' := 1000000 * Q * (n + 1) ^ 2) hpc hph hpd hps (U := U) (H := H) (A := A)
    (Gc := gcode G col) (K := b :: μ) (T1 := 115 * n + 30)
    (T2 := (640 * n + 100) * (2 * s + 3) + 17 * n + 32) (T3 := 105 * n + 34)
    (T4 := 147 * n + 22) hE hUl hHl hAl rc' rh' rd₀' rs₀' rd₁' rs₁'
    (fun j _ => by
      have := hAw (2 * j); rw [hlenG]; omega)
    (by simp)
    (fun i => by
      rw [hE, hW']
      refine getD_append_le (getD_append_le (fun i => ?_) (fun i => ?_)) (fun i => ?_) i
      · have := hUw i; omega
      · have := hHw i; omega
      · have := hAw i; omega)
    (fun i => by have := hGw i; rw [hW']; omega)
    (by
      rw [hU1, hHl, hU1, hH0, hUl, hU0, hU1, hW']
      have hcs : Single.codeEnd pc ph pd ps + Interp.progLit pc + Interp.progLit ph +
          Interp.progLit pd + Interp.progLit ps < Q := by omega
      omega)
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
  rw [hUl, hHl, hU1, hH0, hU0] at hk
  have hcs : Single.codeEnd pc ph pd ps < Q := by omega
  rw [hT']
  omega

end ClarFries
