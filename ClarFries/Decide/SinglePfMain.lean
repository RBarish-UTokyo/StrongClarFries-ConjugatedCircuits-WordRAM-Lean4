module

public import ClarFries.Decide.SinglePfLoops
public import ClarFries.Decide.SingleFlowMain

/-!
# The Pfaffian decision as one program: the whole program on lists

`onePf po pr psg pb pdm pip` reads `R0 ++ [d] ++ DN ++ Sg`, computes the word bound
`pfW R0 Sg` of the interpreted runs, loads the six programs, runs `po` on `R0` (the orientation
`A`), and then runs the loops of `ClarFries.Decide.SinglePf` over the candidates
`q < pfQ Sg` until `pfK Sg = 2 m + 3` of them pass the test `pip`: **`onePf_exec`**.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ClarFries

namespace Single

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs WordRAM.Machine.Copy

/-- The number of primes, `2 m + 3` for `m = Sg[2]`. -/
def pfK (Sg : List ℕ) : ℕ := Sg.getD 2 0 + Sg.getD 2 0 + 3

/-- The bound on the candidates, `16 K² + 1`. -/
def pfQ (Sg : List ℕ) : ℕ := pfK Sg * pfK Sg * 16 + 1

/-- The word bound of the interpreted runs. -/
def pfW (R0 Sg : List ℕ) : ℕ :=
  pfQ Sg * pfQ Sg + pfQ Sg + Sg.getD 0 0 * Sg.getD 0 0 + 4 * R0.getD 0 0 + 7 * Sg.getD 3 0 +
    4 * Sg.getD 2 0 + 16

/-- The registers of `ClarFries.Decide.SinglePf` and the word bound `r9 = pfW R0 Sg`. -/
def setupP : Stmt :=
  block [.constN 0 0, .constN 1 1, .readIn 3 0, .readIn 36 1, .constN 27 4, .addN 5 27 3,
    .addN 5 5 36, .addN 5 5 36, .addN 5 5 36, .readIn 6 5, .addN 7 5 1, .addN 8 7 6,
    .readIn 10 8, .constN 27 2, .addN 27 8 27, .readIn 11 27, .constN 27 3, .addN 27 8 27,
    .readIn 4 27, .constN 27 4, .mulN 34 27 11, .addN 34 34 27, .addN 35 34 4, .addN 12 35 4,
    .addN 13 11 11, .constN 27 3, .addN 13 13 27, .mulN 14 13 13, .constN 27 16,
    .mulN 14 14 27, .addN 14 14 1, .mulN 9 14 14, .addN 9 9 14, .mulN 27 10 10, .addN 9 9 27,
    .constN 27 4, .mulN 36 27 3, .addN 9 9 36, .constN 27 7, .mulN 36 27 4, .addN 9 9 36,
    .constN 27 4, .mulN 36 27 11, .addN 9 9 36, .constN 27 16, .addN 9 9 27]

/-- Print `[1]` iff both flags are set. -/
def decideP : Stmt :=
  .ifLtN 0 19 (.ifLtN 0 29 (block [.outN 1]) (block [.outN 0])) (block [.outN 0])

/-- Everything before the loops: the setup, the six loads, the orientation `A` of `po` on `R0`
(at `r16`), the first free address `r15`, and the counters and flags. -/
def preP (po pr psg pb pdm pip : Program) : Stmt :=
  .seq setupP <|
  .seq (loadAt po 0) <| .seq (loadAt pr (4 * po.length)) <|
  .seq (loadAt psg (4 * po.length + 4 * pr.length)) <|
  .seq (loadAt pb (4 * po.length + 4 * pr.length + 4 * psg.length)) <|
  .seq (loadAt pdm (4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length)) <|
  .seq (loadAt pip (4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length +
    4 * pdm.length)) <|
  .seq (block [.copyN 20 0, .constN 21 (4 * po.length + 4 * pr.length + 4 * psg.length +
    4 * pb.length + 4 * pdm.length + 4 * pip.length), .copyN 22 5]) <|
  .seq copyIn <|
  .seq (block [.constN 103 (4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length +
    4 * pdm.length + 4 * pip.length), .copyN 104 5]) <|
  .seq (callAt 0 (Interp.progLit po)) <|
  block [.copyN 16 28, .copyN 15 105, .constN 17 0, .constN 18 0, .constN 19 0, .constN 29 1]

/-- **The Pfaffian decision as one program.** -/
def onePf (po pr psg pb pdm pip : Program) : Stmt :=
  .seq (preP po pr psg pb pdm pip) <|
  .seq (.whileLtN 18 13 (outerBody (4 * po.length) (Interp.progLit pr)
    (4 * po.length + 4 * pr.length) (Interp.progLit psg)
    (4 * po.length + 4 * pr.length + 4 * psg.length) (Interp.progLit pb)
    (4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length) (Interp.progLit pdm)
    (4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length + 4 * pdm.length)
    (Interp.progLit pip))) decideP

theorem wordOnly_onePf (po pr psg pb pdm pip : Program) :
    (onePf po pr psg pb pdm pip).wordOnly = true := by
  simp [onePf, preP, setupP, decideP, Stmt.wordOnly, block, Instr.isReal, wordOnly_loadAt,
    wordOnly_callAt, wordOnly_outerBody, wordOnly_copyIn, copyIn]

theorem pfK_le_pfQ (Sg : List ℕ) : pfK Sg ≤ pfQ Sg := by
  unfold pfQ
  have := Nat.le_mul_self (pfK Sg)
  omega

section whole
variable {P : Input} {W' : ℕ}

theorem decideP_exec {e : Config} (hw : WordsBounded W' e) (h0 : e.nreg 0 = 0)
    (h1 : e.nreg 1 = 1) :
    ∃ e' k, Exec P W' decideP e e' k ∧ k ≤ 6 ∧
      e'.output = e.output ++ [if 0 < e.nreg 19 ∧ 0 < e.nreg 29 then 1 else 0] := by
  unfold decideP
  by_cases q1 : 0 < e.nreg 19
  · refine spec_ifLtN_true (by rw [h0]; exact q1) ?_
    by_cases q2 : 0 < e.nreg 29
    · refine spec_ifLtN_true (by rw [h0]; exact q2) ?_
      exec_block; refine ⟨by omega, ?_⟩; config_simp; rw [h1, if_pos ⟨q1, q2⟩]
    · refine spec_ifLtN_false (by rw [h0]; exact q2) ?_
      exec_block; refine ⟨by omega, ?_⟩; config_simp; rw [h0, if_neg (fun h => q2 h.2)]
  · refine spec_ifLtN_false (by rw [h0]; exact q1) ?_
    exec_block; refine ⟨by omega, ?_⟩; config_simp; rw [h0, if_neg (fun h => q1 h.1)]

/-- Reading `R0 ++ [x] ++ DN ++ Sg`. -/
theorem getD_pf_R0 {R0 DN Sg : List ℕ} {x i : ℕ} (hi : i < R0.length) :
    (R0 ++ [x] ++ DN ++ Sg).getD i 0 = R0.getD i 0 := by
  rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ hi]

theorem getD_pf_x {R0 DN Sg : List ℕ} {x : ℕ} :
    (R0 ++ [x] ++ DN ++ Sg).getD R0.length 0 = x := by
  rw [List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem getD_pf_DN {R0 DN Sg : List ℕ} {x i : ℕ} (hi : i < DN.length) :
    (R0 ++ [x] ++ DN ++ Sg).getD (R0.length + 1 + i) 0 = DN.getD i 0 := by
  rw [List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
  rw [show R0.length + 1 + i - R0.length = (i + 1) by omega]
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
  exact List.getD_append _ _ _ _ hi

theorem getD_pf_Sg {R0 DN Sg : List ℕ} {x i : ℕ} :
    (R0 ++ [x] ++ DN ++ Sg).getD (R0.length + 1 + DN.length + i) 0 = Sg.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  congr 1; simp; omega

set_option maxHeartbeats 4000000 in
theorem setupP_exec {F SR d nn m S Ws : ℕ} (i0 : P.data.getD 0 0 = F)
    (i1 : P.data.getD 1 0 = SR) (i5 : P.data.getD (4 + F + SR + SR + SR) 0 = d)
    (iN : P.data.getD (4 + F + SR + SR + SR + 1 + d) 0 = nn)
    (iM : P.data.getD (4 + F + SR + SR + SR + 1 + d + 2) 0 = m)
    (iS : P.data.getD (4 + F + SR + SR + SR + 1 + d + 3) 0 = S)
    (hWsE : Ws = ((m + m + 3) * (m + m + 3) * 16 + 1) * ((m + m + 3) * (m + m + 3) * 16 + 1) +
      ((m + m + 3) * (m + m + 3) * 16 + 1) + nn * nn + 4 * F + 7 * S + 4 * m + 16)
    (hWW : 12 * Ws ≤ W') (hnn : nn ≤ W') (hFW : F ≤ W') (hSRW : SR ≤ W')
    (hlen : 4 + F + 3 * SR + 1 + d + 4 + 4 * m + 2 * S ≤ W') (hinW : ∀ i, P.data.getD i 0 ≤ W')
    (k16 : 16 ≤ W') :
    ∃ e1 k1, Exec P W' setupP initConfig e1 k1 ∧ k1 = 46 ∧ e1.nreg 0 = 0 ∧ e1.nreg 1 = 1 ∧
      e1.nreg 4 = S ∧ e1.nreg 5 = 4 + F + 3 * SR ∧ e1.nreg 6 = d ∧
      e1.nreg 7 = 4 + F + 3 * SR + 1 ∧ e1.nreg 8 = 4 + F + 3 * SR + 1 + d ∧ e1.nreg 9 = Ws ∧
      e1.nreg 12 = 4 + 4 * m + 2 * S ∧ e1.nreg 13 = m + m + 3 ∧ e1.nreg 34 = 4 + 4 * m ∧
      e1.nreg 35 = 4 + 4 * m + S ∧ e1.nmem = initConfig.nmem ∧ e1.output = [] := by
  have hz : ∀ r, initConfig.nreg r = 0 := fun _ => rfl
  have hw0 : WordsBounded W' initConfig := wordsBounded_initConfig W'
  unfold setupP
  exec_block
  all_goals first
    | omega
    | (config_simp; (try simp only [hz, i0, i1, i5, iN, iM, iS, upd_apply]); omega)
    | (config_simp; (try simp only [hz, i0, i1, i5, iN, iM, iS, upd_apply]); exact hinW _)
    | skip
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp <;>
    simp only [hz, i0, i1, i5, iN, iM, iS] <;> omega

set_option maxHeartbeats 8000000 in
theorem preP_exec {po pr psg pb pdm pip : Program} (hpo : po.IsWord)
    {R0 DN Sg A : List ℕ} {To : ℕ}
    (hE : P.data = R0 ++ [DN.length] ++ DN ++ Sg)
    (hR0l : R0.length = 4 + R0.getD 0 0 + 3 * R0.getD 1 0)
    (hSgl : Sg.length = 4 + 4 * Sg.getD 2 0 + 2 * Sg.getD 3 0)
    (hSg0 : ∀ i, 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 ≤ i → i < Sg.length → Sg.getD i 0 = 0)
    (ro : RunsWithin po ⟨R0, fun _ => 0⟩ (pfW R0 Sg) To A) (hA : A.length = Sg.getD 3 0)
    (hinW : ∀ i, P.data.getD i 0 ≤ W')
    (hbig : 4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length + 4 * pdm.length +
      4 * pip.length + 4 * R0.length + Sg.length + DN.length + Interp.progLit po +
      Interp.progLit pr + Interp.progLit psg + Interp.progLit pb + Interp.progLit pdm +
      Interp.progLit pip + 12 * pfW R0 Sg + To + Sg.getD 3 0 + 100 ≤ W') (k16 : 16 ≤ W') :
    ∃ e7 k, Exec P W' (preP po pr psg pb pdm pip) initConfig e7 k ∧
      k ≤ 12 * (po.length + pr.length + psg.length + pb.length + pdm.length + pip.length) +
        7 * R0.length + 60 * To + 120 ∧
      PS (W' := W') pr psg pb pdm pip (4 * po.length) (4 * po.length + 4 * pr.length)
        (4 * po.length + 4 * pr.length + 4 * psg.length)
        (4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length)
        (4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length + 4 * pdm.length)
        R0 Sg A DN (pfW R0 Sg)
        (4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length + 4 * pdm.length +
          4 * pip.length + R0.length + Interp.progLit po + 2 * pfW R0 Sg + 3 + A.length)
        (pfK Sg) e7 ∧
      e7.nreg 15 = 4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length +
          4 * pdm.length + 4 * pip.length + R0.length + Interp.progLit po + 2 * pfW R0 Sg + 3 +
          A.length ∧
      e7.nreg 17 = 0 ∧ e7.nreg 18 = 0 ∧ e7.nreg 19 = 0 ∧ e7.nreg 29 = 1 := by
  have hw0 : WordsBounded W' initConfig := wordsBounded_initConfig W'
  set F := R0.getD 0 0 with hF
  set SR := R0.getD 1 0 with hSR
  set d := DN.length with hd
  set nn := Sg.getD 0 0 with hnn
  set m := Sg.getD 2 0 with hm
  set S := Sg.getD 3 0 with hS
  set Ws := pfW R0 Sg with hWs
  set K := pfK Sg with hK'
  set Qb := pfQ Sg with hQb
  set LO := Interp.progLit po with hLO
  set LR := Interp.progLit pr with hLR
  set LS := Interp.progLit psg with hLS
  set LB := Interp.progLit pb with hLB
  set LD := Interp.progLit pdm with hLD
  set LI := Interp.progLit pip with hLI
  set cR := 4 * po.length with hcR
  set cS := 4 * po.length + 4 * pr.length with hcS
  set cB := 4 * po.length + 4 * pr.length + 4 * psg.length with hcB
  set cD := 4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length with hcD
  set cI := 4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length + 4 * pdm.length
    with hcI
  set CS := 4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length + 4 * pdm.length +
    4 * pip.length with hCS
  have hWs' : Qb * Qb + Qb + nn * nn + 4 * F + 7 * S + 4 * m + 16 = Ws := rfl
  have hQb' : K * K * 16 + 1 = Qb := rfl
  have hK2 : m + m + 3 = K := rfl
  -- the input
  have iR0 : ∀ i < R0.length, P.data.getD i 0 = R0.getD i 0 := fun i hi => by
    rw [hE]; exact getD_pf_R0 hi
  have iDN : ∀ i < DN.length, P.data.getD (R0.length + 1 + i) 0 = DN.getD i 0 := fun i hi => by
    rw [hE]; exact getD_pf_DN hi
  have iSg : ∀ i, P.data.getD (R0.length + 1 + DN.length + i) 0 = Sg.getD i 0 := fun i => by
    rw [hE]; exact getD_pf_Sg
  have i0 : P.data.getD 0 0 = F := iR0 0 (by omega)
  have i1 : P.data.getD 1 0 = SR := iR0 1 (by omega)
  have i5 : P.data.getD (4 + F + SR + SR + SR) 0 = d := by
    rw [show 4 + F + SR + SR + SR = R0.length by omega, hE]; exact getD_pf_x
  have iN : P.data.getD (4 + F + SR + SR + SR + 1 + d) 0 = nn := by
    have := iSg 0; rw [show 4 + F + SR + SR + SR + 1 + d = R0.length + 1 + DN.length + 0 by omega]
    exact this
  have iM : P.data.getD (4 + F + SR + SR + SR + 1 + d + 2) 0 = m := by
    have := iSg 2
    rw [show 4 + F + SR + SR + SR + 1 + d + 2 = R0.length + 1 + DN.length + 2 by omega]
    exact this
  have iS : P.data.getD (4 + F + SR + SR + SR + 1 + d + 3) 0 = S := by
    have := iSg 3
    rw [show 4 + F + SR + SR + SR + 1 + d + 3 = R0.length + 1 + DN.length + 3 by omega]
    exact this
  have hWsE : Ws = ((m + m + 3) * (m + m + 3) * 16 + 1) * ((m + m + 3) * (m + m + 3) * 16 + 1) +
      ((m + m + 3) * (m + m + 3) * 16 + 1) + nn * nn + 4 * F + 7 * S + 4 * m + 16 := rfl
  have hWW : 12 * Ws ≤ W' := by omega
  have hnn : nn ≤ W' := by rw [← iN]; exact hinW _
  have hFW : F ≤ W' := by rw [← i0]; exact hinW _
  have hSRW : SR ≤ W' := by rw [← i1]; exact hinW _
  obtain ⟨e1, k1, ex1, hk1, s0, s1, s4, s5, s6, s7, s8, s9, s12, s13, s34, s35, sm, so⟩ :=
    setupP_exec (P := P) (W' := W') i0 i1 i5 iN iM iS hWsE hWW hnn hFW hSRW (by omega) hinW k16
  rw [← hR0l] at s5 s7 s8
  rw [← hSgl] at s12
  have hw1 := ex1.wb_right
  have hm1z : ∀ a, e1.nmem a = 0 := fun a => by rw [sm]; rfl
  -- load the programs
  obtain ⟨g1, l1, z1, hl1, cc1, cf1, cr1, co1⟩ := loadAt_exec (P := P) (W' := W') (p := po)
    (cb := 0) hw1 (by omega) k16 (by omega)
  obtain ⟨g2, l2, z2, hl2, cc2, cf2, cr2, co2⟩ := loadAt_exec (P := P) (W' := W') (p := pr)
    (cb := cR) z1.wb_right (by omega) k16 (by omega)
  obtain ⟨g3, l3, z3, hl3, cc3, cf3, cr3, co3⟩ := loadAt_exec (P := P) (W' := W') (p := psg)
    (cb := cS) z2.wb_right (by omega) k16 (by omega)
  obtain ⟨g4, l4, z4, hl4, cc4, cf4, cr4, co4⟩ := loadAt_exec (P := P) (W' := W') (p := pb)
    (cb := cB) z3.wb_right (by omega) k16 (by omega)
  obtain ⟨g5, l5, z5, hl5, cc5, cf5, cr5, co5⟩ := loadAt_exec (P := P) (W' := W') (p := pdm)
    (cb := cD) z4.wb_right (by omega) k16 (by omega)
  obtain ⟨g6, l6, z6, hl6, cc6, cf6, cr6, co6⟩ := loadAt_exec (P := P) (W' := W') (p := pip)
    (cb := cI) z5.wb_right (by omega) k16 (by omega)
  have hwg6 := z6.wb_right
  have hrg : ∀ r, r < 100 → g6.nreg r = e1.nreg r := fun r h => by
    rw [cr6 r h, cr5 r h, cr4 r h, cr3 r h, cr2 r h, cr1 r h]
  have hzg : ∀ a, CS ≤ a → g6.nmem a = 0 := fun a ha => by
    rw [cf6 a (by omega), cf5 a (by omega), cf4 a (by omega), cf3 a (by omega),
      cf2 a (by omega), cf1 a (by omega), hm1z]
  have ko : ∀ i < 4 * po.length, g6.nmem (0 + i) = (Interp.progWords po).getD i 0 :=
    fun i hi => by
      rw [cf6 _ (by omega), cf5 _ (by omega), cf4 _ (by omega), cf3 _ (by omega),
        cf2 _ (by omega)]; exact cc1 i hi
  have kr : ∀ i < 4 * pr.length, g6.nmem (cR + i) = (Interp.progWords pr).getD i 0 :=
    fun i hi => by
      rw [cf6 _ (by omega), cf5 _ (by omega), cf4 _ (by omega), cf3 _ (by omega)]
      exact cc2 i hi
  have ks : ∀ i < 4 * psg.length, g6.nmem (cS + i) = (Interp.progWords psg).getD i 0 :=
    fun i hi => by rw [cf6 _ (by omega), cf5 _ (by omega), cf4 _ (by omega)]; exact cc3 i hi
  have kb : ∀ i < 4 * pb.length, g6.nmem (cB + i) = (Interp.progWords pb).getD i 0 :=
    fun i hi => by rw [cf6 _ (by omega), cf5 _ (by omega)]; exact cc4 i hi
  have kd : ∀ i < 4 * pdm.length, g6.nmem (cD + i) = (Interp.progWords pdm).getD i 0 :=
    fun i hi => by rw [cf6 _ (by omega)]; exact cc5 i hi
  have ki := cc6
  -- copy `R0`
  obtain ⟨e3, k3, ex3, hk3, t20, t21, t22, tr3, tm3, to3⟩ :
      ∃ e3 k3, Exec P W' (block [.copyN 20 0, .constN 21 CS, .copyN 22 5]) g6 e3 k3 ∧
        k3 = 3 ∧ e3.nreg 20 = 0 ∧ e3.nreg 21 = CS ∧ e3.nreg 22 = R0.length ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → e3.nreg r = g6.nreg r) ∧ e3.nmem = g6.nmem ∧
        e3.output = g6.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · rw [hrg 0 (by omega), s0]
      · rw [hrg 5 (by omega), s5]
      · intro r q1 q2 q3; simp [upd_apply, q1, q2, q3]
  have hw3 := ex3.wb_right
  obtain ⟨e4, k4, ex4, hk4, um4, uf4, ur4, uo4⟩ := copyIn_exec (P := P) (W := W') hw3
    (by rw [tr3 0 (by omega) (by omega) (by omega), hrg 0 (by omega), s0])
    (by rw [tr3 1 (by omega) (by omega) (by omega), hrg 1 (by omega), s1])
    (by rw [t20, t22]; omega) (by rw [t21, t22]; omega) (fun i _ => hinW _)
  simp only [t20, t21, t22, Nat.zero_add] at um4 uf4 hk4
  have hw4 := ex4.wb_right
  have hR4 : ∀ i, e4.nmem (CS + i) = R0.getD i 0 := by
    intro i
    by_cases hi : i < R0.length
    · rw [um4 i hi, iR0 i hi]
    · rw [uf4 _ (by omega), tm3, hzg _ (by omega), List.getD_eq_default _ _ (by omega)]
  have hr4 : ∀ r, r < 100 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      e4.nreg r = e1.nreg r := fun r h q1 q2 q3 q4 q5 q6 q7 => by
    rw [ur4 r q4 q5 q6 q7, tr3 r q1 q2 q3, hrg r h]
  have hcode4 : ∀ a < CS, e4.nmem a = g6.nmem a := fun a ha => by
    rw [uf4 a (by omega), tm3]
  -- the orientation
  obtain ⟨e5, k5, ex5, hk5, v103, v104, vr5, vm5, vo5⟩ :
      ∃ e5 k5, Exec P W' (block [.constN 103 CS, .copyN 104 5]) e4 e5 k5 ∧ k5 = 2 ∧
        e5.nreg 103 = CS ∧ e5.nreg 104 = R0.length ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e5.nreg r = e4.nreg r) ∧ e5.nmem = e4.nmem ∧
        e5.output = e4.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · rw [hr4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), s5]
      · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw5 := ex5.wb_right
  have h5r : ∀ r, r < 100 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      e5.nreg r = e1.nreg r := fun r h q1 q2 q3 q4 q5 q6 q7 => by
    rw [vr5 r (by omega) (by omega), hr4 r h q1 q2 q3 q4 q5 q6 q7]
  have f9 : e5.nreg 9 = Ws := by
    rw [h5r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), s9]
  obtain ⟨e6, k6, ex6, hk6, hlt6, w28, w105, wout, wz, wlow, wr6, wo6⟩ :=
    callAt_exec (P := P) (W' := W') (e := e5) (cb := 0) (L := LO) hpo (by rw [f9]; exact ro)
      le_rfl hw5
      (by rw [h5r 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), s1]) v104
      (fun i hi => by rw [vm5, hcode4 _ (by omega)]; exact ko i hi)
      (fun i => by rw [vm5, v103]; exact hR4 i)
      (fun a ha => by
        rw [vm5, v103] at *
        rw [uf4 a (by omega), tm3, hzg a (by omega)])
      (by rw [v103]; omega) (by rw [v103, f9]; omega) k16
  rw [v103, f9] at w28 wlow
  have hw6 := ex6.wb_right
  have h6r : ∀ r, r < 100 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      r ≠ 27 → r ≠ 28 → e6.nreg r = e1.nreg r := fun r h q1 q2 q3 q4 q5 q6 q7 q8 q9 => by
    rw [wr6 r (Or.inl ⟨h, q8, q9⟩), h5r r h q1 q2 q3 q4 q5 q6 q7]
  have hlow6 : ∀ a < CS, e6.nmem a = g6.nmem a := fun a ha => by
    rw [wlow a (by omega), vm5, hcode4 a ha]
  set OA := CS + R0.length + LO + 2 * Ws + 3 with hOA
  obtain ⟨e7, k7, ex7, hk7, x16, x15, x17, x18, x19, x29, xr7, xm7, xo7⟩ :
      ∃ e7 k7, Exec P W' (block [.copyN 16 28, .copyN 15 105, .constN 17 0, .constN 18 0,
        .constN 19 0, .constN 29 1]) e6 e7 k7 ∧ k7 = 6 ∧ e7.nreg 16 = OA ∧
        e7.nreg 15 = OA + A.length ∧ e7.nreg 17 = 0 ∧ e7.nreg 18 = 0 ∧ e7.nreg 19 = 0 ∧
        e7.nreg 29 = 1 ∧
        (∀ r, r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 19 → r ≠ 29 → e7.nreg r = e6.nreg r) ∧
        e7.nmem = e6.nmem ∧ e7.output = e6.output := by
    exec_block
    all_goals first | omega | skip
    refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩ <;> config_simp
    · exact w28
    · rw [w105, w28]
    · intro r q1 q2 q3 q4 q5 q6; simp [upd_apply, q1, q2, q3, q4, q5, q6]
  have hw7 := ex7.wb_right
  have h7r : ∀ r, r < 100 → ¬ Scratch r → r ≠ 16 → e7.nreg r = e1.nreg r := fun r h hs q => by
    unfold Scratch at hs
    rw [xr7 r (by omega) q (by omega) (by omega) (by omega) (by omega),
      h6r r h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)]
  have hcode7 : ∀ a < CS, e7.nmem a = g6.nmem a := fun a ha => by rw [xm7, hlow6 a ha]
  have hPS : PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws (OA + A.length) K
      e7 := by
    have g := h7r
    refine ⟨hw7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [x15], ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [g 0 (by omega) (by unfold Scratch; omega) (by omega)]; exact s0
    · rw [g 1 (by omega) (by unfold Scratch; omega) (by omega)]; exact s1
    · rw [g 4 (by omega) (by unfold Scratch; omega) (by omega)]; exact s4
    · rw [g 5 (by omega) (by unfold Scratch; omega) (by omega)]; exact s5
    · rw [g 6 (by omega) (by unfold Scratch; omega) (by omega)]; exact s6
    · rw [g 7 (by omega) (by unfold Scratch; omega) (by omega)]; exact s7
    · rw [g 8 (by omega) (by unfold Scratch; omega) (by omega)]; exact s8
    · rw [g 9 (by omega) (by unfold Scratch; omega) (by omega)]; exact s9
    · rw [g 12 (by omega) (by unfold Scratch; omega) (by omega)]; exact s12
    · rw [g 13 (by omega) (by unfold Scratch; omega) (by omega)]; exact s13
    · rw [g 34 (by omega) (by unfold Scratch; omega) (by omega)]; exact s34
    · rw [g 35 (by omega) (by unfold Scratch; omega) (by omega)]; exact s35
    · exact ⟨fun i hi => by rw [hcode7 _ (by omega)]; exact kr i hi, by omega⟩
    · exact ⟨fun i hi => by rw [hcode7 _ (by omega)]; exact ks i hi, by omega⟩
    · exact ⟨fun i hi => by rw [hcode7 _ (by omega)]; exact kb i hi, by omega⟩
    · exact ⟨fun i hi => by rw [hcode7 _ (by omega)]; exact kd i hi, by omega⟩
    · exact ⟨fun i hi => by rw [hcode7 _ (by omega)]; exact ki i hi, by omega⟩
    · refine ⟨fun i hi => ?_, by rw [x16]; omega⟩
      rw [xm7, x16, ← w28, wout]
    · intro x hx; rw [xm7]; rw [x15] at hx; exact wz x (by omega)
    · rw [xo7, wo6, vo5, uo4, to3, co6, co5, co4, co3, co2, co1, so]
  refine ⟨e7, _, .seq ex1 (.seq z1 (.seq z2 (.seq z3 (.seq z4 (.seq z5 (.seq z6 (.seq ex3
    (.seq ex4 (.seq ex5 (.seq ex6 ex7)))))))))), ?_, hPS, by rw [x15], x17, x18, x19, x29⟩
  rw [hl1, hl2, hl3, hl4, hl5, hl6]
  omega

set_option maxHeartbeats 4000000 in
/-- **The Pfaffian decision as one program, on lists.** -/
theorem onePf_exec {po pr psg pb pdm pip : Program} (hpo : po.IsWord) (hpr : pr.IsWord)
    (hps : psg.IsWord) (hpb : pb.IsWord) (hpd : pdm.IsWord) (hpI : pip.IsWord)
    {R0 DN Sg A : List ℕ} {BV V1 : ℕ → ℕ} {V2 : ℕ → ℕ → ℕ} {Ray : ℕ → ℕ → List ℕ}
    {To Tq Tr Ts Tb Td : ℕ}
    (hE : P.data = R0 ++ [DN.length] ++ DN ++ Sg)
    (hR0l : R0.length = 4 + R0.getD 0 0 + 3 * R0.getD 1 0)
    (hSgl : Sg.length = 4 + 4 * Sg.getD 2 0 + 2 * Sg.getD 3 0)
    (hSg0 : ∀ i, 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 ≤ i → i < Sg.length → Sg.getD i 0 = 0)
    (ro : RunsWithin po ⟨R0, fun _ => 0⟩ (pfW R0 Sg) To A) (hA : A.length = Sg.getD 3 0)
    (rI : ∀ q < pfQ Sg, RunsWithin pip ⟨[q], fun _ => 0⟩ (pfW R0 Sg) Tq [BV q])
    (hprime : ∀ q < pfQ Sg, 0 < BV q →
      (∃ s1 b1, RunsWithin psg ⟨setSg Sg A [] q, fun _ => 0⟩ (pfW R0 Sg) Ts s1 ∧
        RunsWithin pb ⟨s1, fun _ => 0⟩ (pfW R0 Sg) Tb b1 ∧
        RunsWithin pdm ⟨b1, fun _ => 0⟩ (pfW R0 Sg) Td [V1 q]) ∧
      ∀ j < DN.length, (Ray q j).length = Sg.getD 3 0 ∧
        RunsWithin pr ⟨R0 ++ [DN.getD j 0], fun _ => 0⟩ (pfW R0 Sg) Tr (Ray q j) ∧
        ∃ s b, RunsWithin psg ⟨setSg Sg A (Ray q j) q, fun _ => 0⟩ (pfW R0 Sg) Ts s ∧
          RunsWithin pb ⟨s, fun _ => 0⟩ (pfW R0 Sg) Tb b ∧
          RunsWithin pdm ⟨b, fun _ => 0⟩ (pfW R0 Sg) Td [V2 q j])
    (hK : pfK Sg ≤ Nat.count (fun x => 0 < BV x) (pfQ Sg))
    (hinW : ∀ i, P.data.getD i 0 ≤ W')
    (hbigP : 4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length + 4 * pdm.length +
      4 * pip.length + 4 * R0.length + Sg.length + DN.length + Interp.progLit po +
      Interp.progLit pr + Interp.progLit psg + Interp.progLit pb + Interp.progLit pdm +
      Interp.progLit pip + 12 * pfW R0 Sg + To + Sg.getD 3 0 + 100 ≤ W')
    (hbigL : (4 * po.length + 4 * pr.length + 4 * psg.length + 4 * pb.length + 4 * pdm.length +
        4 * pip.length + R0.length + Interp.progLit po + 2 * pfW R0 Sg + 3 + Sg.getD 3 0) +
      pfQ Sg * (Interp.progLit pip + 2 * pfW R0 Sg + 10 + (DN.length + 1) *
        (R0.length + Sg.length + Interp.progLit pr + Interp.progLit psg + Interp.progLit pb +
          Interp.progLit pdm + 8 * pfW R0 Sg + Tr + Ts + Tb + 30)) + Interp.progLit pip +
      2 * pfW R0 Sg + Tq + 10 + (DN.length + 1) * (R0.length + Sg.length + Interp.progLit pr +
        Interp.progLit psg + Interp.progLit pb + Interp.progLit pdm + 8 * pfW R0 Sg + Tr + Ts +
        Tb + 30) + 2 * R0.length + Sg.length + Interp.progLit pr + Interp.progLit psg +
      Interp.progLit pb + Interp.progLit pdm + 8 * pfW R0 Sg + Tr + Ts + Tb + Td + DN.length +
      60 ≤ W')
    (hQW : pfQ Sg + 1 ≤ W') (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (onePf po pr psg pb pdm pip) initConfig e' k ∧
      k ≤ 12 * (po.length + pr.length + psg.length + pb.length + pdm.length + pip.length) +
        7 * R0.length + 60 * To + (60 * Tq + 57) * pfQ Sg +
        ((DN.length + 1) * (7 * R0.length + 7 * Sg.length + 14 * Sg.getD 3 0 +
          60 * (Tr + Ts + Tb + Td) + 282) + 20) * pfK Sg + 200 ∧
      ∃ qs, qs ≤ pfQ Sg ∧ Nat.count (fun x => 0 < BV x) qs = pfK Sg ∧
        e'.output = [if (∃ q < qs, 0 < BV q ∧ 0 < V1 q) ∧
          (∀ q < qs, 0 < BV q → ∀ j < DN.length, V1 q = V2 q j) then 1 else 0] := by
  have hKQ : pfK Sg ≤ pfQ Sg := pfK_le_pfQ Sg
  obtain ⟨e7, k7, ex7, hk7, hPS, x15, x17, x18, x19, x29⟩ :=
    preP_exec (P := P) (W' := W') hpo hE hR0l hSgl hSg0 ro hA hinW hbigP k16
  obtain ⟨e8, k8, ex8, hk8, hPS8, y16, yq, ycnt, y19, y29, y15a, y15b⟩ :=
    outerLoop_exec (P := P) (W' := W') (e := e7) (Qb := pfQ Sg) (K := pfK Sg) (Tq := Tq)
      (Tr := Tr) (Ts := Ts) (Tb := Tb) (Td := Td) (BV := BV) (V1 := V1) (V2 := V2) (Ray := Ray)
      (LR := Interp.progLit pr) (LS := Interp.progLit psg) (LB := Interp.progLit pb)
      (LD := Interp.progLit pdm) (LI := Interp.progLit pip)
      hPS hpr hps hpb hpd hpI le_rfl le_rfl le_rfl le_rfl le_rfl
      (fun i hi => by rw [hE]; exact getD_pf_R0 hi) (fun i hi => by rw [hE]; exact getD_pf_DN hi)
      (fun i _ => by rw [hE]; exact getD_pf_Sg) hSgl hSg0 rfl rfl rfl rfl rfl x17 x18 x19 x29 hK
      hKQ hQW rI hprime hinW (by rw [x15, hA]; exact hbigL) k16
  obtain ⟨e9, k9, ex9, hk9, zo⟩ := decideP_exec (P := P) (W' := W') ex8.wb_right hPS8.r0 hPS8.r1
  refine ⟨e9, _, .seq ex7 (.seq ex8 ex9), ?_, e8.nreg 17, yq, ycnt, ?_⟩
  · clear rI hprime
    generalize (60 * Tq + 57) * pfQ Sg = X1 at hk8 ⊢
    generalize ((DN.length + 1) * (7 * R0.length + 7 * Sg.length + 14 * Sg.getD 3 0 +
      60 * (Tr + Ts + Tb + Td) + 282) + 20) * pfK Sg = X2 at hk8 ⊢
    omega
  rw [zo, hPS8.out, y19, y29]
  simp only [List.nil_append]
  congr 1
  by_cases h1 : ∃ q < e8.nreg 17, 0 < BV q ∧ 0 < V1 q
  · by_cases h2 : ∀ q < e8.nreg 17, 0 < BV q → ∀ j < DN.length, V1 q = V2 q j
    · rw [if_pos (show _ ∧ _ from ⟨h1, h2⟩), if_pos h1, if_pos h2]; simp
    · rw [if_neg (show ¬ (_ ∧ _) from fun h => h2 h.2), if_pos h1, if_neg h2]; simp
  · rw [if_neg (show ¬ (_ ∧ _) from fun h => h1 h.1), if_neg h1]; simp

end whole

end Single

end ClarFries
