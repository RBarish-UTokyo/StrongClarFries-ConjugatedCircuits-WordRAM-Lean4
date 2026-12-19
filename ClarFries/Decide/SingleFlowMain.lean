module

public import ClarFries.Decide.SingleFlow

/-!
# The bipartite decision by maximum flow as one program: the whole program

`Single.oneFlow`: the single program of the decision by maximum flow, and its correctness on
lists (`Single.oneFlow_exec`). The word bound of the interpreted runs is computed on the machine
as `cst (84 D + 14)^kk + 50 D + 14` for constants `cst`, `kk` (`setupF`), `D` the number of darts.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ClarFries

namespace Single

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs WordRAM.Machine.Copy

/-- Load a program at `cb`. -/
def loadAt (p : Program) (cb : ℕ) : Stmt := .seq (block [.constN 100 cb]) (Interp.loadCode p)

theorem wordOnly_loadAt (p : Program) (cb : ℕ) : (loadAt p cb).wordOnly = true := by
  simp [loadAt, Stmt.wordOnly, block, Instr.isReal, Interp.wordOnly_loadCode]

/-- The sizes of the drawing (`r30` its input position `|U| + |H| + 2D`, `r31` its number of
vertices, `r32` its length `5 D + 2 r31 + 3`) and the word bound
`r9 = cst (84 D + 14)^kk + 50 D + 14`. -/
def setupF (cst kk : ℕ) : Stmt :=
  .seq (block [.addN 30 8 4, .addN 30 30 4, .readIn 31 30, .constN 27 5, .mulN 32 27 4,
    .addN 32 32 31, .addN 32 32 31, .constN 27 3, .addN 32 32 27, .constN 27 84, .mulN 38 27 4,
    .constN 27 14, .addN 38 38 27, .constN 9 cst, .constN 36 0, .constN 37 kk]) <|
  .seq powLoop (block [.constN 27 50, .mulN 39 27 4, .addN 9 9 39, .constN 27 14, .addN 9 9 27])

/-- **The bipartite decision by maximum flow as one program.** -/
def oneFlow (pc pe pf pq pd ps : Program) (cst kk : ℕ) : Stmt :=
  .seq setupB <| .seq (setupF cst kk) <|
  .seq (loadAt pc 0) <| .seq (loadAt pe (4 * pc.length)) <|
  .seq (loadAt pf (4 * pc.length + 4 * pe.length)) <|
  .seq (loadAt pq (4 * pc.length + 4 * pe.length + 4 * pf.length)) <|
  .seq (loadAt pd (4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length)) <|
  .seq (loadAt ps (4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length +
    4 * pd.length)) <|
  .seq (block [.copyN 20 0, .constN 21 (4 * pc.length + 4 * pe.length + 4 * pf.length +
    4 * pq.length + 4 * pd.length + 4 * ps.length), .copyN 22 5]) <|
  .seq copyIn <|
  .seq (block [.constN 103 (4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length +
    4 * pd.length + 4 * ps.length), .copyN 104 5]) <|
  .seq (callAt 0 (Interp.progLit pc)) <|
  .seq (block [.copyN 10 28, .copyN 13 105]) <|
  .seq (flowPart (4 * pc.length) (Interp.progLit pe) (4 * pc.length + 4 * pe.length)
    (Interp.progLit pf) (4 * pc.length + 4 * pe.length + 4 * pf.length) (Interp.progLit pq)) <|
  tailB (4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length) (Interp.progLit pd)
    (4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length + 4 * pd.length)
    (Interp.progLit ps)

theorem wordOnly_oneFlow (pc pe pf pq pd ps : Program) (cst kk : ℕ) :
    (oneFlow pc pe pf pq pd ps cst kk).wordOnly = true := by
  simp [oneFlow, setupF, setupB, powLoop, Stmt.wordOnly, block, Instr.isReal, wordOnly_loadAt,
    wordOnly_callAt, wordOnly_flowPart, wordOnly_tailB, wordOnly_copyIn, copyIn]

section whole
variable {P : Input} {W' : ℕ}

theorem loadAt_exec {p : Program} {cb : ℕ} {e : Config} (hw : WordsBounded W' e)
    (hl : Interp.progLit p ≤ W') (h16 : 16 ≤ W') (hc : cb + 4 * p.length ≤ W') :
    ∃ e' k, Exec P W' (loadAt p cb) e e' k ∧ k = 12 * p.length + 3 ∧
      (∀ i < 4 * p.length, e'.nmem (cb + i) = (Interp.progWords p).getD i 0) ∧
      (∀ a, (a < cb ∨ cb + 4 * p.length ≤ a) → e'.nmem a = e.nmem a) ∧
      (∀ r, r < 100 → e'.nreg r = e.nreg r) ∧ e'.output = e.output := by
  unfold loadAt
  refine spec_seq ?_
  exec_block
  · omega
  obtain ⟨f1, k1, x1, hk1, m1, fr1, r1, o1⟩ := Interp.loadCode_exec (P := P) (prog := p) _ ‹_›
    hl h16 (by config_simp; omega)
  config_simp at m1; config_simp at fr1
  refine ⟨f1, _, x1, by omega, m1, fr1, fun r hr => ?_, o1⟩
  rw [r1 r (by omega) (by omega) (by omega)]; config_simp
  rw [upd_other _ _ _ (by omega)]

set_option maxHeartbeats 4000000 in
/-- **The bipartite decision by maximum flow as one program, on lists.** -/
theorem oneFlow_exec {pc pe pf pq pd ps : Program} (hpc : pc.IsWord) (hpe : pe.IsWord)
    (hpf : pf.IsWord) (hpq : pq.IsWord) (hpd : pd.IsWord) (hps : ps.IsWord)
    {U H A Bk Gc ee out K c₀ c₁ : List ℕ} {a₀ a₁ cst kk T1 T3 T4 T5 T6 T7 : ℕ}
    (hE : P.data = U ++ H ++ A ++ Bk)
    (hU : U.length = 3 + 2 * U.getD 0 0 + 2 * U.getD 1 0)
    (hH : H.length = 3 + 2 * H.getD 0 0 + 2 * U.getD 1 0) (hA : A.length = 2 * U.getD 1 0)
    (hBl : Bk.length = 3 + 5 * U.getD 1 0 + 2 * Bk.getD 0 0) (hB2 : Bk.getD 2 0 = U.getD 1 0)
    (rc : RunsWithin pc ⟨U, fun _ => 0⟩
      (cst * (84 * U.getD 1 0 + 14) ^ kk + 50 * U.getD 1 0 + 14) T1 Gc)
    (re : RunsWithin pe ⟨fixBk Bk Gc, fun _ => 0⟩
      (cst * (84 * U.getD 1 0 + 14) ^ kk + 50 * U.getD 1 0 + 14) T5 ee)
    (rf : RunsWithin pf ⟨ee, fun _ => 0⟩
      (cst * (84 * U.getD 1 0 + 14) ^ kk + 50 * U.getD 1 0 + 14) T6 out)
    (rq : RunsWithin pq ⟨fixBk Bk Gc ++ out, fun _ => 0⟩
      (cst * (84 * U.getD 1 0 + 14) ^ kk + 50 * U.getD 1 0 + 14) T7 K)
    (rd₀ : RunsWithin pd ⟨dwList H A Gc K 0, fun _ => 0⟩
      (cst * (84 * U.getD 1 0 + 14) ^ kk + 50 * U.getD 1 0 + 14) T3 c₀)
    (rs₀ : RunsWithin ps ⟨c₀, fun _ => 0⟩
      (cst * (84 * U.getD 1 0 + 14) ^ kk + 50 * U.getD 1 0 + 14) T4 [a₀])
    (rd₁ : RunsWithin pd ⟨dwList H A Gc K 1, fun _ => 0⟩
      (cst * (84 * U.getD 1 0 + 14) ^ kk + 50 * U.getD 1 0 + 14) T3 c₁)
    (rs₁ : RunsWithin ps ⟨c₁, fun _ => 0⟩
      (cst * (84 * U.getD 1 0 + 14) ^ kk + 50 * U.getD 1 0 + 14) T4 [a₁])
    (hat : ∀ j < U.getD 1 0, 2 + A.getD (2 * j) 0 < Gc.length)
    (hatB : ∀ i < U.getD 1 0, 2 + Bk.getD (3 + 5 * i) 0 < Gc.length)
    (hvB : 2 + Bk.getD 0 0 ≤ Gc.length) (hKne : 0 < K.length)
    (hinW : ∀ i, P.data.getD i 0 ≤ W') (hGcW : ∀ i, Gc.getD i 0 + 2 ≤ W') (hkk : kk ≤ W')
    (hZ : 4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length + 4 * pd.length +
      4 * ps.length + U.length + 2 * H.length + 2 * Bk.length + 4 * U.getD 1 0 +
      Interp.progLit pc + Interp.progLit pe + Interp.progLit pf + Interp.progLit pq +
      2 * Interp.progLit pd + 2 * Interp.progLit ps +
      16 * (cst * (84 * U.getD 1 0 + 14) ^ kk + 50 * U.getD 1 0 + 14) + T1 + T5 + 3 * T6 +
      3 * T7 + 4 * T3 + 2 * T4 + 200 ≤ W') :
    ∃ e' k, Exec P W' (oneFlow pc pe pf pq pd ps cst kk) initConfig e' k ∧
      k ≤ 12 * (pc.length + pe.length + pf.length + pq.length + pd.length + ps.length) +
        4 * kk + 7 * U.length + 14 * H.length + 14 * Bk.length + 64 * U.getD 1 0 +
        13 * Bk.getD 0 0 + 60 * (T1 + T5 + 2 * T6 + 2 * T7 + 2 * T3 + 2 * T4) + 1000 ∧
      e'.output = [if K.getD 0 0 = 1 ∧ a₀ = 1 ∧ a₁ = 1 then 1 else 0] := by
  have hw0 : WordsBounded W' initConfig := wordsBounded_initConfig W'
  set N := U.getD 0 0 with hN
  set D := U.getD 1 0 with hD
  set F := H.getD 0 0 with hF
  set nB := Bk.getD 0 0 with hnB
  set Wa := cst * (84 * D + 14) ^ kk + 50 * D + 14 with hWa
  set CS := 4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length + 4 * pd.length +
    4 * ps.length with hCS
  have hE3 : P.data = U ++ H ++ (A ++ Bk) := by rw [hE, List.append_assoc]
  have i0 : P.data.getD 0 0 = N := by
    rw [hE, List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  have i1 : P.data.getD 1 0 = D := by
    rw [hE, List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  have hEH : ∀ i < H.length, P.data.getD (U.length + i) 0 = H.getD i 0 := fun i hi => by
    rw [hE3]; exact getD_app_mid hi
  have hEA : ∀ i < A.length, P.data.getD (U.length + H.length + i) 0 = A.getD i 0 :=
    fun i hi => by
      rw [hE3, getD_app_right, List.getD_append _ _ _ _ hi]
  have hEB : ∀ i < Bk.length, P.data.getD (U.length + H.length + 2 * D + i) 0 = Bk.getD i 0 :=
    fun i hi => by
      rw [hE, List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_append]
      congr 1; omega
  have iLu : P.data.getD U.length 0 = F := by
    have := hEH 0 (by omega); simpa only [Nat.add_zero] using this
  have iB : P.data.getD (U.length + H.length + 2 * D) 0 = nB := by
    have := hEB 0 (by omega); simpa only [Nat.add_zero] using this
  have hpow : cst * (84 * D + 14) ^ kk ≤ Wa := by omega
  -- setup
  obtain ⟨e1, k1, ex1, hk1, s0, s1, s2, s4, s5, s6, s7, s8, sm, so⟩ :
      ∃ e1 k1, Exec P W' setupB initConfig e1 k1 ∧ k1 = 20 ∧ e1.nreg 0 = 0 ∧ e1.nreg 1 = 1 ∧
        e1.nreg 2 = 2 ∧ e1.nreg 4 = D ∧ e1.nreg 5 = U.length ∧ e1.nreg 6 = F ∧
        e1.nreg 7 = H.length ∧ e1.nreg 8 = U.length + H.length ∧
        e1.nmem = initConfig.nmem ∧ e1.output = [] := by
    have hz : ∀ r, initConfig.nreg r = 0 := fun _ => rfl
    have iLu' : P.data.getD (N + N + D + D + 1 + 2) 0 = F := by
      rw [show N + N + D + D + 1 + 2 = U.length by omega]; exact iLu
    unfold setupB
    exec_block
    all_goals first
      | omega
      | (config_simp; (try simp only [hz, i0, i1, iLu, iLu', upd_apply]); omega)
      | (config_simp; (try simp only [hz, i0, i1, iLu, iLu', upd_apply]); exact hinW _)
      | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp <;>
      simp only [hz, i0, i1, iLu, iLu'] <;> omega
  have hw1 := ex1.wb_right
  -- the sizes of the drawing and the word bound
  obtain ⟨e2, k2, ex2, hk2, t9, t30, t31, t32, tr2, tm2, to2⟩ :
      ∃ e2 k2, Exec P W' (setupF cst kk) e1 e2 k2 ∧ k2 ≤ 4 * kk + 23 ∧ e2.nreg 9 = Wa ∧
        e2.nreg 30 = U.length + H.length + 2 * D ∧ e2.nreg 31 = nB ∧
        e2.nreg 32 = Bk.length ∧
        (∀ r, r ≠ 9 → r ≠ 27 → r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 36 → r ≠ 37 → r ≠ 38 → r ≠ 39 →
          e2.nreg r = e1.nreg r) ∧ e2.nmem = e1.nmem ∧ e2.output = e1.output := by
    unfold setupF
    obtain ⟨f1, j1, y1, hj1, u9, u30, u31, u32, u36, u37, u38, ur1, um1, uo1⟩ :
        ∃ f1 j1, Exec P W' (block [.addN 30 8 4, .addN 30 30 4, .readIn 31 30, .constN 27 5,
          .mulN 32 27 4, .addN 32 32 31, .addN 32 32 31, .constN 27 3, .addN 32 32 27,
          .constN 27 84, .mulN 38 27 4, .constN 27 14, .addN 38 38 27, .constN 9 cst,
          .constN 36 0, .constN 37 kk]) e1 f1 j1 ∧ j1 = 16 ∧ f1.nreg 9 = cst ∧
          f1.nreg 30 = U.length + H.length + 2 * D ∧ f1.nreg 31 = nB ∧
          f1.nreg 32 = Bk.length ∧ f1.nreg 36 = 0 ∧ f1.nreg 37 = kk ∧
          f1.nreg 38 = 84 * D + 14 ∧
          (∀ r, r ≠ 9 → r ≠ 27 → r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 36 → r ≠ 37 → r ≠ 38 →
            f1.nreg r = e1.nreg r) ∧ f1.nmem = e1.nmem ∧ f1.output = e1.output := by
      have iB' : P.data.getD (U.length + H.length + D + D) 0 = nB := by
        rw [show U.length + H.length + D + D = U.length + H.length + 2 * D by omega]; exact iB
      have hcst : cst ≤ Wa := by
        have : 1 ≤ (84 * D + 14) ^ kk := Nat.one_le_pow _ _ (by omega)
        have := Nat.le_mul_of_pos_right cst this
        omega
      exec_block
      all_goals first
        | omega
        | (config_simp; (try simp only [s4, s8, iB', upd_apply]); omega)
        | (config_simp; (try simp only [s4, s8, iB', upd_apply]); exact hinW _)
        | skip
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp <;>
        (try simp only [s4, s8, iB']) <;> (try omega)
      · intro r q1 q2 q3 q4 q5 q6 q7 q8
        simp [upd_apply, q1, q2, q3, q4, q5, q6, q7, q8]
    have hwf := y1.wb_right
    obtain ⟨f2, j2, y2, hj2, v9, vr2, vm2, vo2⟩ := powLoop_exec (P := P) (W' := W') hwf
      (by rw [ur1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), s1]) u36 (by rw [u38]; omega) (by rw [u9, u37, u38]; omega)
      (by rw [u37]; exact hkk)
    rw [u9, u37, u38] at v9
    rw [u37] at hj2
    have hwf2 := y2.wb_right
    refine spec_seq ⟨f1, _, y1, spec_seq ⟨f2, _, y2, ?_⟩⟩
    exec_block
    all_goals first
      | omega
      | (config_simp; (try simp only [v9, vr2 4 (by omega) (by omega),
          ur1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), s4]); omega)
      | skip
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp
    · rw [v9, vr2 4 (by omega) (by omega),
        ur1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), s4]
    · rw [vr2 30 (by omega) (by omega), u30]
    · rw [vr2 31 (by omega) (by omega), u31]
    · rw [vr2 32 (by omega) (by omega), u32]
    · intro r q1 q2 q3 q4 q5 q6 q7 q8 q9
      simp only [upd_apply, q1, q2, q9, ite_false]
      rw [vr2 r q1 q6, ur1 r q1 q2 q3 q4 q5 q6 q7 q8]
    · rw [vm2, um1]
    · rw [vo2, uo1]
  have hw2 := ex2.wb_right
  have hr2 : ∀ r, r < 9 → e2.nreg r = e1.nreg r := fun r hr => tr2 r (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm2z : ∀ a, e2.nmem a = 0 := fun a => by rw [tm2, sm]; rfl
  -- load the programs
  obtain ⟨g1, l1, z1, hl1, cc1, cf1, cr1, co1⟩ := loadAt_exec (P := P) (W' := W') (p := pc)
    (cb := 0) hw2 (by omega) (by omega) (by omega)
  have hwg1 := z1.wb_right
  obtain ⟨g2, l2, z2, hl2, cc2, cf2, cr2, co2⟩ := loadAt_exec (P := P) (W' := W') (p := pe)
    (cb := 4 * pc.length) hwg1 (by omega) (by omega) (by omega)
  have hwg2 := z2.wb_right
  obtain ⟨g3, l3, z3, hl3, cc3, cf3, cr3, co3⟩ := loadAt_exec (P := P) (W' := W') (p := pf)
    (cb := 4 * pc.length + 4 * pe.length) hwg2 (by omega) (by omega) (by omega)
  have hwg3 := z3.wb_right
  obtain ⟨g4, l4, z4, hl4, cc4, cf4, cr4, co4⟩ := loadAt_exec (P := P) (W' := W') (p := pq)
    (cb := 4 * pc.length + 4 * pe.length + 4 * pf.length) hwg3 (by omega) (by omega) (by omega)
  have hwg4 := z4.wb_right
  obtain ⟨g5, l5, z5, hl5, cc5, cf5, cr5, co5⟩ := loadAt_exec (P := P) (W' := W') (p := pd)
    (cb := 4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length) hwg4 (by omega)
    (by omega) (by omega)
  have hwg5 := z5.wb_right
  obtain ⟨g6, l6, z6, hl6, cc6, cf6, cr6, co6⟩ := loadAt_exec (P := P) (W' := W') (p := ps)
    (cb := 4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length + 4 * pd.length) hwg5
    (by omega) (by omega) (by omega)
  have hwg6 := z6.wb_right
  have hrg : ∀ r, r < 100 → g6.nreg r = e2.nreg r := fun r h => by
    rw [cr6 r h, cr5 r h, cr4 r h, cr3 r h, cr2 r h, cr1 r h]
  have hzg : ∀ a, CS ≤ a → g6.nmem a = 0 := fun a ha => by
    rw [cf6 a (by omega), cf5 a (by omega), cf4 a (by omega), cf3 a (by omega),
      cf2 a (by omega), cf1 a (by omega), hm2z]
  have kc : ∀ i < 4 * pc.length, g6.nmem (0 + i) = (Interp.progWords pc).getD i 0 :=
    fun i hi => by
      rw [cf6 _ (by omega), cf5 _ (by omega), cf4 _ (by omega), cf3 _ (by omega),
        cf2 _ (by omega)]; exact cc1 i hi
  have ke : ∀ i < 4 * pe.length, g6.nmem (4 * pc.length + i) = (Interp.progWords pe).getD i 0 :=
    fun i hi => by
      rw [cf6 _ (by omega), cf5 _ (by omega), cf4 _ (by omega), cf3 _ (by omega)]
      exact cc2 i hi
  have kf : ∀ i < 4 * pf.length, g6.nmem (4 * pc.length + 4 * pe.length + i) =
      (Interp.progWords pf).getD i 0 := fun i hi => by
    rw [cf6 _ (by omega), cf5 _ (by omega), cf4 _ (by omega)]; exact cc3 i hi
  have kq : ∀ i < 4 * pq.length, g6.nmem (4 * pc.length + 4 * pe.length + 4 * pf.length + i) =
      (Interp.progWords pq).getD i 0 := fun i hi => by
    rw [cf6 _ (by omega), cf5 _ (by omega)]; exact cc4 i hi
  have kd : ∀ i < 4 * pd.length, g6.nmem (4 * pc.length + 4 * pe.length + 4 * pf.length +
      4 * pq.length + i) = (Interp.progWords pd).getD i 0 := fun i hi => by
    rw [cf6 _ (by omega)]; exact cc5 i hi
  have ks := cc6
  -- copy `U`
  obtain ⟨e3, k3, ex3, hk3, t20, t21, t22, tr3, tm3, to3⟩ :
      ∃ e3 k3, Exec P W' (block [.copyN 20 0, .constN 21 CS, .copyN 22 5]) g6 e3 k3 ∧
        k3 = 3 ∧ e3.nreg 20 = 0 ∧ e3.nreg 21 = CS ∧ e3.nreg 22 = U.length ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → e3.nreg r = g6.nreg r) ∧ e3.nmem = g6.nmem ∧
        e3.output = g6.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · rw [hrg 0 (by omega), hr2 0 (by omega), s0]
      · rw [hrg 5 (by omega), hr2 5 (by omega), s5]
      · intro r q1 q2 q3; simp [upd_apply, q1, q2, q3]
  have hw3 := ex3.wb_right
  obtain ⟨e4, k4, ex4, hk4, um4, uf4, ur4, uo4⟩ := copyIn_exec (P := P) (W := W') hw3
    (by rw [tr3 0 (by omega) (by omega) (by omega), hrg 0 (by omega), hr2 0 (by omega), s0])
    (by rw [tr3 1 (by omega) (by omega) (by omega), hrg 1 (by omega), hr2 1 (by omega), s1])
    (by rw [t20, t22]; omega) (by rw [t21, t22]; omega) (fun i _ => hinW _)
  simp only [t20, t21, t22, Nat.zero_add] at um4 uf4 hk4
  have hw4 := ex4.wb_right
  have hU4 : ∀ i, e4.nmem (CS + i) = U.getD i 0 := by
    intro i
    by_cases hi : i < U.length
    · rw [um4 i hi, hE, List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ hi]
    · rw [uf4 _ (by omega), tm3, hzg _ (by omega), List.getD_eq_default _ _ (by omega)]
  have hr4 : ∀ r, r < 100 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      e4.nreg r = e2.nreg r := fun r h q1 q2 q3 q4 q5 q6 q7 => by
    rw [ur4 r q4 q5 q6 q7, tr3 r q1 q2 q3, hrg r h]
  have hcode4 : ∀ a < CS, e4.nmem a = g6.nmem a := fun a ha => by
    rw [uf4 a (by omega), tm3]
  -- the colouring program
  obtain ⟨e5, k5, ex5, hk5, v103, v104, vr5, vm5, vo5⟩ :
      ∃ e5 k5, Exec P W' (block [.constN 103 CS, .copyN 104 5]) e4 e5 k5 ∧ k5 = 2 ∧
        e5.nreg 103 = CS ∧ e5.nreg 104 = U.length ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e5.nreg r = e4.nreg r) ∧ e5.nmem = e4.nmem ∧
        e5.output = e4.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · rw [hr4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), hr2 5 (by omega), s5]
      · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw5 := ex5.wb_right
  have h5r : ∀ r, r < 100 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      e5.nreg r = e2.nreg r := fun r h q1 q2 q3 q4 q5 q6 q7 => by
    rw [vr5 r (by omega) (by omega), hr4 r h q1 q2 q3 q4 q5 q6 q7]
  have f9 : e5.nreg 9 = Wa := by
    rw [h5r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), t9]
  obtain ⟨e6, k6, ex6, hk6, hlt6, f28, f105, fout, fz, flow, fr6, fo6⟩ :=
    callAt_exec (P := P) (W' := W') (e := e5) (cb := 0) (L := Interp.progLit pc) hpc
      (by rw [f9]; exact rc) le_rfl hw5
      (by rw [h5r 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega), hr2 1 (by omega), s1]) v104
      (fun i hi => by rw [vm5, hcode4 _ (by omega)]; exact kc i hi)
      (fun i => by rw [vm5, v103]; exact hU4 i)
      (fun x hx => by
        rw [vm5]; rw [v103] at hx
        rw [show x = CS + (x - CS) by omega, hU4, List.getD_eq_default _ _ (by omega)])
      (by rw [v103]; omega)
      (by rw [v103, f9]; omega) (by omega)
  rw [v103, f9] at f28 flow
  have hw6 := ex6.wb_right
  set OB1 := CS + U.length + Interp.progLit pc + 2 * Wa + 3 with hOB1
  -- the matching by maximum flow
  obtain ⟨e7, k7, ex7, hk7, w10, w13, wr7, wm7, wo7⟩ :
      ∃ e7 k7, Exec P W' (block [.copyN 10 28, .copyN 13 105]) e6 e7 k7 ∧ k7 = 2 ∧
        e7.nreg 10 = OB1 ∧ e7.nreg 13 = OB1 + Gc.length ∧
        (∀ r, r ≠ 10 → r ≠ 13 → e7.nreg r = e6.nreg r) ∧ e7.nmem = e6.nmem ∧
        e7.output = e6.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · exact f28
    · rw [f105, f28]
    · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw7 := ex7.wb_right
  have h7r : ∀ r, r < 100 → r ≠ 10 → r ≠ 13 → (r < 20 ∨ 28 < r) → e7.nreg r = e2.nreg r :=
    fun r h q1 q2 q3 => by
      rw [wr7 r q1 q2, fr6 r (by omega), h5r r h (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]
  have hGc7 : ∀ i < Gc.length, e7.nmem (OB1 + i) = Gc.getD i 0 := fun i hi => by
    rw [wm7, ← f28]; exact fout i
  have hcode7 : ∀ a < CS, e7.nmem a = g6.nmem a := fun a ha => by
    rw [wm7, flow a (by omega), vm5, hcode4 a ha]
  have hfl : fixBk Bk Gc = fixBk Bk Gc := rfl
  obtain ⟨e8, k8, ex8, hk8, x11, xlt, x12, x13, x13b, xK, xz, xlow, xr8, xo8⟩ :=
    flowPart_exec (P := P) (W' := W') (e := e7) (Bk := Bk) (Gc := Gc) (ee := ee) (out := out)
      (K := K) (cbE := 4 * pc.length) (LE := Interp.progLit pe)
      (cbF := 4 * pc.length + 4 * pe.length) (LF := Interp.progLit pf)
      (cbQ := 4 * pc.length + 4 * pe.length + 4 * pf.length) (LQ := Interp.progLit pq)
      hpe hpf hpq
      (fun i hi => by
        rw [h7r 30 (by omega) (by omega) (by omega) (by omega), t30]; exact hEB i hi)
      (by rw [h7r 9 (by omega) (by omega) (by omega) (by omega), t9]; exact re)
      (by rw [h7r 9 (by omega) (by omega) (by omega) (by omega), t9]; exact rf)
      (by rw [h7r 9 (by omega) (by omega) (by omega) (by omega), t9]; exact rq)
      le_rfl le_rfl le_rfl hw7
      (by rw [h7r 0 (by omega) (by omega) (by omega) (by omega), hr2 0 (by omega), s0])
      (by rw [h7r 1 (by omega) (by omega) (by omega) (by omega), hr2 1 (by omega), s1])
      (by rw [h7r 2 (by omega) (by omega) (by omega) (by omega), hr2 2 (by omega), s2])
      (by rw [h7r 4 (by omega) (by omega) (by omega) (by omega), hr2 4 (by omega), s4, hB2])
      (by rw [h7r 31 (by omega) (by omega) (by omega) (by omega), t31])
      (by rw [h7r 32 (by omega) (by omega) (by omega) (by omega), t32])
      (by rw [hB2]; exact hBl)
      (fun i hi => by rw [w10]; exact hGc7 i hi) (by rw [w10, w13])
      (fun i hi => by rw [hB2] at hi; exact hatB i hi) hvB
      (fun x hx => by
        rw [wm7]; rw [w13] at hx; exact fz x (by rw [f28]; exact hx))
      (fun i hi => by rw [hcode7 _ (by omega)]; exact ke i hi)
      (fun i hi => by rw [hcode7 _ (by omega)]; exact kf i hi)
      (fun i hi => by rw [hcode7 _ (by omega)]; exact kq i hi)
      (by rw [w13]; omega) (by rw [w13]; omega) (by rw [w13]; omega) hinW
      (by rw [h7r 30 (by omega) (by omega) (by omega) (by omega), t30]; omega)
      hGcW
      (by rw [w13, h7r 9 (by omega) (by omega) (by omega) (by omega), t9]; omega) (by omega)
  rw [w13] at x13b xlow
  rw [h7r 9 (by omega) (by omega) (by omega) (by omega), t9] at x13b
  simp only [hB2] at hk8
  have hw8 := ex8.wb_right
  have h8r : ∀ r, r < 100 → r ≠ 10 → (r < 11 ∨ 13 < r) → (r < 20 ∨ 28 < r) →
      (r < 33 ∨ 35 < r) → (r < 60 ∨ 70 < r) → e8.nreg r = e2.nreg r :=
    fun r h q0 q1 q2 q3 q4 => by
      rw [xr8 r h q1 q2 q3 q4, h7r r h q0 (by omega) q2]
  -- the two halves and the answer
  obtain ⟨e9, k9, ex9, hk9, out9⟩ :=
    tailB_exec (P := P) (W' := W') (e := e8) (U := U) (H := H) (A := A) (Gc := Gc) (K := K)
      (cbD := 4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length)
      (cbS := 4 * pc.length + 4 * pe.length + 4 * pf.length + 4 * pq.length + 4 * pd.length)
      hpd hps hEH hEA rd₀ rs₀ rd₁ rs₁ hw8
      (by rw [h8r 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr2 0 (by omega), s0])
      (by rw [h8r 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr2 1 (by omega), s1])
      (by rw [h8r 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr2 2 (by omega), s2])
      (by rw [h8r 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr2 5 (by omega), s5])
      (by rw [h8r 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr2 6 (by omega), s6])
      (by rw [h8r 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr2 7 (by omega), s7])
      (by rw [h8r 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr2 8 (by omega), s8])
      (by rw [h8r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), t9])
      x12
      (by rw [h8r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr2 4 (by omega), s4]; omega)
      (by rw [h8r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr2 4 (by omega), s4]; omega)
      (fun i hi => by
        rw [xr8 10 (by omega) (by omega) (by omega) (by omega) (by omega), w10,
          xlow _ (by omega)]; exact hGc7 i hi)
      (fun i _ => xK i)
      (by rw [xr8 10 (by omega) (by omega) (by omega) (by omega) (by omega), w10]; omega)
      (by rw [x13]) hKne
      (fun j hj => by
        rw [h8r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hr2 4 (by omega), s4] at hj
        exact hat j hj)
      xz
      (fun i hi => by rw [xlow _ (by omega), hcode7 _ (by omega)]; exact kd i hi)
      (fun i hi => by rw [xlow _ (by omega), hcode7 _ (by omega)]; exact ks i hi)
      (by omega) (by omega) hinW (by omega) hGcW
      (by rw [h8r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr2 4 (by omega), s4]; omega) (by omega)
  rw [h8r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    hr2 4 (by omega), s4] at hk9
  refine ⟨e9, _,
    .seq ex1 (.seq ex2 (.seq z1 (.seq z2 (.seq z3 (.seq z4 (.seq z5 (.seq z6 (.seq ex3
      (.seq ex4 (.seq ex5 (.seq ex6 (.seq ex7 (.seq ex8 ex9))))))))))))), ?_, ?_⟩
  · have := hlt6; omega
  · rw [out9, xo8, wo7, fo6, vo5, uo4, to3, co6, co5, co4, co3, co2, co1, to2, so]; rfl


end whole

end Single

end ClarFries
