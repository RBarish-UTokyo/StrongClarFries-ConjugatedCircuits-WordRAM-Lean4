module

public import ClarFries.Decide.SinglePf
public import Mathlib.Data.Nat.Count

/-!
# The Pfaffian decision as one program: the loops

`Single.innerLoop_exec`: the loop over the defects for one prime; `Single.primeWork_exec`: the work
for one prime; `Single.outerLoop_exec`: the loop over the candidates.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ClarFries

namespace Single

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs WordRAM.Machine.Copy

section loops
variable {P : Input} {W' : ℕ}
variable {pr psg pb pdm pip : Program} {cR cS cB cD cI LR LS LB LD LI : ℕ}
  {R0 Sg A DN : List ℕ} {Ws B0 Kc Tq Tr Ts Tb Td : ℕ}

set_option maxHeartbeats 4000000 in
theorem innerBody_exec {e : Config} {j p v1 v2 : ℕ} {Rj s b : List ℕ}
    (hPS : PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e)
    (hpr : pr.IsWord) (hps : psg.IsWord) (hpb : pb.IsWord) (hpd : pdm.IsWord)
    (hLR : Interp.progLit pr ≤ LR) (hLS : Interp.progLit psg ≤ LS) (hLB : Interp.progLit pb ≤ LB)
    (hLD : Interp.progLit pdm ≤ LD)
    (hR0 : ∀ i < R0.length, P.data.getD i 0 = R0.getD i 0)
    (hDN : ∀ i < DN.length, P.data.getD (R0.length + 1 + i) 0 = DN.getD i 0)
    (hSg : ∀ i < Sg.length, P.data.getD (R0.length + 1 + DN.length + i) 0 = Sg.getD i 0)
    (hSgl : Sg.length = 4 + 4 * Sg.getD 2 0 + 2 * Sg.getD 3 0)
    (hSg0 : ∀ i, 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 ≤ i → i < Sg.length → Sg.getD i 0 = 0)
    (h31 : e.nreg 31 = j) (hj : j < DN.length) (h30 : e.nreg 30 = v1) (h17 : e.nreg 17 = p)
    (rR : RunsWithin pr ⟨R0 ++ [DN.getD j 0], fun _ => 0⟩ Ws Tr Rj)
    (hRl : Rj.length = Sg.getD 3 0)
    (rS : RunsWithin psg ⟨setSg Sg A Rj p, fun _ => 0⟩ Ws Ts s)
    (rB : RunsWithin pb ⟨s, fun _ => 0⟩ Ws Tb b) (rD : RunsWithin pdm ⟨b, fun _ => 0⟩ Ws Td [v2])
    (hinW : ∀ i, P.data.getD i 0 ≤ W')
    (hbig : e.nreg 15 + 2 * R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws + Tr + Ts + Tb +
      Td + DN.length + 60 ≤ W') (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (innerBody cR LR cS LS cB LB cD LD) e e' k ∧
      k ≤ 7 * R0.length + 7 * Sg.length + 14 * Sg.getD 3 0 + 60 * (Tr + Ts + Tb + Td) + 280 ∧
      PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e' ∧
      e'.nreg 31 = j + 1 ∧ e'.nreg 30 = v1 ∧ e'.nreg 17 = p ∧ e'.nreg 18 = e.nreg 18 ∧
      e'.nreg 19 = e.nreg 19 ∧ e'.nreg 16 = e.nreg 16 ∧
      e'.nreg 29 = (if v1 = v2 then e.nreg 29 else 0) ∧ e.nreg 15 ≤ e'.nreg 15 ∧
      e'.nreg 15 ≤ e.nreg 15 + R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws + Tr + Ts +
        Tb + 30 := by
  have hw := hPS.wb
  have r9 := hPS.r9
  obtain ⟨e1, k1, ex1, hk1, hlt1, a37, a15, a15b, aout, az, alow, ar1, ao1⟩ :=
    rayS_exec (P := P) (W' := W') (e := e) (dn := DN.getD j 0) (cR := cR) (LR := LR) hpr hR0
      (by rw [hPS.r7, h31]; exact hDN j hj) (by rw [hPS.r9]; exact rR) hLR hw hPS.r0 hPS.r1
      hPS.r5 hPS.fresh hPS.cr.1 (by have := hPS.cr.2; have := hPS.base; omega) hinW
      (by rw [hPS.r7, h31]; omega) (by rw [hPS.r9]; omega) k16
  have hw1 := ex1.wb_right
  obtain ⟨e2, k2, ex2, hk2, b38, br2, bm2, bo2⟩ :
      ∃ e2 k2, Exec P W' (block [.constN 38 1]) e1 e2 k2 ∧ k2 = 1 ∧ e2.nreg 38 = 1 ∧
        (∀ r, r ≠ 38 → e2.nreg r = e1.nreg r) ∧ e2.nmem = e1.nmem ∧ e2.output = e1.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, rfl, rfl⟩ <;> config_simp
      intro r q; simp [upd_apply, q]
  have hw2 := ex2.wb_right
  have g : ∀ r, r < 100 → r ≠ 15 → (r < 20 ∨ 28 < r) → r ≠ 36 → r ≠ 37 → r ≠ 38 →
      e2.nreg r = e.nreg r := fun r h q1 q2 q3 q4 q5 => by
    rw [br2 r q5, ar1 r h q1 q2 q3 q4]
  have g8 : e2.nreg 8 = R0.length + 1 + DN.length :=
    (g 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hPS.r8
  have g9 : e2.nreg 9 = Ws :=
    (g 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hPS.r9
  have g17 : e2.nreg 17 = p :=
    (g 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans h17
  have hSg2 : ∀ i < Sg.length, P.data.getD (e2.nreg 8 + i) 0 = Sg.getD i 0 := fun i hi => by
    rw [g8]; exact hSg i hi
  have rS2 : RunsWithin psg ⟨setSg Sg A Rj (e2.nreg 17), fun _ => 0⟩ (e2.nreg 9) Ts s := by
    rw [g17, g9]; exact rS
  have rB2 : RunsWithin pb ⟨s, fun _ => 0⟩ (e2.nreg 9) Tb b := by rw [g9]; exact rB
  have rD2 : RunsWithin pdm ⟨b, fun _ => 0⟩ (e2.nreg 9) Td [v2] := by rw [g9]; exact rD
  obtain ⟨e3, k3, ex3, hk3, c32, c15a, c15b, cz, clow, cr3, co3⟩ :=
    chainS_exec (P := P) (W' := W') (e := e2) (Sg := Sg) (A := A) (C := Rj) (cS := cS) (LS
        := LS) (cB := cB)
      (LB := LB) (cD := cD) (LD := LD) hps hpb hpd hSg2 hSgl hSg0 rS2 rB2 rD2 hLS hLB hLD hw2
      ((g 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hPS.r0)
      ((g 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hPS.r1)
      ((g 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hPS.r4)
      ((g 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hPS.r12)
      ((g 34 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hPS.r34)
      ((g 35 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hPS.r35)
      (fun i hi => by
        rw [g 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bm2,
          alow _ (by have := hPS.a.2; have := hPS.base; omega)]
        exact hPS.a.1 i hi)
      (by rw [g 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            br2 15 (by omega), a15]; have := hPS.a.2; have := hPS.base; omega)
      (Or.inr ⟨by rw [b38]; omega, fun i hi => by
          rw [br2 37 (by omega), bm2]; exact aout i,
        by rw [br2 37 (by omega), br2 15 (by omega), a15, hRl]⟩)
      (fun x hx => by rw [bm2]; rw [br2 15 (by omega)] at hx; exact az x hx)
      (fun i hi => by rw [bm2, alow _ (by have := hPS.cs.2; have := hPS.base; omega)]
                      exact hPS.cs.1 i hi)
      (fun i hi => by rw [bm2, alow _ (by have := hPS.cb.2; have := hPS.base; omega)]
                      exact hPS.cb.1 i hi)
      (fun i hi => by rw [bm2, alow _ (by have := hPS.cd.2; have := hPS.base; omega)]
                      exact hPS.cd.1 i hi)
      (by rw [br2 15 (by omega)]; have := hPS.cs.2; have := hPS.base; omega)
      (by rw [br2 15 (by omega)]; have := hPS.cb.2; have := hPS.base; omega)
      (by rw [br2 15 (by omega)]; have := hPS.cd.2; have := hPS.base; omega) hinW
      (by rw [g8]; omega)
      (by rw [br2 15 (by omega), g9]; omega) k16
  have hw3 := ex3.wb_right
  have g3 : ∀ r, r < 100 → r ≠ 15 → (r < 20 ∨ 28 < r) → r ≠ 32 → r ≠ 36 → r ≠ 37 → r ≠ 38 →
      e3.nreg r = e.nreg r := fun r h q1 q2 q3 q4 q5 q6 => by
    rw [cr3 r h q1 q2 q3 q4, g r h q1 q2 q4 q5 q6]
  have h30' : e3.nreg 30 = v1 := by
    rw [g3 30 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h30]
  obtain ⟨e4, k4, ex4, hk4, d29, dr4, dm4, do4⟩ :
      ∃ e4 k4, Exec P W' (.ifLtN 30 32 (block [.copyN 29 0])
        (.ifLtN 32 30 (block [.copyN 29 0]) .skip)) e3 e4 k4 ∧ k4 ≤ 4 ∧
        e4.nreg 29 = (if v1 = v2 then e3.nreg 29 else 0) ∧
        (∀ r, r ≠ 29 → e4.nreg r = e3.nreg r) ∧ e4.nmem = e3.nmem ∧ e4.output = e3.output := by
    have q0 : e3.nreg 0 = 0 := by
      rw [g3 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hPS.r0
    by_cases q1 : v1 < v2
    · refine spec_ifLtN_true (by rw [h30', c32]; exact q1) ?_
      exec_block
      refine ⟨by omega, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · rw [q0, if_neg (by omega)]
      · intro r q; simp [upd_apply, q]
    · refine spec_ifLtN_false (by rw [h30', c32]; exact q1) ?_
      by_cases q2 : v2 < v1
      · refine spec_ifLtN_true (by rw [h30', c32]; exact q2) ?_
        exec_block
        refine ⟨by omega, ?_, ?_, rfl, rfl⟩ <;> config_simp
        · rw [q0, if_neg (by omega)]
        · intro r q; simp [upd_apply, q]
      · refine spec_ifLtN_false (by rw [h30', c32]; exact q2) (spec_skip hw3 ?_)
        exact ⟨by omega, by rw [if_pos (by omega)], fun _ _ => rfl, rfl, rfl⟩
  have hw4 := ex4.wb_right
  obtain ⟨e5, k5, ex5, hk5, f31, fr5, fm5, fo5⟩ :
      ∃ e5 k5, Exec P W' (block [.addN 31 31 1]) e4 e5 k5 ∧ k5 = 1 ∧ e5.nreg 31 = j + 1 ∧
        (∀ r, r ≠ 31 → e5.nreg r = e4.nreg r) ∧ e5.nmem = e4.nmem ∧ e5.output = e4.output := by
    have q31 : e4.nreg 31 = j := by
      rw [dr4 31 (by omega), g3 31 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega), h31]
    have q1 : e4.nreg 1 = 1 := by
      rw [dr4 1 (by omega), g3 1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)]; exact hPS.r1
    exec_block
    · config_simp; rw [q31, q1]; omega
    · refine ⟨rfl, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · rw [q31, q1]
      · intro r q; simp [upd_apply, q]
  have h5r : ∀ r, r < 100 → r ≠ 15 → (r < 20 ∨ 28 < r) → r ≠ 29 → r ≠ 31 → r ≠ 32 → r ≠ 36 →
      r ≠ 37 → r ≠ 38 → e5.nreg r = e.nreg r := fun r h q1 q2 q3 q4 q5 q6 q7 q8 => by
    rw [fr5 r q4, dr4 r q3, g3 r h q1 q2 q5 q6 q7 q8]
  have h15 : e5.nreg 15 = e3.nreg 15 := by rw [fr5 15 (by omega), dr4 15 (by omega)]
  have e21 : e2.nreg 15 = e1.nreg 15 := br2 15 (by omega)
  have hlow5 : ∀ x < e.nreg 15, e5.nmem x = e.nmem x := fun x hx => by
    rw [fm5, dm4, clow x (by rw [br2 15 (by omega)]; omega), bm2, alow x hx]
  refine ⟨e5, _, .seq ex1 (.seq ex2 (.seq ex3 (.seq ex4 ex5))), by omega, ?_, f31, ?_, ?_, ?_, ?_,
    ?_, ?_, by rw [h15]; omega, by rw [h15]; omega⟩
  · refine hPS.of_frame ex5.wb_right (fun r h hs => ?_) ?_ (by rw [h15]; omega) hlow5
      (fun x hx => by rw [fm5, dm4]; rw [h15] at hx; exact cz x hx) (by rw [fo5, do4, co3, bo2,
          ao1])
    · unfold Scratch at hs
      exact h5r r h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · exact h5r 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
  · rw [h5r 30 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), h30]
  · rw [h5r 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), h17]
  · exact h5r 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · exact h5r 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · exact h5r 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · rw [fr5 29 (by omega), d29, g3 29 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]

theorem if_all_succ (Q : ℕ → Prop) [DecidablePred Q] (j x : ℕ) :
    (if (∀ j' < j + 1, Q j') then x else 0) =
      if Q j then (if (∀ j' < j, Q j') then x else 0) else 0 := by
  by_cases hj : Q j
  · rw [if_pos hj]
    congr 1
    exact propext ⟨fun h j' hj' => h j' (by omega), fun h j' hj' => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | rfl
      · exact h j' h'
      · exact hj⟩
  · rw [if_neg hj, if_neg (fun h => hj (h j (by omega)))]

set_option maxHeartbeats 4000000 in
theorem innerLoop_exec {e : Config} {p v1 : ℕ} {rayOut : ℕ → List ℕ} {v2 : ℕ → ℕ}
    (hPS : PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e)
    (hpr : pr.IsWord) (hps : psg.IsWord) (hpb : pb.IsWord) (hpd : pdm.IsWord)
    (hLR : Interp.progLit pr ≤ LR) (hLS : Interp.progLit psg ≤ LS) (hLB : Interp.progLit pb ≤ LB)
    (hLD : Interp.progLit pdm ≤ LD)
    (hR0 : ∀ i < R0.length, P.data.getD i 0 = R0.getD i 0)
    (hDN : ∀ i < DN.length, P.data.getD (R0.length + 1 + i) 0 = DN.getD i 0)
    (hSg : ∀ i < Sg.length, P.data.getD (R0.length + 1 + DN.length + i) 0 = Sg.getD i 0)
    (hSgl : Sg.length = 4 + 4 * Sg.getD 2 0 + 2 * Sg.getD 3 0)
    (hSg0 : ∀ i, 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 ≤ i → i < Sg.length → Sg.getD i 0 = 0)
    (h31 : e.nreg 31 = 0) (h30 : e.nreg 30 = v1) (h17 : e.nreg 17 = p)
    (hruns : ∀ j < DN.length, (rayOut j).length = Sg.getD 3 0 ∧
      RunsWithin pr ⟨R0 ++ [DN.getD j 0], fun _ => 0⟩ Ws Tr (rayOut j) ∧
      ∃ s b, RunsWithin psg ⟨setSg Sg A (rayOut j) p, fun _ => 0⟩ Ws Ts s ∧
        RunsWithin pb ⟨s, fun _ => 0⟩ Ws Tb b ∧ RunsWithin pdm ⟨b, fun _ => 0⟩ Ws Td [v2 j])
    (hinW : ∀ i, P.data.getD i 0 ≤ W')
    (hbig : e.nreg 15 + DN.length * (R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws + Tr +
      Ts + Tb + 30) + 2 * R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws + Tr + Ts + Tb +
      Td + DN.length + 60 ≤ W') (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (.whileLtN 31 6 (innerBody cR LR cS LS cB LB cD LD)) e e' k ∧
      k ≤ DN.length * (7 * R0.length + 7 * Sg.length + 14 * Sg.getD 3 0 +
        60 * (Tr + Ts + Tb + Td) + 282) + 2 ∧
      PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e' ∧
      e'.nreg 30 = v1 ∧ e'.nreg 17 = p ∧ e'.nreg 18 = e.nreg 18 ∧ e'.nreg 19 = e.nreg 19 ∧
      e'.nreg 16 = e.nreg 16 ∧
      e'.nreg 29 = (if (∀ j < DN.length, v1 = v2 j) then e.nreg 29 else 0) ∧
      e.nreg 15 ≤ e'.nreg 15 ∧
      e'.nreg 15 ≤ e.nreg 15 + DN.length * (R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws +
        Tr + Ts + Tb + 30) := by
  classical
  set Mu := R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws + Tr + Ts + Tb + 30 with hMu
  set Cu := 7 * R0.length + 7 * Sg.length + 14 * Sg.getD 3 0 + 60 * (Tr + Ts + Tb + Td) + 282
    with hCu
  let I : Config → Prop := fun c =>
    PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc c ∧ c.nreg 31 ≤ DN.length ∧
    c.nreg 30 = v1 ∧ c.nreg 17 = p ∧ c.nreg 18 = e.nreg 18 ∧ c.nreg 19 = e.nreg 19 ∧
    c.nreg 16 = e.nreg 16 ∧
    c.nreg 29 = (if (∀ j < c.nreg 31, v1 = v2 j) then e.nreg 29 else 0) ∧
    e.nreg 15 ≤ c.nreg 15 ∧ c.nreg 15 ≤ e.nreg 15 + c.nreg 31 * Mu
  have hI0 : I e := ⟨hPS, by omega, h30, h17, rfl, rfl, rfl,
    by rw [h31]; simp, le_rfl, by rw [h31]; simp⟩
  obtain ⟨c', k, ex, hI', hexit, hk⟩ := Exec.whileLtN_potential (P := P) (W := W') (a := 31)
    (b := 6) (body := innerBody cR LR cS LS cB LB cD LD) I
    (fun c => Cu * (DN.length - c.nreg 31)) (fun c h => h.1.wb) (fun c hI ht => by
      obtain ⟨hPSc, hj, hc30, hc17, hc18, hc19, hc16, hc29, hc15a, hc15b⟩ := hI
      rw [hPSc.r6] at ht
      obtain ⟨hl, rR, s, b, rS, rB, rD⟩ := hruns (c.nreg 31) ht
      have hmul : c.nreg 31 * Mu + Mu ≤ DN.length * Mu := by
        have := Nat.mul_le_mul_right Mu (show c.nreg 31 + 1 ≤ DN.length by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      obtain ⟨c1, k1, ex1, hk1, hPS1, d31, d30, d17, d18, d19, d16, d29, d15a, d15b⟩ :=
        innerBody_exec (P := P) (W' := W') (e := c) (j := c.nreg 31) hPSc hpr hps hpb hpd hLR
          hLS hLB hLD hR0 hDN hSg hSgl hSg0 rfl ht hc30 hc17 rR hl rS rB rD hinW
          (by omega) k16
      refine ⟨c1, k1, ex1, ⟨hPS1, by omega, d30, d17, by rw [d18, hc18], by rw [d19, hc19],
        by rw [d16, hc16], ?_, by omega, ?_⟩, ?_⟩
      · rw [d29, d31, if_all_succ (fun j => v1 = v2 j), hc29]
      · rw [d31, Nat.add_mul, Nat.one_mul]; omega
      · rw [d31]
        have : DN.length - c.nreg 31 = (DN.length - (c.nreg 31 + 1)) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]; omega) hI0
  obtain ⟨hPS', hj', h30', h17', h18', h19', h16', h29', h15a', h15b'⟩ := hI'
  have hend : c'.nreg 31 = DN.length := by rw [hPS'.r6] at hexit; omega
  refine ⟨c', k, ex, ?_, hPS', h30', h17', h18', h19', h16', by rw [h29', hend], h15a',
    by rw [hend] at h15b'; exact h15b'⟩
  rw [h31, Nat.sub_zero] at hk
  rw [Nat.mul_comm]; exact hk

set_option maxHeartbeats 4000000 in
theorem primeWork_exec {e : Config} {p v1 : ℕ} {s1 b1 : List ℕ} {rayOut : ℕ → List ℕ}
    {v2 : ℕ → ℕ}
    (hPS : PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e)
    (hpr : pr.IsWord) (hps : psg.IsWord) (hpb : pb.IsWord) (hpd : pdm.IsWord)
    (hLR : Interp.progLit pr ≤ LR) (hLS : Interp.progLit psg ≤ LS) (hLB : Interp.progLit pb ≤ LB)
    (hLD : Interp.progLit pdm ≤ LD)
    (hR0 : ∀ i < R0.length, P.data.getD i 0 = R0.getD i 0)
    (hDN : ∀ i < DN.length, P.data.getD (R0.length + 1 + i) 0 = DN.getD i 0)
    (hSg : ∀ i < Sg.length, P.data.getD (R0.length + 1 + DN.length + i) 0 = Sg.getD i 0)
    (hSgl : Sg.length = 4 + 4 * Sg.getD 2 0 + 2 * Sg.getD 3 0)
    (hSg0 : ∀ i, 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 ≤ i → i < Sg.length → Sg.getD i 0 = 0)
    (h17 : e.nreg 17 = p) (h18 : e.nreg 18 + 1 ≤ W')
    (rS1 : RunsWithin psg ⟨setSg Sg A [] p, fun _ => 0⟩ Ws Ts s1)
    (rB1 : RunsWithin pb ⟨s1, fun _ => 0⟩ Ws Tb b1)
    (rD1 : RunsWithin pdm ⟨b1, fun _ => 0⟩ Ws Td [v1])
    (hruns : ∀ j < DN.length, (rayOut j).length = Sg.getD 3 0 ∧
      RunsWithin pr ⟨R0 ++ [DN.getD j 0], fun _ => 0⟩ Ws Tr (rayOut j) ∧
      ∃ s b, RunsWithin psg ⟨setSg Sg A (rayOut j) p, fun _ => 0⟩ Ws Ts s ∧
        RunsWithin pb ⟨s, fun _ => 0⟩ Ws Tb b ∧ RunsWithin pdm ⟨b, fun _ => 0⟩ Ws Td [v2 j])
    (hinW : ∀ i, P.data.getD i 0 ≤ W')
    (hbig : e.nreg 15 + (DN.length + 1) * (R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws +
      Tr + Ts + Tb + 30) + 2 * R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws + Tr + Ts +
      Tb + Td + DN.length + 60 ≤ W') (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (primeWork cR LR cS LS cB LB cD LD) e e' k ∧
      k ≤ (DN.length + 1) * (7 * R0.length + 7 * Sg.length + 14 * Sg.getD 3 0 +
        60 * (Tr + Ts + Tb + Td) + 282) + 20 ∧
      PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e' ∧
      e'.nreg 17 = p ∧ e'.nreg 18 = e.nreg 18 + 1 ∧ e'.nreg 16 = e.nreg 16 ∧
      e'.nreg 19 = (if 0 < v1 then 1 else e.nreg 19) ∧
      e'.nreg 29 = (if (∀ j < DN.length, v1 = v2 j) then e.nreg 29 else 0) ∧
      e.nreg 15 ≤ e'.nreg 15 ∧
      e'.nreg 15 ≤ e.nreg 15 + (DN.length + 1) * (R0.length + Sg.length + LR + LS + LB + LD +
        8 * Ws + Tr + Ts + Tb + 30) := by
  have hw := hPS.wb
  have r9 := hPS.r9
  set Mu := R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws + Tr + Ts + Tb + 30 with hMu
  obtain ⟨e1, k1, ex1, hk1, a38, ar1, am1, ao1⟩ :
      ∃ e1 k1, Exec P W' (block [.constN 38 0]) e e1 k1 ∧ k1 = 1 ∧ e1.nreg 38 = 0 ∧
        (∀ r, r ≠ 38 → e1.nreg r = e.nreg r) ∧ e1.nmem = e.nmem ∧ e1.output = e.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, rfl, rfl⟩ <;> config_simp
      intro r q; simp [upd_apply, q]
  have hw1 := ex1.wb_right
  have hSg1 : ∀ i < Sg.length, P.data.getD (e1.nreg 8 + i) 0 = Sg.getD i 0 := fun i hi => by
    rw [ar1 8 (by omega), hPS.r8]; exact hSg i hi
  have rS1' : RunsWithin psg ⟨setSg Sg A [] (e1.nreg 17), fun _ => 0⟩ (e1.nreg 9) Ts s1 := by
    rw [ar1 17 (by omega), ar1 9 (by omega), h17, r9]; exact rS1
  have rB1' : RunsWithin pb ⟨s1, fun _ => 0⟩ (e1.nreg 9) Tb b1 := by
    rw [ar1 9 (by omega), r9]; exact rB1
  have rD1' : RunsWithin pdm ⟨b1, fun _ => 0⟩ (e1.nreg 9) Td [v1] := by
    rw [ar1 9 (by omega), r9]; exact rD1
  obtain ⟨e2, k2, ex2, hk2, c32, c15a, c15b, cz, clow, cr2, co2⟩ :=
    chainS_exec (P := P) (W' := W') (e := e1) (Sg := Sg) (A := A) (C := []) (cS := cS)
      (LS := LS) (cB := cB) (LB := LB) (cD := cD) (LD := LD) hps hpb hpd hSg1 hSgl hSg0 rS1'
      rB1' rD1' hLS hLB hLD hw1
      (by rw [ar1 0 (by omega)]; exact hPS.r0) (by rw [ar1 1 (by omega)]; exact hPS.r1)
      (by rw [ar1 4 (by omega)]; exact hPS.r4) (by rw [ar1 12 (by omega)]; exact hPS.r12)
      (by rw [ar1 34 (by omega)]; exact hPS.r34) (by rw [ar1 35 (by omega)]; exact hPS.r35)
      (fun i hi => by rw [ar1 16 (by omega), am1]; exact hPS.a.1 i hi)
      (by rw [ar1 16 (by omega), ar1 15 (by omega)]; have := hPS.a.2; have := hPS.base; omega)
      (Or.inl ⟨a38, rfl⟩)
      (fun x hx => by rw [am1]; rw [ar1 15 (by omega)] at hx; exact hPS.fresh x hx)
      (fun i hi => by rw [am1]; exact hPS.cs.1 i hi)
      (fun i hi => by rw [am1]; exact hPS.cb.1 i hi)
      (fun i hi => by rw [am1]; exact hPS.cd.1 i hi)
      (by rw [ar1 15 (by omega)]; have := hPS.cs.2; have := hPS.base; omega)
      (by rw [ar1 15 (by omega)]; have := hPS.cb.2; have := hPS.base; omega)
      (by rw [ar1 15 (by omega)]; have := hPS.cd.2; have := hPS.base; omega) hinW
      (by rw [ar1 8 (by omega), hPS.r8]; omega)
      (by rw [ar1 15 (by omega), ar1 9 (by omega), r9]
          have : Mu ≤ (DN.length + 1) * Mu := Nat.le_mul_of_pos_left _ (by omega)
          omega) k16
  have hw2 := ex2.wb_right
  have g2 : ∀ r, r < 100 → r ≠ 15 → (r < 20 ∨ 28 < r) → r ≠ 32 → r ≠ 36 → r ≠ 38 →
      e2.nreg r = e.nreg r := fun r h q1 q2 q3 q4 q5 => by
    rw [cr2 r h q1 q2 q3 q4, ar1 r q5]
  obtain ⟨e3, k3, ex3, hk3, d30, d31, dr3, dm3, do3⟩ :
      ∃ e3 k3, Exec P W' (block [.copyN 30 32]) e2 e3 k3 ∧ k3 = 1 ∧ e3.nreg 30 = v1 ∧
        e3.nreg 31 = e2.nreg 31 ∧
        (∀ r, r ≠ 30 → e3.nreg r = e2.nreg r) ∧ e3.nmem = e2.nmem ∧ e3.output = e2.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · exact c32
    · intro r q; simp [upd_apply, q]
  have hw3 := ex3.wb_right
  have q0 : e3.nreg 0 = 0 := by
    rw [dr3 0 (by omega), g2 0 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact hPS.r0
  obtain ⟨e4, k4, ex4, hk4, f19, fr4, fm4, fo4⟩ :
      ∃ e4 k4, Exec P W' (.ifLtN 0 30 (block [.copyN 19 1]) .skip) e3 e4 k4 ∧ k4 ≤ 2 ∧
        e4.nreg 19 = (if 0 < v1 then 1 else e.nreg 19) ∧
        (∀ r, r ≠ 19 → e4.nreg r = e3.nreg r) ∧ e4.nmem = e3.nmem ∧ e4.output = e3.output := by
    by_cases q : 0 < v1
    · refine spec_ifLtN_true (by rw [q0, d30]; exact q) ?_
      exec_block
      refine ⟨by omega, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · rw [dr3 1 (by omega), g2 1 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), hPS.r1, if_pos q]
      · intro r q'; simp [upd_apply, q']
    · refine spec_ifLtN_false (by rw [q0, d30]; exact q) (spec_skip hw3 ?_)
      refine ⟨by omega, ?_, fun _ _ => rfl, rfl, rfl⟩
      rw [if_neg q, dr3 19 (by omega), g2 19 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)]
  have hw4 := ex4.wb_right
  obtain ⟨e5, k5, ex5, hk5, g31, gr5, gm5, go5⟩ :
      ∃ e5 k5, Exec P W' (block [.copyN 31 0]) e4 e5 k5 ∧ k5 = 1 ∧ e5.nreg 31 = 0 ∧
        (∀ r, r ≠ 31 → e5.nreg r = e4.nreg r) ∧ e5.nmem = e4.nmem ∧ e5.output = e4.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rw [fr4 0 (by omega), q0]
    · intro r q; simp [upd_apply, q]
  have hw5 := ex5.wb_right
  have h5r : ∀ r, r < 100 → r ≠ 15 → (r < 20 ∨ 28 < r) → r ≠ 19 → r ≠ 30 → r ≠ 31 → r ≠ 32 →
      r ≠ 36 → r ≠ 38 → e5.nreg r = e.nreg r := fun r h q1 q2 q3 q4 q5 q6 q7 q8 => by
    rw [gr5 r q5, fr4 r q3, dr3 r q4, g2 r h q1 q2 q6 q7 q8]
  have e2l : e1.nreg 15 = e.nreg 15 := ar1 15 (by omega)
  have e19 : e1.nreg 9 = Ws := (ar1 9 (by omega)).trans r9
  have h515 : e5.nreg 15 = e2.nreg 15 := by
    rw [gr5 15 (by omega), fr4 15 (by omega), dr3 15 (by omega)]
  have hPS5 : PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e5 := by
    refine hPS.of_frame hw5 (fun r h hs => ?_) ?_ (by rw [h515]; omega) (fun x hx => ?_)
      (fun x hx => by rw [gm5, fm4, dm3]; rw [h515] at hx; exact cz x hx)
      (by rw [go5, fo4, do3, co2, ao1])
    · unfold Scratch at hs
      exact h5r r h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · exact h5r 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    · rw [gm5, fm4, dm3, clow x (by omega), am1]
  obtain ⟨e6, k6, ex6, hk6, hPS6, i30, i17, i18, i19, i16, i29, i15a, i15b⟩ :=
    innerLoop_exec (P := P) (W' := W') (e := e5) (p := p) (v1 := v1) (rayOut := rayOut)
      (v2 := v2) hPS5 hpr hps hpb hpd hLR hLS hLB hLD hR0 hDN hSg hSgl hSg0 g31
      (by rw [gr5 30 (by omega), fr4 30 (by omega), d30])
      (by rw [h5r 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega), h17]) hruns hinW
      (by rw [h515, ← hMu]
          have : (DN.length + 1) * Mu = DN.length * Mu + Mu := by ring
          omega) k16
  have hw6 := ex6.wb_right
  obtain ⟨e7, k7, ex7, hk7, j18, jr7, jm7, jo7⟩ :
      ∃ e7 k7, Exec P W' (block [.addN 18 18 1]) e6 e7 k7 ∧ k7 = 1 ∧
        e7.nreg 18 = e.nreg 18 + 1 ∧
        (∀ r, r ≠ 18 → e7.nreg r = e6.nreg r) ∧ e7.nmem = e6.nmem ∧ e7.output = e6.output := by
    have q18 : e6.nreg 18 = e.nreg 18 := by
      rw [i18, h5r 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]
    have q1 := hPS6.r1
    exec_block
    · config_simp; rw [q18, q1]; exact h18
    · refine ⟨rfl, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · rw [q18, q1]
      · intro r q; simp [upd_apply, q]
  refine ⟨e7, _, .seq ex1 (.seq ex2 (.seq ex3 (.seq ex4 (.seq ex5 (.seq ex6 ex7))))), ?_,
    ?_, by rw [jr7 17 (by omega), i17], j18, by rw [jr7 16 (by omega), i16,
      h5r 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)],
    by rw [jr7 19 (by omega), i19, gr5 19 (by omega), f19],
    by rw [jr7 29 (by omega), i29, h5r 29 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)],
    by rw [jr7 15 (by omega)]; omega, ?_⟩
  · have : (DN.length + 1) * (7 * R0.length + 7 * Sg.length + 14 * Sg.getD 3 0 +
        60 * (Tr + Ts + Tb + Td) + 282) = DN.length * (7 * R0.length + 7 * Sg.length +
        14 * Sg.getD 3 0 + 60 * (Tr + Ts + Tb + Td) + 282) + (7 * R0.length + 7 * Sg.length +
        14 * Sg.getD 3 0 + 60 * (Tr + Ts + Tb + Td) + 282) := by ring
    have : Sg.getD 3 0 ≤ Sg.length := by omega
    omega
  · refine hPS6.of_frame ex7.wb_right (fun r h hs => ?_) (jr7 16 (by omega))
      (by rw [jr7 15 (by omega)]) (fun x _ => by rw [jm7])
      (fun x hx => by rw [jm7]; rw [jr7 15 (by omega)] at hx; exact hPS6.fresh x hx)
      (by rw [jo7])
    unfold Scratch at hs
    exact jr7 r (by omega)
  · rw [jr7 15 (by omega)]
    rw [← hMu] at i15b
    have : (DN.length + 1) * Mu = DN.length * Mu + Mu := by ring
    omega

set_option maxHeartbeats 4000000 in
theorem outerBody_exec {e : Config} {p bv v1 Tq Mu Cu : ℕ} {rayOut : ℕ → List ℕ}
    {v2 : ℕ → ℕ}
    (hPS : PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e)
    (hpr : pr.IsWord) (hps : psg.IsWord) (hpb : pb.IsWord) (hpd : pdm.IsWord)
    (hpI : pip.IsWord)
    (hLR : Interp.progLit pr ≤ LR) (hLS : Interp.progLit psg ≤ LS) (hLB : Interp.progLit pb ≤ LB)
    (hLD : Interp.progLit pdm ≤ LD) (hLI : Interp.progLit pip ≤ LI)
    (hR0 : ∀ i < R0.length, P.data.getD i 0 = R0.getD i 0)
    (hDN : ∀ i < DN.length, P.data.getD (R0.length + 1 + i) 0 = DN.getD i 0)
    (hSg : ∀ i < Sg.length, P.data.getD (R0.length + 1 + DN.length + i) 0 = Sg.getD i 0)
    (hSgl : Sg.length = 4 + 4 * Sg.getD 2 0 + 2 * Sg.getD 3 0)
    (hSg0 : ∀ i, 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 ≤ i → i < Sg.length → Sg.getD i 0 = 0)
    (hMu : Mu = R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws + Tr + Ts + Tb + 30)
    (hCu : Cu = 7 * R0.length + 7 * Sg.length + 14 * Sg.getD 3 0 + 60 * (Tr + Ts + Tb + Td) +
      282)
    (h17 : e.nreg 17 = p) (h17W : p + 1 ≤ W') (h18 : e.nreg 18 + 1 ≤ W')
    (rI : RunsWithin pip ⟨[p], fun _ => 0⟩ Ws Tq [bv])
    (hprime : 0 < bv → (∃ s1 b1, RunsWithin psg ⟨setSg Sg A [] p, fun _ => 0⟩ Ws Ts s1 ∧
      RunsWithin pb ⟨s1, fun _ => 0⟩ Ws Tb b1 ∧ RunsWithin pdm ⟨b1, fun _ => 0⟩ Ws Td [v1]) ∧
      ∀ j < DN.length, (rayOut j).length = Sg.getD 3 0 ∧
        RunsWithin pr ⟨R0 ++ [DN.getD j 0], fun _ => 0⟩ Ws Tr (rayOut j) ∧
        ∃ s b, RunsWithin psg ⟨setSg Sg A (rayOut j) p, fun _ => 0⟩ Ws Ts s ∧
          RunsWithin pb ⟨s, fun _ => 0⟩ Ws Tb b ∧ RunsWithin pdm ⟨b, fun _ => 0⟩ Ws Td [v2 j])
    (hinW : ∀ i, P.data.getD i 0 ≤ W')
    (hbig : e.nreg 15 + LI + 2 * Ws + Tq + 10 + (DN.length + 1) * Mu + 2 * R0.length +
      Sg.length + LR + LS + LB + LD + 8 * Ws + Tr + Ts + Tb + Td + DN.length + 60 ≤ W')
    (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (outerBody cR LR cS LS cB LB cD LD cI LI) e e' k ∧
      k ≤ 60 * Tq + 55 + (if 0 < bv then (DN.length + 1) * Cu + 20 else 0) ∧
      PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e' ∧
      e'.nreg 17 = p + 1 ∧ e'.nreg 18 = (if 0 < bv then e.nreg 18 + 1 else e.nreg 18) ∧
      e'.nreg 16 = e.nreg 16 ∧
      e'.nreg 19 = (if 0 < bv ∧ 0 < v1 then 1 else e.nreg 19) ∧
      e'.nreg 29 = (if 0 < bv ∧ ¬ (∀ j < DN.length, v1 = v2 j) then 0 else e.nreg 29) ∧
      e.nreg 15 ≤ e'.nreg 15 ∧
      e'.nreg 15 ≤ e.nreg 15 + LI + 2 * Ws + 10 + (DN.length + 1) * Mu := by
  have hw := hPS.wb
  have r9 := hPS.r9
  obtain ⟨e1, k1, ex1, hk1, t33, t15a, t15b, tz, tlow, tr1, to1⟩ :=
    testS_exec (P := P) (W' := W') (e := e) (cI := cI) (LI := LI) hpI
      (by rw [r9, h17]; exact rI) hLI hw hPS.r1 hPS.fresh hPS.ci.1
      (by have := hPS.ci.2; have := hPS.base; omega)
      (by rw [r9]; omega) k16
  have hw1 := ex1.wb_right
  rw [r9] at t15b
  have hPS1 : PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e1 := by
    refine hPS.of_frame hw1 (fun r h hs => ?_) (tr1 16 (by omega) (by omega) (by omega)
      (by omega) (by omega)) (by omega) tlow tz to1
    unfold Scratch at hs
    exact tr1 r h (by omega) (by omega) (by omega) (by omega)
  have e17 : e1.nreg 17 = p := by rw [tr1 17 (by omega) (by omega) (by omega) (by omega)
    (by omega), h17]
  have e18 : e1.nreg 18 = e.nreg 18 := tr1 18 (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have e19 : e1.nreg 19 = e.nreg 19 := tr1 19 (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have e29 : e1.nreg 29 = e.nreg 29 := tr1 29 (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have e16 : e1.nreg 16 = e.nreg 16 := tr1 16 (by omega) (by omega) (by omega) (by omega)
    (by omega)
  obtain ⟨e2, k2, ex2, hk2, hPS2, u17, u18, u16, u19, u29, u15a, u15b⟩ :
      ∃ e2 k2, Exec P W' (.ifLtN 33 1 .skip (primeWork cR LR cS LS cB LB cD LD)) e1 e2 k2 ∧
        k2 ≤ 2 + (if 0 < bv then (DN.length + 1) * Cu + 20 else 0) ∧
        PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e2 ∧
        e2.nreg 17 = p ∧ e2.nreg 18 = (if 0 < bv then e.nreg 18 + 1 else e.nreg 18) ∧
        e2.nreg 16 = e.nreg 16 ∧
        e2.nreg 19 = (if 0 < bv ∧ 0 < v1 then 1 else e.nreg 19) ∧
        e2.nreg 29 = (if 0 < bv ∧ ¬ (∀ j < DN.length, v1 = v2 j) then 0 else e.nreg 29) ∧
        e1.nreg 15 ≤ e2.nreg 15 ∧ e2.nreg 15 ≤ e1.nreg 15 + (DN.length + 1) * Mu := by
    by_cases hb : 0 < bv
    · obtain ⟨⟨s1, b1, rS1, rB1, rD1⟩, hruns⟩ := hprime hb
      have q1 := hPS1.r1
      refine spec_ifLtN_false (by rw [t33, q1]; omega) ?_
      obtain ⟨e2, k2, ex2, hk2, hPS2, u17, u18, u16, u19, u29, u15a, u15b⟩ :=
        primeWork_exec (P := P) (W' := W') (e := e1) (p := p) (v1 := v1) (s1 := s1) (b1 := b1)
          (rayOut := rayOut) (v2 := v2) hPS1 hpr hps hpb hpd hLR hLS hLB hLD hR0 hDN hSg hSgl
          hSg0 e17 (by rw [e18]; exact h18) rS1 rB1 rD1 hruns hinW
          (by rw [← hMu]; omega) k16
      rw [← hMu] at u15b
      rw [← hCu] at hk2
      refine ⟨e2, _, ex2, by rw [if_pos hb]; omega, hPS2, u17, by rw [u18, e18, if_pos hb],
        by rw [u16, e16],
        ?_, ?_, u15a, u15b⟩
      · rw [u19, e19]
        by_cases hv : 0 < v1
        · rw [if_pos hv, if_pos ⟨hb, hv⟩]
        · rw [if_neg hv, if_neg (fun h => hv h.2)]
      · rw [u29, e29]
        by_cases hv : ∀ j < DN.length, v1 = v2 j
        · rw [if_pos hv, if_neg (fun h => h.2 hv)]
        · rw [if_neg hv, if_pos ⟨hb, hv⟩]
    · have q1 := hPS1.r1
      refine spec_ifLtN_true (by rw [t33, q1]; omega) (spec_skip hw1 ?_)
      refine ⟨by rw [if_neg hb]; omega, hPS1, e17, by rw [e18, if_neg hb], e16, by rw [e19, if_neg
        (fun h => hb h.1)], by rw [e29, if_neg (fun h => hb h.1)], le_refl _, by omega⟩
  have hw2 := ex2.wb_right
  obtain ⟨e3, k3, ex3, hk3, w17, wr3, wm3, wo3⟩ :
      ∃ e3 k3, Exec P W' (block [.addN 17 17 1]) e2 e3 k3 ∧ k3 = 1 ∧ e3.nreg 17 = p + 1 ∧
        (∀ r, r ≠ 17 → e3.nreg r = e2.nreg r) ∧ e3.nmem = e2.nmem ∧ e3.output = e2.output := by
    have q1 := hPS2.r1
    exec_block
    · config_simp; rw [u17, q1]; exact h17W
    · refine ⟨rfl, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · rw [u17, q1]
      · intro r q; simp [upd_apply, q]
  refine ⟨e3, _, .seq ex1 (.seq ex2 ex3), by omega, ?_, w17,
    by rw [wr3 18 (by omega), u18], by rw [wr3 16 (by omega), u16],
    by rw [wr3 19 (by omega), u19], by rw [wr3 29 (by omega), u29],
    by rw [wr3 15 (by omega)]; omega, by rw [wr3 15 (by omega)]; omega⟩
  refine hPS2.of_frame ex3.wb_right (fun r h hs => ?_) (wr3 16 (by omega))
    (by rw [wr3 15 (by omega)]) (fun x _ => by rw [wm3])
    (fun x hx => by rw [wm3]; rw [wr3 15 (by omega)] at hx; exact hPS2.fresh x hx)
    (by rw [wo3])
  unfold Scratch at hs
  exact wr3 r (by omega)

set_option maxHeartbeats 4000000 in
open Classical in
theorem outerLoop_exec {e : Config} {Qb K Mu Cu Mo Ct Cp : ℕ} {BV V1 : ℕ → ℕ}
    {V2 : ℕ → ℕ → ℕ} {Ray : ℕ → ℕ → List ℕ}
    (hPS : PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 K e)
    (hpr : pr.IsWord) (hps : psg.IsWord) (hpb : pb.IsWord) (hpd : pdm.IsWord)
    (hpI : pip.IsWord)
    (hLR : Interp.progLit pr ≤ LR) (hLS : Interp.progLit psg ≤ LS) (hLB : Interp.progLit pb ≤ LB)
    (hLD : Interp.progLit pdm ≤ LD) (hLI : Interp.progLit pip ≤ LI)
    (hR0 : ∀ i < R0.length, P.data.getD i 0 = R0.getD i 0)
    (hDN : ∀ i < DN.length, P.data.getD (R0.length + 1 + i) 0 = DN.getD i 0)
    (hSg : ∀ i < Sg.length, P.data.getD (R0.length + 1 + DN.length + i) 0 = Sg.getD i 0)
    (hSgl : Sg.length = 4 + 4 * Sg.getD 2 0 + 2 * Sg.getD 3 0)
    (hSg0 : ∀ i, 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 ≤ i → i < Sg.length → Sg.getD i 0 = 0)
    (hMu : Mu = R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws + Tr + Ts + Tb + 30)
    (hCu : Cu = 7 * R0.length + 7 * Sg.length + 14 * Sg.getD 3 0 + 60 * (Tr + Ts + Tb + Td) +
      282)
    (hMo : Mo = LI + 2 * Ws + 10 + (DN.length + 1) * Mu)
    (hCt : Ct = 60 * Tq + 57) (hCp : Cp = (DN.length + 1) * Cu + 20)
    (h17 : e.nreg 17 = 0) (h18 : e.nreg 18 = 0) (h19 : e.nreg 19 = 0) (h29 : e.nreg 29 = 1)
    (hK : K ≤ Nat.count (fun x => 0 < BV x) Qb) (hKQ : K ≤ Qb) (hQW : Qb + 1 ≤ W')
    (rI : ∀ q < Qb, RunsWithin pip ⟨[q], fun _ => 0⟩ Ws Tq [BV q])
    (hprime : ∀ q < Qb, 0 < BV q →
      (∃ s1 b1, RunsWithin psg ⟨setSg Sg A [] q, fun _ => 0⟩ Ws Ts s1 ∧
        RunsWithin pb ⟨s1, fun _ => 0⟩ Ws Tb b1 ∧ RunsWithin pdm ⟨b1, fun _ => 0⟩ Ws Td [V1 q]) ∧
      ∀ j < DN.length, (Ray q j).length = Sg.getD 3 0 ∧
        RunsWithin pr ⟨R0 ++ [DN.getD j 0], fun _ => 0⟩ Ws Tr (Ray q j) ∧
        ∃ s b, RunsWithin psg ⟨setSg Sg A (Ray q j) q, fun _ => 0⟩ Ws Ts s ∧
          RunsWithin pb ⟨s, fun _ => 0⟩ Ws Tb b ∧ RunsWithin pdm ⟨b, fun _ => 0⟩ Ws Td [V2 q j])
    (hinW : ∀ i, P.data.getD i 0 ≤ W')
    (hbig : e.nreg 15 + Qb * Mo + LI + 2 * Ws + Tq + 10 + (DN.length + 1) * Mu +
      2 * R0.length + Sg.length + LR + LS + LB + LD + 8 * Ws + Tr + Ts + Tb + Td + DN.length +
      60 ≤ W')
    (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (.whileLtN 18 13 (outerBody cR LR cS LS cB LB cD LD cI LI)) e e' k ∧
      k ≤ Ct * Qb + Cp * K + 2 ∧
      PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 K e' ∧
      e'.nreg 16 = e.nreg 16 ∧ e'.nreg 17 ≤ Qb ∧
      Nat.count (fun x => 0 < BV x) (e'.nreg 17) = K ∧
      e'.nreg 19 = (if ∃ q < e'.nreg 17, 0 < BV q ∧ 0 < V1 q then 1 else 0) ∧
      e'.nreg 29 = (if ∀ q < e'.nreg 17, 0 < BV q → ∀ j < DN.length, V1 q = V2 q j
        then 1 else 0) ∧
      e.nreg 15 ≤ e'.nreg 15 ∧ e'.nreg 15 ≤ e.nreg 15 + Qb * Mo := by
  let I : Config → Prop := fun c =>
    PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 K c ∧
    c.nreg 17 ≤ Qb ∧ c.nreg 18 = Nat.count (fun x => 0 < BV x) (c.nreg 17) ∧ c.nreg 18 ≤ K ∧
    c.nreg 16 = e.nreg 16 ∧
    c.nreg 19 = (if ∃ q < c.nreg 17, 0 < BV q ∧ 0 < V1 q then 1 else 0) ∧
    c.nreg 29 = (if ∀ q < c.nreg 17, 0 < BV q → ∀ j < DN.length, V1 q = V2 q j
      then 1 else 0) ∧
    e.nreg 15 ≤ c.nreg 15 ∧ c.nreg 15 ≤ e.nreg 15 + c.nreg 17 * Mo
  have hI0 : I e := ⟨hPS, by omega, by rw [h18, h17]; simp, by omega, rfl,
    by rw [h19, h17]; simp, by rw [h29, h17]; simp, le_rfl, by rw [h17]; simp⟩
  obtain ⟨c', k, ex, hI', hexit, hk⟩ := Exec.whileLtN_potential (P := P) (W := W') (a := 18)
    (b := 13) (body := outerBody cR LR cS LS cB LB cD LD cI LI) I
    (fun c => Ct * (Qb - c.nreg 17) + Cp * (K - c.nreg 18)) (fun c h => h.1.wb)
    (fun c hI ht => by
      obtain ⟨hPSc, hq, hc18, hc18K, hc16, hc19, hc29, hc15a, hc15b⟩ := hI
      rw [hPSc.r13] at ht
      have hqQ : c.nreg 17 < Qb := by
        by_contra hcon
        have := Nat.count_monotone (fun x => 0 < BV x) (show Qb ≤ c.nreg 17 by omega)
        omega
      have hmul : c.nreg 17 * Mo + Mo ≤ Qb * Mo := by
        have := Nat.mul_le_mul_right Mo (show c.nreg 17 + 1 ≤ Qb by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      obtain ⟨c1, k1, ex1, hk1, hPS1, d17, d18, d16, d19, d29, d15a, d15b⟩ :=
        outerBody_exec (P := P) (W' := W') (e := c) (p := c.nreg 17) (bv := BV (c.nreg 17))
          (v1 := V1 (c.nreg 17)) (Tq := Tq) (Mu := Mu) (Cu := Cu)
          (rayOut := Ray (c.nreg 17)) (v2 := V2 (c.nreg 17)) hPSc hpr hps hpb hpd hpI hLR hLS
          hLB hLD hLI hR0 hDN hSg hSgl hSg0 hMu hCu rfl (by omega) (by omega)
          (rI _ hqQ) (hprime _ hqQ) hinW (by omega) k16
      refine ⟨c1, k1, ex1, ⟨hPS1, by omega, ?_, ?_, by rw [d16, hc16], ?_, ?_, by omega, ?_⟩, ?_⟩
      · rw [d18, d17, Nat.count_succ, hc18]
        by_cases hb : 0 < BV (c.nreg 17) <;> simp [hb]
      · rw [d18]; split_ifs <;> omega
      · rw [d19, d17, hc19]
        by_cases hx : 0 < BV (c.nreg 17) ∧ 0 < V1 (c.nreg 17)
        · rw [if_pos hx, if_pos ⟨c.nreg 17, by omega, hx⟩]
        · rw [if_neg hx]
          by_cases hy : ∃ q < c.nreg 17, 0 < BV q ∧ 0 < V1 q
          · rw [if_pos hy, if_pos (by obtain ⟨q, hq, h⟩ := hy; exact ⟨q, by omega, h⟩)]
          · rw [if_neg hy, if_neg]
            rintro ⟨q, hq1, h⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hq1 with hq1 | hq1
            · exact hy ⟨q, hq1, h⟩
            · exact hx (hq1 ▸ h)
      · rw [d29, d17, hc29]
        by_cases hx : 0 < BV (c.nreg 17) ∧ ¬ (∀ j < DN.length, V1 (c.nreg 17) = V2 (c.nreg 17) j)
        · rw [if_pos hx, if_neg]
          intro h
          exact hx.2 (h _ (by omega) hx.1)
        · rw [if_neg hx]
          by_cases hy : ∀ q < c.nreg 17, 0 < BV q → ∀ j < DN.length, V1 q = V2 q j
          · rw [if_pos hy, if_pos]
            intro q hq1 hb
            rcases Nat.lt_succ_iff_lt_or_eq.mp hq1 with hq1 | hq1
            · exact hy q hq1 hb
            · subst hq1
              by_contra hn
              exact hx ⟨hb, hn⟩
          · rw [if_neg hy, if_neg]
            intro h
            exact hy (fun q hq hb => h q (by omega) hb)
      · rw [d17, Nat.add_mul, Nat.one_mul]; omega
      · rw [d17, d18]
        have : Qb - c.nreg 17 = (Qb - (c.nreg 17 + 1)) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
        by_cases hb : 0 < BV (c.nreg 17)
        · rw [if_pos hb] at hk1 ⊢
          have : K - c.nreg 18 = (K - (c.nreg 18 + 1)) + 1 := by omega
          rw [this, Nat.mul_add, Nat.mul_one]; omega
        · rw [if_neg hb] at hk1 ⊢; omega) hI0
  obtain ⟨hPS', hq', h18', h18K', h16', h19', h29', h15a', h15b'⟩ := hI'
  rw [hPS'.r13] at hexit
  have hmul : c'.nreg 17 * Mo ≤ Qb * Mo := Nat.mul_le_mul_right Mo hq'
  refine ⟨c', k, ex, ?_, hPS', h16', hq', by omega, h19', h29', h15a', by omega⟩
  rw [h17, h18, Nat.sub_zero, Nat.sub_zero] at hk
  exact hk

end loops

end Single

end ClarFries
