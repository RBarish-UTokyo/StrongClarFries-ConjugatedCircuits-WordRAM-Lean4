module

public import ClarFries.Decide.SingleBip

/-!
# The Pfaffian decision as one program: the machine part

The single program of the Pfaffian decision, for any six word programs `po` (orientation),
`pr` (ray), `psg`, `pb`, `pdm` (the determinant chain) and `pip` (primality), run through the
interpreter, on inputs `R0 ++ [d] ++ DN ++ Sg`: `R0` the input of `po`, `d` the number of
defects, `DN` the numbers of the defect faces, `Sg` the template of the input of the chain
(prime `0`, zero bits and counts). The program prints the orientation `A` of `po` once; then, for
the candidates `q = 0, 1, 2, …` until `2 m + 3` primes are found (`m = Sg[2]`), it runs `pip` on
`[q]`, and for each prime `q` it runs the chain on `setSg Sg A [] q` (value `v₁`) and, for each
defect `j`, `pr` on `R0 ++ [DN[j]]` (counts `C`) and the chain on `setSg Sg A C q` (value `v₂`);
it prints `[1]` iff some `v₁` is nonzero and every `v₂` equals its `v₁`.

Registers: `r0 = 0`, `r1 = 1`, `r2 = 2`, `r3 = R0[0]`, `r4 = S = R0[1]`, `r5 = |R0|`, `r6 = d`,
`r7 = |R0| + 1`, `r8 = |R0| + 1 + d`, `r9` the word bound of the interpreted runs, `r10 = Sg[0]`,
`r11 = m`, `r12 = |Sg|`, `r13 = 2 m + 3`, `r15` the first free address, `r16` the address of `A`,
`r17 = q`, `r18` the number of primes found, `r19` and `r29` the two flags, `r30 = v₁`,
`r31 = j`, `r32` the value of a chain, `r33` the answer of `pip`, `r34 = 4 + 4 m`,
`r35 = 4 + 4 m + S`, `r37` the address of `C`, `r38 = 1` when the chain reads `C`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ClarFries

namespace Single

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs WordRAM.Machine.Copy

/-! ### Lists -/

/-- The template `Sg` with the prime `p` (word `1`), the bits `A` (from word `4 + 4 Sg[2]`) and the
counts `C` (from word `4 + 4 Sg[2] + Sg[3]`). -/
def setSg (Sg A C : List ℕ) (p : ℕ) : List ℕ :=
  List.ofFn (n := Sg.length) fun i =>
    if (i : ℕ) = 1 then p
    else if 4 + 4 * Sg.getD 2 0 ≤ (i : ℕ) ∧ (i : ℕ) < 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 then
      A.getD ((i : ℕ) - (4 + 4 * Sg.getD 2 0)) 0
    else if 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 ≤ (i : ℕ) then
      C.getD ((i : ℕ) - (4 + 4 * Sg.getD 2 0 + Sg.getD 3 0)) 0
    else Sg.getD i 0

theorem length_setSg (Sg A C : List ℕ) (p : ℕ) : (setSg Sg A C p).length = Sg.length := by
  simp [setSg]

theorem getD_setSg {Sg A C : List ℕ} {p i : ℕ} (hi : i < Sg.length) :
    (setSg Sg A C p).getD i 0 =
      if i = 1 then p
      else if 4 + 4 * Sg.getD 2 0 ≤ i ∧ i < 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 then
        A.getD (i - (4 + 4 * Sg.getD 2 0)) 0
      else if 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 ≤ i then
        C.getD (i - (4 + 4 * Sg.getD 2 0 + Sg.getD 3 0)) 0
      else Sg.getD i 0 := by
  simp [setSg, List.getD_eq_getElem?_getD, hi]

/-! ### The chain -/

/-- Write `setSg Sg A C q` at `r15` (`C` read from `r37` if `r38 ≠ 0`, zeros otherwise), run
`psg`, `pb`, `pdm` (loaded at `cS`, `cB`, `cD`); the printed word in `r32`, the first free address
in `r15`. -/
def chainS (cS LS cB LB cD LD : ℕ) : Stmt :=
  .seq (block [.copyN 20 8, .copyN 21 15, .copyN 22 12]) <| .seq copyIn <|
  .seq (block [.addN 36 15 1, .storeN 36 17, .copyN 20 16, .addN 21 15 34, .copyN 22 4]) <|
  .seq copyMem <|
  .seq (.ifLtN 0 38 (.seq (block [.copyN 20 37, .addN 21 15 35, .copyN 22 4]) copyMem) .skip) <|
  .seq (block [.copyN 103 15, .copyN 104 12]) <| .seq (callAt cS LS) <|
  .seq (block [.copyN 103 28, .subN 104 105 28]) <| .seq (callAt cB LB) <|
  .seq (block [.copyN 103 28, .subN 104 105 28]) <| .seq (callAt cD LD) <|
  block [.loadN 32 28, .addN 15 28 1]

theorem wordOnly_chainS (cS LS cB LB cD LD : ℕ) : (chainS cS LS cB LB cD LD).wordOnly = true := by
  simp [chainS, Stmt.wordOnly, block, Instr.isReal, wordOnly_callAt, wordOnly_copyIn,
    wordOnly_copyMem, copyIn, copyMem]

section chain
variable {P : Input} {W' : ℕ}

set_option maxHeartbeats 4000000 in
theorem chainS_exec {psg pb pdm : Program} {Sg A C s b : List ℕ} {v Ts Tb Td cS LS cB LB cD LD : ℕ}
    {e : Config} (hpS : psg.IsWord) (hpB : pb.IsWord) (hpD : pdm.IsWord)
    (hSg : ∀ i < Sg.length, P.data.getD (e.nreg 8 + i) 0 = Sg.getD i 0)
    (hSgl : Sg.length = 4 + 4 * Sg.getD 2 0 + 2 * Sg.getD 3 0)
    (hSg0 : ∀ i, 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0 ≤ i → i < Sg.length → Sg.getD i 0 = 0)
    (rS : RunsWithin psg ⟨setSg Sg A C (e.nreg 17), fun _ => 0⟩ (e.nreg 9) Ts s)
    (rB : RunsWithin pb ⟨s, fun _ => 0⟩ (e.nreg 9) Tb b)
    (rD : RunsWithin pdm ⟨b, fun _ => 0⟩ (e.nreg 9) Td [v])
    (hLS : Interp.progLit psg ≤ LS) (hLB : Interp.progLit pb ≤ LB)
    (hLD : Interp.progLit pdm ≤ LD)
    (hw : WordsBounded W' e) (h0 : e.nreg 0 = 0) (h1 : e.nreg 1 = 1)
    (h4 : e.nreg 4 = Sg.getD 3 0) (h12 : e.nreg 12 = Sg.length)
    (h34 : e.nreg 34 = 4 + 4 * Sg.getD 2 0) (h35 : e.nreg 35 = 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0)
    (hA : ∀ i < Sg.getD 3 0, e.nmem (e.nreg 16 + i) = A.getD i 0)
    (hAR : e.nreg 16 + Sg.getD 3 0 ≤ e.nreg 15)
    (hC : (e.nreg 38 = 0 ∧ C = []) ∨ (0 < e.nreg 38 ∧
      (∀ i < Sg.getD 3 0, e.nmem (e.nreg 37 + i) = C.getD i 0) ∧
      e.nreg 37 + Sg.getD 3 0 ≤ e.nreg 15))
    (hfresh : ∀ x, e.nreg 15 ≤ x → e.nmem x = 0)
    (hcS : ∀ i < 4 * psg.length, e.nmem (cS + i) = (Interp.progWords psg).getD i 0)
    (hcB : ∀ i < 4 * pb.length, e.nmem (cB + i) = (Interp.progWords pb).getD i 0)
    (hcD : ∀ i < 4 * pdm.length, e.nmem (cD + i) = (Interp.progWords pdm).getD i 0)
    (hcSR : cS + 4 * psg.length ≤ e.nreg 15) (hcBR : cB + 4 * pb.length ≤ e.nreg 15)
    (hcDR : cD + 4 * pdm.length ≤ e.nreg 15)
    (hinW : ∀ i, P.data.getD i 0 ≤ W') (hin8 : e.nreg 8 + Sg.length ≤ W')
    (hbig : e.nreg 15 + Sg.length + LS + LB + LD + 6 * e.nreg 9 + Ts + Tb + Td + 20 ≤ W')
    (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (chainS cS LS cB LB cD LD) e e' k ∧
      k ≤ 7 * Sg.length + 14 * Sg.getD 3 0 + 60 * (Ts + Tb + Td) + 200 ∧
      e'.nreg 32 = v ∧ e.nreg 15 < e'.nreg 15 ∧
      e'.nreg 15 + Td ≤ e.nreg 15 + Sg.length + LS + LB + LD + 6 * e.nreg 9 + Ts + Tb + Td + 20 ∧
      (∀ x, e'.nreg 15 ≤ x → e'.nmem x = 0) ∧
      (∀ x < e.nreg 15, e'.nmem x = e.nmem x) ∧
      (∀ r, r < 100 → r ≠ 15 → (r < 20 ∨ 28 < r) → r ≠ 32 → r ≠ 36 → e'.nreg r = e.nreg r) ∧
      e'.output = e.output := by
  set R := e.nreg 15 with hR
  set S := Sg.getD 3 0 with hS
  set m := Sg.getD 2 0 with hm
  set Ls := Sg.length with hLs
  set Wc := e.nreg 9 with hWc
  -- 1: the template
  obtain ⟨e1, k1, ex1, hk1, a20, a21, a22, hr1, hm1, ho1⟩ :
      ∃ e1 k1, Exec P W' (block [.copyN 20 8, .copyN 21 15, .copyN 22 12]) e e1 k1 ∧ k1 = 3 ∧
        e1.nreg 20 = e.nreg 8 ∧ e1.nreg 21 = R ∧ e1.nreg 22 = Ls ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → e1.nreg r = e.nreg r) ∧ e1.nmem = e.nmem ∧
        e1.output = e.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rfl
    · exact h12
    · intro r q1 q2 q3; simp [upd_apply, q1, q2, q3]
  have hw1 := ex1.wb_right
  obtain ⟨e2, k2, ex2, hk2, hm2, hf2, hr2, ho2⟩ := copyIn_exec (P := P) (W := W') hw1
    (by rw [hr1 0 (by omega) (by omega) (by omega)]; exact h0)
    (by rw [hr1 1 (by omega) (by omega) (by omega)]; exact h1)
    (by rw [a20, a22]; omega) (by rw [a21, a22]; omega) (fun i _ => hinW _)
  simp only [a20, a21, a22] at hm2 hf2 hk2
  have hw2 := ex2.wb_right
  have hr12 : ∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      e2.nreg r = e.nreg r := fun r q1 q2 q3 q4 q5 q6 q7 => by
    rw [hr2 r q4 q5 q6 q7, hr1 r q1 q2 q3]
  -- 2: the prime and the bits
  obtain ⟨e3, k3, ex3, hk3, b20, b21, b22, hr3, hm3, ho3⟩ :
      ∃ e3 k3, Exec P W' (block [.addN 36 15 1, .storeN 36 17, .copyN 20 16, .addN 21 15 34,
        .copyN 22 4]) e2 e3 k3 ∧ k3 = 5 ∧
        e3.nreg 20 = e.nreg 16 ∧ e3.nreg 21 = R + (4 + 4 * m) ∧ e3.nreg 22 = S ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 36 → e3.nreg r = e2.nreg r) ∧
        e3.nmem = upd e2.nmem (R + 1) (e.nreg 17) ∧ e3.output = e2.output := by
    have q1 := hr12 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q4 := hr12 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q15 := hr12 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have q16 := hr12 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have q17 := hr12 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have q34 := hr12 34 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    exec_block
    all_goals first
      | (config_simp; (try simp only [q1, q4, q15, q16, q17, q34, h1, h4, h34]); omega)
      | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> config_simp <;>
      (try simp only [q1, q4, q15, q16, q17, q34, h1, h4, h34]) <;> (try rfl)
    · intro r p1 p2 p3 p4; simp [upd_apply, p1, p2, p3, p4]
  have hw3 := ex3.wb_right
  obtain ⟨e4, k4, ex4, hk4, hm4, hf4, hr4, ho4⟩ := copyMem_exec (P := P) (W := W') hw3
    (by rw [hr3 0 (by omega) (by omega) (by omega) (by omega),
          hr12 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h0])
    (by rw [hr3 1 (by omega) (by omega) (by omega) (by omega),
          hr12 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1])
    (by rw [b20, b22]; omega) (by rw [b21, b22]; omega) (by rw [b20, b21, b22]; omega)
  simp only [b20, b21, b22] at hm4 hf4 hk4
  have hw4 := ex4.wb_right
  have hr14 : ∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 → r ≠ 36 →
      e4.nreg r = e.nreg r := fun r q1 q2 q3 q4 q5 q6 q7 q8 => by
    rw [hr4 r q4 q5 q6 q7, hr3 r q1 q2 q3 q8, hr12 r q1 q2 q3 q4 q5 q6 q7]
  -- 3: the counts
  obtain ⟨e5, k5, ex5, hk5, hc5, hf5, hr5, ho5⟩ :
      ∃ e5 k5, Exec P W' (.ifLtN 0 38 (.seq (block [.copyN 20 37, .addN 21 15 35, .copyN 22 4])
        copyMem) .skip) e4 e5 k5 ∧ k5 ≤ 7 * S + 10 ∧
        (∀ i < S, e5.nmem (R + (4 + 4 * m + S) + i) = C.getD i 0) ∧
        (∀ x, (x < R + (4 + 4 * m + S) ∨ R + (4 + 4 * m + S) + S ≤ x) → e5.nmem x = e4.nmem x) ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
          e5.nreg r = e4.nreg r) ∧ e5.output = e4.output := by
    have q0 := hr14 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have q38 := hr14 38 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rcases hC with ⟨hf0, rfl⟩ | ⟨hfp, hCm, hCR⟩
    · refine spec_ifLtN_false (by rw [q0, q38, h0, hf0]; omega) (spec_skip hw4 ?_)
      refine ⟨by omega, fun i hi => ?_, fun x _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, rfl⟩
      have hidx : 4 + 4 * m + S + i < Ls := by rw [hSgl]; omega
      rw [hf4 _ (by omega), hm3, upd_apply, Interp.ite_neg' (by omega),
        show R + (4 + 4 * m + S) + i = R + (4 + 4 * m + S + i) by omega, hm2 _ hidx,
        hSg _ hidx, hSg0 _ (by omega) hidx]
      simp
    · refine spec_ifLtN_true (by rw [q0, q38, h0]; exact hfp) (spec_seq ?_)
      have q4 := hr14 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have q15 := hr14 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have q35 := hr14 35 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have q37 := hr14 37 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have q1 := hr14 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      exec_block
      all_goals first
        | (config_simp; (try simp only [q4, q15, q35, q37, h4, h35]); omega)
        | skip
      obtain ⟨f, kf, xf, hkf, fm, ff, fr, fo⟩ := copyMem_exec (P := P) (W := W') ‹_›
        (by config_simp; rw [q0, h0]) (by config_simp; rw [q1, h1])
        (by config_simp; rw [q37, q4, h4]; omega)
        (by config_simp; rw [q15, q35, q4, h35, h4]; omega)
        (by config_simp; rw [q37, q15, q35, q4, h35, h4]; omega)
      config_simp at fm; config_simp at ff; config_simp at fr; config_simp at hkf
      simp only [q37, q15, q35, q4, h35, h4] at fm ff hkf
      refine ⟨f, kf, xf, by omega, fun i hi => ?_, fun x hx => ff x (by omega),
        fun r p1 p2 p3 p4 p5 p6 p7 => ?_, fo⟩
      · rw [fm i hi]; config_simp
        rw [hf4 _ (by omega), hm3, upd_apply, Interp.ite_neg' (by omega), hf2 _ (by omega), hm1]
        exact hCm i hi
      · rw [fr r p4 p5 p6 p7]; config_simp; simp [upd_apply, p1, p2, p3]
  have hw5 := ex5.wb_right
  -- the input of the chain
  have hsg : ∀ i, e5.nmem (R + i) = (setSg Sg A C (e.nreg 17)).getD i 0 := by
    intro i
    by_cases hi : i < Ls
    · rw [getD_setSg hi]
      split_ifs with q1 q2 q3
      · subst q1
        rw [hf5 _ (by omega), hf4 _ (by omega), hm3, upd_apply, if_pos rfl]
      · rw [hf5 _ (by omega), show R + i = R + (4 + 4 * m) + (i - (4 + 4 * m)) by omega,
          hm4 _ (by omega), hm3, upd_apply, Interp.ite_neg' (by omega), hf2 _ (by omega), hm1,
          hA _ (by omega)]
      · rw [show R + i = R + (4 + 4 * m + S) + (i - (4 + 4 * m + S)) by omega, hc5 _ (by omega)]
      · rw [hf5 _ (by omega), hf4 _ (by omega), hm3, upd_apply, Interp.ite_neg' (by omega),
          hm2 i hi, hSg i hi]
    · rw [hf5 _ (by omega), hf4 _ (by omega), hm3, upd_apply, Interp.ite_neg' (by omega),
        hf2 _ (by omega), hm1, hfresh _ (by omega),
        List.getD_eq_default _ _ (by rw [length_setSg]; omega)]
  have hlow5 : ∀ x < R, e5.nmem x = e.nmem x := fun x hx => by
    rw [hf5 _ (by omega), hf4 _ (by omega), hm3, upd_apply, Interp.ite_neg' (by omega),
      hf2 _ (by omega), hm1]
  have hr15 : ∀ r, r < 100 → (r < 20 ∨ 28 < r) → r ≠ 36 → e5.nreg r = e.nreg r := by
    intro r h q1 q2
    rw [hr5 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hr14 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) q2]
  have g1 : e5.nreg 1 = 1 := (hr15 1 (by omega) (by omega) (by omega)).trans h1
  have g9 : e5.nreg 9 = Wc := hr15 9 (by omega) (by omega) (by omega)
  have g12 : e5.nreg 12 = Ls := (hr15 12 (by omega) (by omega) (by omega)).trans h12
  have g15 : e5.nreg 15 = R := hr15 15 (by omega) (by omega) (by omega)
  have hls := length_setSg Sg A C (e.nreg 17)
  -- 4: the three runs
  obtain ⟨e6, k6, ex6, hk6, c103, c104, cr6, cm6, co6⟩ :
      ∃ e6 k6, Exec P W' (block [.copyN 103 15, .copyN 104 12]) e5 e6 k6 ∧ k6 = 2 ∧
        e6.nreg 103 = R ∧ e6.nreg 104 = (setSg Sg A C (e.nreg 17)).length ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e6.nreg r = e5.nreg r) ∧ e6.nmem = e5.nmem ∧
        e6.output = e5.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · exact g15
    · rw [g12, hls]
    · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw6 := ex6.wb_right
  obtain ⟨e7, k7, ex7, hk7, hlt7, f28, f105, fout, fz, flow7, fr7, fo7⟩ :=
    callAt_exec (P := P) (W' := W') (e := e6) (cb := cS) (L := LS) hpS
      (by rw [cr6 9 (by omega) (by omega), g9]; exact rS) hLS hw6
      (by rw [cr6 1 (by omega) (by omega), g1]) c104
      (fun i hi => by rw [cm6, hlow5 _ (by omega)]; exact hcS i hi)
      (fun i => by rw [cm6, c103]; exact hsg i)
      (fun x hx => by
        rw [cm6]; rw [c103, hls] at hx
        rw [show x = R + (x - R) by omega, hsg, List.getD_eq_default _ _ (by omega)])
      (by rw [c103]; omega)
      (by rw [c103, cr6 9 (by omega) (by omega), g9, hls]; omega) k16
  rw [c103, cr6 9 (by omega) (by omega), g9, hls] at f28 flow7
  have hw7 := ex7.wb_right
  obtain ⟨e8, k8, ex8, hk8, d103, d104, dr8, dm8, do8⟩ :
      ∃ e8 k8, Exec P W' (block [.copyN 103 28, .subN 104 105 28]) e7 e8 k8 ∧ k8 = 2 ∧
        e8.nreg 103 = e7.nreg 28 ∧ e8.nreg 104 = s.length ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e8.nreg r = e7.nreg r) ∧ e8.nmem = e7.nmem ∧
        e8.output = e7.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rw [f105]; omega
    · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw8 := ex8.wb_right
  have g9a : e8.nreg 9 = Wc := by
    rw [dr8 9 (by omega) (by omega), fr7 9 (by omega), cr6 9 (by omega) (by omega), g9]
  have g1a : e8.nreg 1 = 1 := by
    rw [dr8 1 (by omega) (by omega), fr7 1 (by omega), cr6 1 (by omega) (by omega), g1]
  obtain ⟨e9, k9, ex9, hk9, hlt9, h28, h105, hout, hz, hlow9, hr9, ho9⟩ :=
    callAt_exec (P := P) (W' := W') (e := e8) (cb := cB) (L := LB) hpB
      (by rw [g9a]; exact rB) hLB hw8 g1a d104
      (fun i hi => by rw [dm8, flow7 _ (by omega), cm6, hlow5 _ (by omega)]; exact hcB i hi)
      (fun i => by rw [dm8, d103]; exact fout i)
      (fun x hx => by rw [dm8]; rw [d103] at hx; exact fz x hx)
      (by rw [d103, f28]; omega)
      (by rw [d103, f28, g9a]; omega) k16
  rw [d103, f28, g9a] at h28 hlow9
  have hw9 := ex9.wb_right
  obtain ⟨e10, k10, ex10, hk10, i103, i104, ir10, im10, io10⟩ :
      ∃ e10 k10, Exec P W' (block [.copyN 103 28, .subN 104 105 28]) e9 e10 k10 ∧ k10 = 2 ∧
        e10.nreg 103 = e9.nreg 28 ∧ e10.nreg 104 = b.length ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e10.nreg r = e9.nreg r) ∧ e10.nmem = e9.nmem ∧
        e10.output = e9.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rw [h105]; omega
    · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw10 := ex10.wb_right
  have g9b : e10.nreg 9 = Wc := by rw [ir10 9 (by omega) (by omega), hr9 9 (by omega), g9a]
  have g1b : e10.nreg 1 = 1 := by rw [ir10 1 (by omega) (by omega), hr9 1 (by omega), g1a]
  obtain ⟨e11, k11, ex11, hk11, hlt11, j28, j105, jout, jz, jlow, jr11, jo11⟩ :=
    callAt_exec (P := P) (W' := W') (e := e10) (cb := cD) (L := LD) hpD
      (by rw [g9b]; exact rD) hLD hw10 g1b i104
      (fun i hi => by
        rw [im10, hlow9 _ (by omega), dm8, flow7 _ (by omega), cm6, hlow5 _ (by omega)]
        exact hcD i hi)
      (fun i => by rw [im10, i103]; exact hout i)
      (fun x hx => by rw [im10]; rw [i103] at hx; exact hz x hx)
      (by rw [i103, h28]; omega)
      (by rw [i103, h28, g9b]; omega) k16
  rw [i103, h28, g9b] at j28 jlow
  have hw11 := ex11.wb_right
  have g1c : e11.nreg 1 = 1 := by rw [jr11 1 (by omega), g1b]
  obtain ⟨e12, k12, ex12, hk12, l32, l15, lr12, lm12, lo12⟩ :
      ∃ e12 k12, Exec P W' (block [.loadN 32 28, .addN 15 28 1]) e11 e12 k12 ∧ k12 = 2 ∧
        e12.nreg 32 = v ∧ e12.nreg 15 = e11.nreg 28 + 1 ∧
        (∀ r, r ≠ 15 → r ≠ 32 → e12.nreg r = e11.nreg r) ∧ e12.nmem = e11.nmem ∧
        e12.output = e11.output := by
    exec_block
    · config_simp; rw [g1c]; omega
    · refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · have := jout 0; simpa using this
      · rw [g1c]
      · intro r q1 q2; simp [upd_apply, q1, q2]
  refine ⟨e12, _, .seq ex1 (.seq ex2 (.seq ex3 (.seq ex4 (.seq ex5 (.seq ex6 (.seq ex7
    (.seq ex8 (.seq ex9 (.seq ex10 (.seq ex11 ex12)))))))))), ?_, l32, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hlt7; have := hlt9; omega
  · rw [l15, j28]; omega
  · rw [l15, j28]; omega
  · intro x hx; rw [lm12]; rw [l15] at hx; exact jz x (by simp; omega)
  · intro x hx
    rw [lm12, jlow x (by omega), im10, hlow9 x (by omega), dm8, flow7 x (by omega), cm6,
      hlow5 x hx]
  · intro r h q1 q2 q3 q4
    rw [lr12 r q1 q3, jr11 r (by omega), ir10 r (by omega) (by omega), hr9 r (by omega),
      dr8 r (by omega) (by omega), fr7 r (by omega), cr6 r (by omega) (by omega),
      hr15 r h q2 q4]
  · rw [lo12, jo11, io10, ho9, do8, fo7, co6, ho5, ho4, ho3, ho2, ho1]

end chain

/-- Run `pip` on `[r17]`; the answer in `r33`. -/
def testS (cI LI : ℕ) : Stmt :=
  .seq (block [.storeN 15 17, .copyN 103 15, .copyN 104 1]) <| .seq (callAt cI LI) <|
  block [.loadN 33 28, .addN 15 28 1]

/-- Write `R0 ++ [DN[r31]]` at `r15` and run `pr`; the address of what it prints in `r37`, the
first free address after it in `r15`. -/
def rayS (cR LR : ℕ) : Stmt :=
  .seq (block [.copyN 20 0, .copyN 21 15, .copyN 22 5]) <| .seq copyIn <|
  .seq (block [.addN 36 7 31, .readIn 36 36, .addN 20 15 5, .storeN 20 36, .copyN 103 15,
    .addN 104 5 1]) <| .seq (callAt cR LR) <|
  block [.copyN 37 28, .copyN 15 105]

theorem wordOnly_testS (cI LI : ℕ) : (testS cI LI).wordOnly = true := by
  simp [testS, Stmt.wordOnly, block, Instr.isReal, wordOnly_callAt]

theorem wordOnly_rayS (cR LR : ℕ) : (rayS cR LR).wordOnly = true := by
  simp [rayS, Stmt.wordOnly, block, Instr.isReal, wordOnly_callAt, wordOnly_copyIn, copyIn]

section steps
variable {P : Input} {W' : ℕ}

theorem testS_exec {pip : Program} {bv Tq cI LI : ℕ} {e : Config}
    (hpI : pip.IsWord) (rI : RunsWithin pip ⟨[e.nreg 17], fun _ => 0⟩ (e.nreg 9) Tq [bv])
    (hLI : Interp.progLit pip ≤ LI) (hw : WordsBounded W' e) (h1 : e.nreg 1 = 1)
    (hfresh : ∀ x, e.nreg 15 ≤ x → e.nmem x = 0)
    (hcI : ∀ i < 4 * pip.length, e.nmem (cI + i) = (Interp.progWords pip).getD i 0)
    (hcIR : cI + 4 * pip.length ≤ e.nreg 15)
    (hbig : e.nreg 15 + LI + 2 * e.nreg 9 + Tq + 10 ≤ W') (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (testS cI LI) e e' k ∧ k ≤ 60 * Tq + 50 ∧
      e'.nreg 33 = bv ∧ e.nreg 15 < e'.nreg 15 ∧
      e'.nreg 15 + Tq ≤ e.nreg 15 + LI + 2 * e.nreg 9 + Tq + 10 ∧
      (∀ x, e'.nreg 15 ≤ x → e'.nmem x = 0) ∧
      (∀ x < e.nreg 15, e'.nmem x = e.nmem x) ∧
      (∀ r, r < 100 → r ≠ 15 → r ≠ 27 → r ≠ 28 → r ≠ 33 → e'.nreg r = e.nreg r) ∧
      e'.output = e.output := by
  set R := e.nreg 15 with hR
  obtain ⟨e1, k1, ex1, hk1, a103, a104, hr1, hm1, ho1⟩ :
      ∃ e1 k1, Exec P W' (block [.storeN 15 17, .copyN 103 15, .copyN 104 1]) e e1 k1 ∧
        k1 = 3 ∧ e1.nreg 103 = R ∧ e1.nreg 104 = [e.nreg 17].length ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e1.nreg r = e.nreg r) ∧
        e1.nmem = upd e.nmem R (e.nreg 17) ∧ e1.output = e.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩ <;> config_simp
    · rfl
    · rw [h1]; rfl
    · intro r q1 q2; simp [upd_apply, q1, q2]
    · rfl
  have hw1 := ex1.wb_right
  obtain ⟨e2, k2, ex2, hk2, hlt2, f28, f105, fout, fz, flow, fr2, fo2⟩ :=
    callAt_exec (P := P) (W' := W') (e := e1) (cb := cI) (L := LI) hpI
      (by rw [hr1 9 (by omega) (by omega)]; exact rI) hLI hw1
      (by rw [hr1 1 (by omega) (by omega), h1]) a104
      (fun i hi => by rw [hm1, upd_apply, Interp.ite_neg' (by omega)]; exact hcI i hi)
      (fun i => by
        rw [hm1, a103, upd_apply]
        rcases i with _ | i
        · simp
        · rw [Interp.ite_neg' (by omega), hfresh _ (by omega)]; simp)
      (fun x hx => by
        rw [hm1, upd_apply, Interp.ite_neg' (by rw [a103] at hx; simp at hx; omega)]
        rw [a103] at hx; simp at hx; exact hfresh x (by omega))
      (by rw [a103]; omega)
      (by rw [a103, hr1 9 (by omega) (by omega)]; simp; omega) k16
  rw [a103, hr1 9 (by omega) (by omega)] at f28 flow
  simp only [List.length_singleton] at f28 flow
  have hw2 := ex2.wb_right
  obtain ⟨e3, k3, ex3, hk3, b33, b15, hr3, hm3, ho3⟩ :
      ∃ e3 k3, Exec P W' (block [.loadN 33 28, .addN 15 28 1]) e2 e3 k3 ∧ k3 = 2 ∧
        e3.nreg 33 = bv ∧ e3.nreg 15 = e2.nreg 28 + 1 ∧
        (∀ r, r ≠ 15 → r ≠ 33 → e3.nreg r = e2.nreg r) ∧ e3.nmem = e2.nmem ∧
        e3.output = e2.output := by
    have g1 : e2.nreg 1 = 1 := by rw [fr2 1 (by omega), hr1 1 (by omega) (by omega), h1]
    exec_block
    · config_simp; rw [g1]; omega
    · refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · have := fout 0; simpa using this
      · rw [g1]
      · intro r q1 q2; simp [upd_apply, q1, q2]
  refine ⟨e3, _, .seq ex1 (.seq ex2 ex3), by omega, b33, by rw [b15, f28]; omega,
    by rw [b15, f28]; omega, fun x hx => ?_, fun x hx => ?_, fun r h q1 q2 q3 q4 => ?_, ?_⟩
  · rw [hm3]; rw [b15] at hx; exact fz x (by simp; omega)
  · rw [hm3, flow x (by omega), hm1, upd_apply, Interp.ite_neg' (by omega)]
  · rw [hr3 r q1 q4, fr2 r (by omega), hr1 r (by omega) (by omega)]
  · rw [ho3, fo2, ho1]

theorem rayS_exec {pr : Program} {R0 Rj : List ℕ} {dn Tr cR LR : ℕ} {e : Config}
    (hpR : pr.IsWord) (hR0 : ∀ i < R0.length, P.data.getD i 0 = R0.getD i 0)
    (hdn : P.data.getD (e.nreg 7 + e.nreg 31) 0 = dn)
    (rR : RunsWithin pr ⟨R0 ++ [dn], fun _ => 0⟩ (e.nreg 9) Tr Rj)
    (hLR : Interp.progLit pr ≤ LR) (hw : WordsBounded W' e) (h0 : e.nreg 0 = 0)
    (h1 : e.nreg 1 = 1) (h5 : e.nreg 5 = R0.length)
    (hfresh : ∀ x, e.nreg 15 ≤ x → e.nmem x = 0)
    (hcR : ∀ i < 4 * pr.length, e.nmem (cR + i) = (Interp.progWords pr).getD i 0)
    (hcRR : cR + 4 * pr.length ≤ e.nreg 15)
    (hinW : ∀ i, P.data.getD i 0 ≤ W') (hidx : e.nreg 7 + e.nreg 31 ≤ W')
    (hbig : e.nreg 15 + 2 * R0.length + LR + 2 * e.nreg 9 + Tr + 10 ≤ W') (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (rayS cR LR) e e' k ∧ k ≤ 7 * R0.length + 60 * Tr + 60 ∧
      Rj.length < Tr ∧ e.nreg 15 < e'.nreg 37 ∧ e'.nreg 15 = e'.nreg 37 + Rj.length ∧
      e'.nreg 15 ≤ e.nreg 15 + R0.length + LR + 2 * e.nreg 9 + Tr + 10 ∧
      (∀ i, e'.nmem (e'.nreg 37 + i) = Rj.getD i 0) ∧
      (∀ x, e'.nreg 15 ≤ x → e'.nmem x = 0) ∧
      (∀ x < e.nreg 15, e'.nmem x = e.nmem x) ∧
      (∀ r, r < 100 → r ≠ 15 → (r < 20 ∨ 28 < r) → r ≠ 36 → r ≠ 37 → e'.nreg r = e.nreg r) ∧
      e'.output = e.output := by
  set R := e.nreg 15 with hR
  set Lr := R0.length with hLr
  obtain ⟨e1, k1, ex1, hk1, a20, a21, a22, hr1, hm1, ho1⟩ :
      ∃ e1 k1, Exec P W' (block [.copyN 20 0, .copyN 21 15, .copyN 22 5]) e e1 k1 ∧ k1 = 3 ∧
        e1.nreg 20 = 0 ∧ e1.nreg 21 = R ∧ e1.nreg 22 = Lr ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → e1.nreg r = e.nreg r) ∧ e1.nmem = e.nmem ∧
        e1.output = e.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · exact h0
    · rfl
    · exact h5
    · intro r q1 q2 q3; simp [upd_apply, q1, q2, q3]
  have hw1 := ex1.wb_right
  obtain ⟨e2, k2, ex2, hk2, hm2, hf2, hr2, ho2⟩ := copyIn_exec (P := P) (W := W') hw1
    (by rw [hr1 0 (by omega) (by omega) (by omega)]; exact h0)
    (by rw [hr1 1 (by omega) (by omega) (by omega)]; exact h1)
    (by rw [a20, a22]; omega) (by rw [a21, a22]; omega) (fun i _ => hinW _)
  simp only [a20, a21, a22, Nat.zero_add] at hm2 hf2 hk2
  have hw2 := ex2.wb_right
  have hr12 : ∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 →
      e2.nreg r = e.nreg r := fun r q1 q2 q3 q4 q5 q6 q7 => by
    rw [hr2 r q4 q5 q6 q7, hr1 r q1 q2 q3]
  obtain ⟨e3, k3, ex3, hk3, b103, b104, hr3, hm3, ho3⟩ :
      ∃ e3 k3, Exec P W' (block [.addN 36 7 31, .readIn 36 36, .addN 20 15 5, .storeN 20 36,
        .copyN 103 15, .addN 104 5 1]) e2 e3 k3 ∧ k3 = 6 ∧
        e3.nreg 103 = R ∧ e3.nreg 104 = (R0 ++ [dn]).length ∧
        (∀ r, r ≠ 20 → r ≠ 36 → r ≠ 103 → r ≠ 104 → e3.nreg r = e2.nreg r) ∧
        e3.nmem = upd e2.nmem (R + Lr) dn ∧ e3.output = e2.output := by
    have q1 := hr12 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q5 := hr12 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q7 := hr12 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q15 := hr12 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have q31 := hr12 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hdnW : dn ≤ W' := hdn ▸ hinW _
    exec_block
    all_goals first
      | (config_simp; (try simp only [q1, q5, q7, q15, q31, h1, h5, hdn]); omega)
      | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩ <;> config_simp <;>
      (try simp only [q1, q5, q7, q15, q31, h1, h5, hdn]) <;> (try rfl)
    · simp [hLr]
    · intro r p1 p2 p3 p4; simp [upd_apply, p1, p2, p3, p4]
  have hw3 := ex3.wb_right
  have hin : ∀ i, e3.nmem (R + i) = (R0 ++ [dn]).getD i 0 := by
    intro i
    rw [hm3, upd_apply]
    by_cases hi : i < Lr
    · rw [Interp.ite_neg' (by omega), hm2 i hi, hR0 i hi, List.getD_append _ _ _ _ hi]
    · by_cases hi' : i = Lr
      · simp only [show R + i = R + Lr from by omega, ite_true]
        rw [List.getD_append_right _ _ _ _ (by omega), hi', hLr]
        simp
      · rw [Interp.ite_neg' (by omega), hf2 _ (by omega), hm1, hfresh _ (by omega),
          List.getD_eq_default _ _ (by simp; omega)]
  have hl := List.length_append (as := R0) (bs := [dn])
  simp only [List.length_singleton] at hl
  have g9 : e3.nreg 9 = e.nreg 9 := by
    rw [hr3 9 (by omega) (by omega) (by omega) (by omega),
      hr12 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have g1 : e3.nreg 1 = 1 := by
    rw [hr3 1 (by omega) (by omega) (by omega) (by omega),
      hr12 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1]
  obtain ⟨e4, k4, ex4, hk4, hlt4, f28, f105, fout, fz, flow, fr4, fo4⟩ :=
    callAt_exec (P := P) (W' := W') (e := e3) (cb := cR) (L := LR) hpR
      (by rw [g9]; exact rR) hLR hw3 g1 b104
      (fun i hi => by
        rw [hm3, upd_apply, Interp.ite_neg' (by omega), hf2 _ (by omega), hm1]; exact hcR i hi)
      (fun i => by rw [b103]; exact hin i)
      (fun x hx => by
        rw [b103, hl] at hx
        rw [show x = R + (x - R) by omega, hin, List.getD_eq_default _ _ (by rw [hl]; omega)])
      (by rw [b103]; omega)
      (by rw [b103, g9, hl]; omega) k16
  rw [b103, g9, hl] at f28 flow
  have hw4 := ex4.wb_right
  obtain ⟨e5, k5, ex5, hk5, c37, c15, cr5, cm5, co5⟩ :
      ∃ e5 k5, Exec P W' (block [.copyN 37 28, .copyN 15 105]) e4 e5 k5 ∧ k5 = 2 ∧
        e5.nreg 37 = e4.nreg 28 ∧ e5.nreg 15 = e4.nreg 28 + Rj.length ∧
        (∀ r, r ≠ 15 → r ≠ 37 → e5.nreg r = e4.nreg r) ∧ e5.nmem = e4.nmem ∧
        e5.output = e4.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · exact f105
    · intro r q1 q2; simp [upd_apply, q1, q2]
  refine ⟨e5, _, .seq ex1 (.seq ex2 (.seq ex3 (.seq ex4 ex5))), by omega, hlt4,
    by rw [c37, f28]; omega, by rw [c15, c37], by rw [c15, f28]; omega, fun i => ?_,
    fun x hx => ?_, fun x hx => ?_, fun r h q1 q2 q3 q4 => ?_, ?_⟩
  · rw [cm5, c37]; exact fout i
  · rw [cm5]; rw [c15] at hx; exact fz x hx
  · rw [cm5, flow x (by omega), hm3, upd_apply, Interp.ite_neg' (by omega), hf2 x (by omega),
      hm1]
  · rw [cr5 r q1 q4, fr4 r (by omega), hr3 r (by omega) q3 (by omega) (by omega),
      hr12 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · rw [co5, fo4, ho3, ho2, ho1]

end steps

/-! ### The loops -/

/-- One defect: its ray, its chain, and the comparison with `v₁` (`r30`). -/
def innerBody (cR LR cS LS cB LB cD LD : ℕ) : Stmt :=
  .seq (rayS cR LR) <| .seq (block [.constN 38 1]) <| .seq (chainS cS LS cB LB cD LD) <|
  .seq (.ifLtN 30 32 (block [.copyN 29 0]) (.ifLtN 32 30 (block [.copyN 29 0]) .skip))
    (block [.addN 31 31 1])

/-- One prime: its chain without counts, the flag `r19`, and the defects. -/
def primeWork (cR LR cS LS cB LB cD LD : ℕ) : Stmt :=
  .seq (block [.constN 38 0]) <| .seq (chainS cS LS cB LB cD LD) <|
  .seq (block [.copyN 30 32]) <| .seq (.ifLtN 0 30 (block [.copyN 19 1]) .skip) <|
  .seq (block [.copyN 31 0]) <|
  .seq (.whileLtN 31 6 (innerBody cR LR cS LS cB LB cD LD)) (block [.addN 18 18 1])

/-- One candidate. -/
def outerBody (cR LR cS LS cB LB cD LD cI LI : ℕ) : Stmt :=
  .seq (testS cI LI) <|
  .seq (.ifLtN 33 1 .skip (primeWork cR LR cS LS cB LB cD LD)) (block [.addN 17 17 1])

theorem wordOnly_outerBody (cR LR cS LS cB LB cD LD cI LI : ℕ) :
    (outerBody cR LR cS LS cB LB cD LD cI LI).wordOnly = true := by
  simp [outerBody, primeWork, innerBody, Stmt.wordOnly, block, Instr.isReal, wordOnly_testS,
    wordOnly_rayS, wordOnly_chainS]

section loops
variable {P : Input} {W' : ℕ}

/-- What every step keeps: the constants, the code of the five programs run in the loops, the
orientation `A` (all below `B0`), fresh memory from `r15` on, and an empty output. -/
structure PS (pr psg pb pdm pip : Program) (cR cS cB cD cI : ℕ) (R0 Sg A DN : List ℕ)
    (Ws B0 Kc : ℕ) (e : Config) : Prop where
  wb : WordsBounded W' e
  r0 : e.nreg 0 = 0
  r1 : e.nreg 1 = 1
  r4 : e.nreg 4 = Sg.getD 3 0
  r5 : e.nreg 5 = R0.length
  r6 : e.nreg 6 = DN.length
  r7 : e.nreg 7 = R0.length + 1
  r8 : e.nreg 8 = R0.length + 1 + DN.length
  r9 : e.nreg 9 = Ws
  r12 : e.nreg 12 = Sg.length
  r13 : e.nreg 13 = Kc
  r34 : e.nreg 34 = 4 + 4 * Sg.getD 2 0
  r35 : e.nreg 35 = 4 + 4 * Sg.getD 2 0 + Sg.getD 3 0
  base : B0 ≤ e.nreg 15
  cr : (∀ i < 4 * pr.length, e.nmem (cR + i) = (Interp.progWords pr).getD i 0) ∧
    cR + 4 * pr.length ≤ B0
  cs : (∀ i < 4 * psg.length, e.nmem (cS + i) = (Interp.progWords psg).getD i 0) ∧
    cS + 4 * psg.length ≤ B0
  cb : (∀ i < 4 * pb.length, e.nmem (cB + i) = (Interp.progWords pb).getD i 0) ∧
    cB + 4 * pb.length ≤ B0
  cd : (∀ i < 4 * pdm.length, e.nmem (cD + i) = (Interp.progWords pdm).getD i 0) ∧
    cD + 4 * pdm.length ≤ B0
  ci : (∀ i < 4 * pip.length, e.nmem (cI + i) = (Interp.progWords pip).getD i 0) ∧
    cI + 4 * pip.length ≤ B0
  a : (∀ i < Sg.getD 3 0, e.nmem (e.nreg 16 + i) = A.getD i 0) ∧ e.nreg 16 + Sg.getD 3 0 ≤ B0
  fresh : ∀ x, e.nreg 15 ≤ x → e.nmem x = 0
  out : e.output = []

/-- The registers that the steps of the loops may change. -/
def Scratch (r : ℕ) : Prop :=
  r = 15 ∨ (20 ≤ r ∧ r ≤ 33) ∨ r = 36 ∨ r = 37 ∨ r = 38 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ 100 ≤ r

theorem PS.of_frame {pr psg pb pdm pip : Program} {cR cS cB cD cI : ℕ} {R0 Sg A DN : List ℕ}
    {Ws B0 Kc : ℕ} {e e' : Config}
    (h : PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e)
    (hw : WordsBounded W' e') (hr : ∀ r, r < 100 → ¬ Scratch r → e'.nreg r = e.nreg r)
    (h16 : e'.nreg 16 = e.nreg 16) (hle : e.nreg 15 ≤ e'.nreg 15)
    (hlow : ∀ x < e.nreg 15, e'.nmem x = e.nmem x) (hz : ∀ x, e'.nreg 15 ≤ x → e'.nmem x = 0)
    (ho : e'.output = e.output) :
    PS (W' := W') pr psg pb pdm pip cR cS cB cD cI R0 Sg A DN Ws B0 Kc e' := by
  have g : ∀ r, r < 100 → ¬ Scratch r → e'.nreg r = e.nreg r := hr
  have hb := h.base
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hz,
    by rw [ho]; exact h.out⟩
  · rw [g 0 (by omega) (by unfold Scratch; omega)]; exact h.r0
  · rw [g 1 (by omega) (by unfold Scratch; omega)]; exact h.r1
  · rw [g 4 (by omega) (by unfold Scratch; omega)]; exact h.r4
  · rw [g 5 (by omega) (by unfold Scratch; omega)]; exact h.r5
  · rw [g 6 (by omega) (by unfold Scratch; omega)]; exact h.r6
  · rw [g 7 (by omega) (by unfold Scratch; omega)]; exact h.r7
  · rw [g 8 (by omega) (by unfold Scratch; omega)]; exact h.r8
  · rw [g 9 (by omega) (by unfold Scratch; omega)]; exact h.r9
  · rw [g 12 (by omega) (by unfold Scratch; omega)]; exact h.r12
  · rw [g 13 (by omega) (by unfold Scratch; omega)]; exact h.r13
  · rw [g 34 (by omega) (by unfold Scratch; omega)]; exact h.r34
  · rw [g 35 (by omega) (by unfold Scratch; omega)]; exact h.r35
  · exact ⟨fun i hi => by rw [hlow _ (by have := h.cr.2; omega)]; exact h.cr.1 i hi, h.cr.2⟩
  · exact ⟨fun i hi => by rw [hlow _ (by have := h.cs.2; omega)]; exact h.cs.1 i hi, h.cs.2⟩
  · exact ⟨fun i hi => by rw [hlow _ (by have := h.cb.2; omega)]; exact h.cb.1 i hi, h.cb.2⟩
  · exact ⟨fun i hi => by rw [hlow _ (by have := h.cd.2; omega)]; exact h.cd.1 i hi, h.cd.2⟩
  · exact ⟨fun i hi => by rw [hlow _ (by have := h.ci.2; omega)]; exact h.ci.1 i hi, h.ci.2⟩
  · refine ⟨fun i hi => ?_, by rw [h16]; exact h.a.2⟩
    rw [h16, hlow _ (by have := h.a.2; omega)]; exact h.a.1 i hi

end loops

end Single

end ClarFries
