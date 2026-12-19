module

public import WordRAM.Machine.Interp

/-!
# Copy loops

Two loops used to prepare the inputs of interpreted programs, with registers `r0 = 0` and
`r1 = 1`:

* `copyIn`: the `r22` input words from position `r20` on are written to memory from address
  `r21` on (`copyIn_exec`);
* `copyMem`: the `r22` memory cells from address `r20` on are copied to the cells from `r21` on,
  the two ranges being disjoint (`copyMem_exec`).

Both take `7 r22 + 3` steps and change only the registers `r23`–`r26` and the written cells.

* `callAt cb L`: a call of the program loaded at `cb` (whose literals are at most `L`) through
  the interpreter, on the `r104` words held from address `r103` on, with all memory from
  `r103 + r104` on zero and the word bound `r9` of the run: the simulated registers, the simulated
  memory and the output are placed above `r103 + r104 + r9`, and the output base is left in
  `r28` (`callAt_exec`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace WordRAM

namespace Machine

namespace Copy

open Stmt Programs

/-- Copy `r22` input words from position `r20` to memory from address `r21`. -/
def copyIn : Stmt :=
  .seq (block [.copyN 23 0])
    (.whileLtN 23 22 (block [.addN 25 20 23, .readIn 24 25, .addN 26 21 23, .storeN 26 24,
      .addN 23 23 1]))

/-- Copy `r22` memory cells from address `r20` to memory from address `r21`. -/
def copyMem : Stmt :=
  .seq (block [.copyN 23 0])
    (.whileLtN 23 22 (block [.addN 25 20 23, .loadN 24 25, .addN 26 21 23, .storeN 26 24,
      .addN 23 23 1]))

theorem wordOnly_copyIn : copyIn.wordOnly = true := by decide
theorem wordOnly_copyMem : copyMem.wordOnly = true := by decide

section
variable {P : Input} {W : ℕ}

/-- The invariant of the copy loops: `src` the source, `dst` the destination, `f` the value
copied to position `i`. -/
structure CInv (e : Config) (f : ℕ → ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  r0 : c.nreg 0 = 0
  r1 : c.nreg 1 = 1
  r20 : c.nreg 20 = e.nreg 20
  r21 : c.nreg 21 = e.nreg 21
  r22 : c.nreg 22 = e.nreg 22
  le : c.nreg 23 ≤ e.nreg 22
  done : ∀ i < c.nreg 23, c.nmem (e.nreg 21 + i) = f i
  frame : ∀ a, (a < e.nreg 21 ∨ e.nreg 21 + c.nreg 23 ≤ a) → c.nmem a = e.nmem a
  regs : ∀ r, r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 → c.nreg r = e.nreg r
  out : c.output = e.output

theorem copy_loop {e : Config} {f : ℕ → ℕ} (ld : Instr) (hld : ∀ c : Config, CInv (W := W) e f c →
      c.nreg 23 < e.nreg 22 → ld.IsStraight ∧
      ∃ v, v = f (c.nreg 23) ∧ v ≤ W ∧
        ld.effect P { c with nreg := upd c.nreg 25 (c.nreg 20 + c.nreg 23) } =
          some { c with nreg := upd (upd c.nreg 25 (c.nreg 20 + c.nreg 23)) 24 v })
    (hsrc : e.nreg 20 + e.nreg 22 ≤ W) (hdst : e.nreg 21 + e.nreg 22 ≤ W)
    {c : Config} (hI : CInv (W := W) e f c) :
    ∃ c' k, Exec P W (.whileLtN 23 22 (block [.addN 25 20 23, ld, .addN 26 21 23, .storeN 26 24,
      .addN 23 23 1])) c c' k ∧ CInv (W := W) e f c' ∧ ¬ c'.nreg 23 < c'.nreg 22 ∧
      k ≤ 7 * (e.nreg 22 - c.nreg 23) + 2 := by
  refine Exec.whileLtN_potential (P := P) (W := W) (CInv (W := W) e f)
    (fun c => 7 * (e.nreg 22 - c.nreg 23)) (fun c h => h.wb) ?_ hI
  intro c hI ht
  have hw := hI.wb
  have hle := hI.le
  rw [hI.r22] at ht
  obtain ⟨hs, v, hv, hvW, heff⟩ := hld c hI ht
  have hc1 : WordsBounded W { c with nreg := upd c.nreg 25 (c.nreg 20 + c.nreg 23) } :=
    WordsBounded.upd_nreg hw (by rw [hI.r20]; omega) c.pc
  have hc2 : WordsBounded W { c with nreg := upd (upd c.nreg 25 (c.nreg 20 + c.nreg 23)) 24 v } :=
    WordsBounded.upd_nreg hc1 hvW c.pc
  refine spec_step (Exec.addN hw _ _ _ (by rw [hI.r20]; omega)) (fun _ => ?_)
  refine spec_step (.instr hs heff hc1 hc2) (fun _ => ?_)
  exec_block
  · config_simp; rw [hI.r21]; omega
  · config_simp; rw [hI.r1]; omega
  · refine ⟨⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> config_simp
    · exact hI.r0
    · exact hI.r1
    · exact hI.r20
    · exact hI.r21
    · exact hI.r22
    · rw [hI.r1]; omega
    · intro i hi
      rw [hI.r1] at hi
      simp only [upd_apply, hI.r21]
      by_cases h : i = c.nreg 23
      · subst h; simp [hv]
      · rw [Interp.ite_neg' (by omega)]; exact hI.done i (by omega)
    · intro a ha
      rw [hI.r1] at ha
      simp only [upd_apply, hI.r21]
      rw [Interp.ite_neg' (by omega)]; exact hI.frame a (by omega)
    · intro r h1 h2 h3 h4
      simp only [upd_apply, h1, h2, h3, h4, ite_false]; exact hI.regs r h1 h2 h3 h4
    · exact hI.out
    · rw [hI.r1]; omega

theorem copy_exec {e : Config} {f : ℕ → ℕ} (ld : Instr) (hw : WordsBounded W e)
    (h0 : e.nreg 0 = 0) (h1 : e.nreg 1 = 1)
    (hld : ∀ c : Config, CInv (W := W) e f c →
      c.nreg 23 < e.nreg 22 → ld.IsStraight ∧
      ∃ v, v = f (c.nreg 23) ∧ v ≤ W ∧
        ld.effect P { c with nreg := upd c.nreg 25 (c.nreg 20 + c.nreg 23) } =
          some { c with nreg := upd (upd c.nreg 25 (c.nreg 20 + c.nreg 23)) 24 v })
    (hsrc : e.nreg 20 + e.nreg 22 ≤ W) (hdst : e.nreg 21 + e.nreg 22 ≤ W) :
    ∃ e' k, Exec P W (.seq (block [.copyN 23 0]) (.whileLtN 23 22 (block [.addN 25 20 23, ld,
      .addN 26 21 23, .storeN 26 24, .addN 23 23 1]))) e e' k ∧ k ≤ 7 * e.nreg 22 + 3 ∧
      (∀ i < e.nreg 22, e'.nmem (e.nreg 21 + i) = f i) ∧
      (∀ a, (a < e.nreg 21 ∨ e.nreg 21 + e.nreg 22 ≤ a) → e'.nmem a = e.nmem a) ∧
      (∀ r, r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 → e'.nreg r = e.nreg r) ∧
      e'.output = e.output := by
  refine spec_seq ?_
  exec_block
  have hI0 : CInv (W := W) e f { e with nreg := upd e.nreg 23 (e.nreg 0) } := by
    refine ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> config_simp
    all_goals first | assumption | skip
    · rw [h0]; omega
    · intro i hi; rw [h0] at hi; omega
    · intro a _; trivial
    · intro r h _ _ _; simp [upd_apply, h]
  obtain ⟨c', k, ex, hI, hexit, hk⟩ := copy_loop ld hld hsrc hdst hI0
  have h23 : c'.nreg 23 = e.nreg 22 := by have := hI.le; rw [hI.r22] at hexit; omega
  refine ⟨c', k, ex, ?_, fun i hi => hI.done i (by omega), fun a ha => hI.frame a (by omega),
    hI.regs, hI.out⟩
  config_simp at hk; rw [h0] at hk; omega

theorem copyIn_exec {e : Config} (hw : WordsBounded W e) (h0 : e.nreg 0 = 0)
    (h1 : e.nreg 1 = 1) (hsrc : e.nreg 20 + e.nreg 22 ≤ W) (hdst : e.nreg 21 + e.nreg 22 ≤ W)
    (hval : ∀ i < e.nreg 22, P.data.getD (e.nreg 20 + i) 0 ≤ W) :
    ∃ e' k, Exec P W copyIn e e' k ∧ k ≤ 7 * e.nreg 22 + 3 ∧
      (∀ i < e.nreg 22, e'.nmem (e.nreg 21 + i) = P.data.getD (e.nreg 20 + i) 0) ∧
      (∀ a, (a < e.nreg 21 ∨ e.nreg 21 + e.nreg 22 ≤ a) → e'.nmem a = e.nmem a) ∧
      (∀ r, r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 → e'.nreg r = e.nreg r) ∧
      e'.output = e.output :=
  copy_exec (f := fun i => P.data.getD (e.nreg 20 + i) 0) (.readIn 24 25) hw h0 h1
    (fun c hI ht => ⟨by simp [Instr.IsStraight, Instr.isControl],
      P.data.getD (c.nreg 20 + c.nreg 23) 0, by rw [hI.r20], by rw [hI.r20]; exact hval _ ht,
      by simp [upd_apply]⟩) hsrc hdst

theorem copyMem_exec {e : Config} (hw : WordsBounded W e) (h0 : e.nreg 0 = 0)
    (h1 : e.nreg 1 = 1) (hsrc : e.nreg 20 + e.nreg 22 ≤ W) (hdst : e.nreg 21 + e.nreg 22 ≤ W)
    (hdisj : e.nreg 20 + e.nreg 22 ≤ e.nreg 21 ∨ e.nreg 21 + e.nreg 22 ≤ e.nreg 20) :
    ∃ e' k, Exec P W copyMem e e' k ∧ k ≤ 7 * e.nreg 22 + 3 ∧
      (∀ i < e.nreg 22, e'.nmem (e.nreg 21 + i) = e.nmem (e.nreg 20 + i)) ∧
      (∀ a, (a < e.nreg 21 ∨ e.nreg 21 + e.nreg 22 ≤ a) → e'.nmem a = e.nmem a) ∧
      (∀ r, r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 26 → e'.nreg r = e.nreg r) ∧
      e'.output = e.output :=
  copy_exec (f := fun i => e.nmem (e.nreg 20 + i)) (.loadN 24 25) hw h0 h1
    (fun c hI ht => ⟨by simp [Instr.IsStraight, Instr.isControl],
      c.nmem (c.nreg 20 + c.nreg 23),
      by rw [hI.r20]; have := hI.le; exact hI.frame _ (by omega), hI.wb.2 _,
      by simp [upd_apply]⟩) hsrc hdst

/-- Call the program loaded at `cb`, with literals at most `L`, on the `r104` words from
address `r103` on, with word bound `r9`; the output base is left in `r28`. -/
def callAt (cb L : ℕ) : Stmt :=
  .seq (block [.constN 100 cb, .addN 101 103 104, .addN 101 101 9, .addN 101 101 1,
    .constN 27 (L + 1), .addN 102 101 27, .addN 105 102 9, .addN 105 105 1, .copyN 28 105])
    Interp.interp

theorem wordOnly_callAt (cb L : ℕ) : (callAt cb L).wordOnly = true := by
  simp [callAt, Stmt.wordOnly, block, Instr.isReal, Interp.wordOnly_interp]

/-- **A call through the interpreter.** The output base is `OB = IB + LEN + L + 2 W + 3`. -/
theorem callAt_exec {prog : Program} {d out : List ℕ} {T W' cb L : ℕ} {e : Config}
    (hprog : prog.IsWord) (hrun : RunsWithin prog ⟨d, fun _ => 0⟩ (e.nreg 9) T out)
    (hL : Interp.progLit prog ≤ L) (hw : WordsBounded W' e) (h1 : e.nreg 1 = 1)
    (h104 : e.nreg 104 = d.length)
    (hcode : ∀ i < 4 * prog.length, e.nmem (cb + i) = (Interp.progWords prog).getD i 0)
    (hinp : ∀ i, e.nmem (e.nreg 103 + i) = d.getD i 0)
    (hfresh : ∀ a, e.nreg 103 + d.length ≤ a → e.nmem a = 0)
    (hCF : cb + 4 * prog.length ≤ e.nreg 103)
    (hW' : e.nreg 103 + d.length + L + 2 * e.nreg 9 + 3 + T ≤ W') (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (callAt cb L) e e' k ∧ k ≤ 60 * T + 39 ∧ out.length < T ∧
      e'.nreg 28 = e.nreg 103 + d.length + L + 2 * e.nreg 9 + 3 ∧
      e'.nreg 105 = e'.nreg 28 + out.length ∧
      (∀ i, e'.nmem (e'.nreg 28 + i) = out.getD i 0) ∧
      (∀ a, e'.nreg 28 + out.length ≤ a → e'.nmem a = 0) ∧
      (∀ a < e.nreg 103 + d.length + e.nreg 9 + 1, e'.nmem a = e.nmem a) ∧
      (∀ r, ((r < 100 ∧ r ≠ 27 ∧ r ≠ 28) ∨ 140 ≤ r) → e'.nreg r = e.nreg r) ∧
      e'.output = e.output := by
  have hF : e.nreg 103 + d.length + e.nreg 9 + 1 ≤ W' := by omega
  refine spec_seq ?_
  exec_block
  all_goals first | (config_simp; rw [h104, h1]; omega) | (config_simp; omega) | skip
  refine spec_use (Interp.call_exec (P := P) (W := e.nreg 9) (T := T) (L := L) (W' := W')
    (CB := cb) (IB := e.nreg 103) (F := e.nreg 103 + d.length + e.nreg 9 + 1) hprog hrun hL ‹_›
    (by config_simp) (by config_simp; rw [h104, h1]) (by config_simp; rw [h104, h1]; omega)
    (by config_simp) (by config_simp; exact h104) (by config_simp; rw [h104, h1]; omega)
    (by config_simp; exact hcode) (fun i _ => by config_simp; exact hinp i)
    (fun a ha => by config_simp; exact hfresh a (by omega)) (by omega) (by omega) (by omega)
    k16) ?_
  rintro e' k hk hw' ⟨hlt, h105', hout, hz, hlow, hr, ho⟩
  have h28 : e'.nreg 28 = e.nreg 103 + d.length + L + 2 * e.nreg 9 + 3 := by
    rw [hr _ (by omega)]; config_simp; rw [h104, h1]; omega
  refine ⟨by omega, hlt, h28, by rw [h105', h28]; omega, fun i => ?_, fun a ha => ?_,
    fun a ha => ?_, fun r hr' => ?_, by rw [ho]⟩
  · rw [h28, ← hout i]; congr 1; omega
  · exact hz a (by omega)
  · rw [hlow a ha]
  · rw [hr r (by omega)]; config_simp; simp only [upd_apply]
    split_ifs <;> first | rfl | omega

end

end Copy

end Machine

end WordRAM
