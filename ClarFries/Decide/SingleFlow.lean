module

public import ClarFries.Decide.SingleBip

/-!
# The bipartite decision by maximum flow as one program: the machine part

The single program of the decision by maximum flow, for any six word programs `pc`
(colouring), `pe` (encoder of the network), `pf` (maximum flow), `pq` (decoder), `pd` (glue)
and `ps` (search), run through the interpreter, and its correctness for inputs
`U ++ H ++ A ++ Bk` (`oneFlow_exec`): as `oneBip`, except that the word `b` and the list `μ` are
obtained by writing the drawing `Bk` with the colour bits read from the flags printed by `pc`
(`fixBk`), running `pe` on it, `pf` on what `pe` prints, and `pq` on the drawing followed by what
`pf` prints.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ClarFries

namespace Single

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs WordRAM.Machine.Copy

/-! ### Lists -/

/-- The drawing `Bk` (`3` words, `5` words per dart, `2` words per vertex) with the colour bit of
the tail of every dart (word `4` of the dart) and of every vertex (and its complement) read from
the flags of `Gc`: `(flag + 1) % 2`. -/
def fixBk (Bk Gc : List ℕ) : List ℕ :=
  List.ofFn (n := Bk.length) fun j =>
    if 3 ≤ (j : ℕ) ∧ (j : ℕ) < 3 + 5 * Bk.getD 2 0 ∧ ((j : ℕ) - 3) % 5 = 4 then
      (Gc.getD (2 + Bk.getD ((j : ℕ) - 4) 0) 0 + 1) % 2
    else if 3 + 5 * Bk.getD 2 0 ≤ (j : ℕ) ∧ ((j : ℕ) - (3 + 5 * Bk.getD 2 0)) % 2 = 0 then
      (Gc.getD (2 + ((j : ℕ) - (3 + 5 * Bk.getD 2 0)) / 2) 0 + 1) % 2
    else if 3 + 5 * Bk.getD 2 0 ≤ (j : ℕ) then
      1 - (Gc.getD (2 + ((j : ℕ) - (3 + 5 * Bk.getD 2 0)) / 2) 0 + 1) % 2
    else Bk.getD j 0

theorem length_fixBk (Bk Gc : List ℕ) : (fixBk Bk Gc).length = Bk.length := by simp [fixBk]

theorem getD_fixBk {Bk Gc : List ℕ} {j : ℕ} (hj : j < Bk.length) :
    (fixBk Bk Gc).getD j 0 =
      if 3 ≤ j ∧ j < 3 + 5 * Bk.getD 2 0 ∧ (j - 3) % 5 = 4 then
        (Gc.getD (2 + Bk.getD (j - 4) 0) 0 + 1) % 2
      else if 3 + 5 * Bk.getD 2 0 ≤ j ∧ (j - (3 + 5 * Bk.getD 2 0)) % 2 = 0 then
        (Gc.getD (2 + (j - (3 + 5 * Bk.getD 2 0)) / 2) 0 + 1) % 2
      else if 3 + 5 * Bk.getD 2 0 ≤ j then
        1 - (Gc.getD (2 + (j - (3 + 5 * Bk.getD 2 0)) / 2) 0 + 1) % 2
      else Bk.getD j 0 := by
  simp [fixBk, List.getD_eq_getElem?_getD, hj]

/-! ### Setting the colour bits -/

/-- The colour bit of dart `r60`: word `4` of the dart at `r62 + 5 r60` from the flag of its
tail (word `0`), the flags at `r63`. -/
def dartBody : Stmt := block [.mulN 65 60 64, .addN 66 62 65, .loadN 67 66, .addN 68 63 67,
  .loadN 69 68, .addN 69 69 1, .modN 69 69 2, .addN 66 66 70, .storeN 66 69, .addN 60 60 1]

/-- The colour bits of the `r61` darts. -/
def fixD : Stmt := .whileLtN 60 61 dartBody

/-- The colour bit of vertex `r60` and its complement, at `r62 + 2 r60`. -/
def vertBody : Stmt := block [.addN 66 63 60, .loadN 67 66, .addN 67 67 1, .modN 67 67 2,
  .addN 65 60 60, .addN 66 62 65, .storeN 66 67, .subN 68 1 67, .addN 66 66 1, .storeN 66 68,
  .addN 60 60 1]

/-- The colour bits of the `r61` vertices. -/
def fixV : Stmt := .whileLtN 60 61 vertBody

theorem wordOnly_fixD : fixD.wordOnly = true := by decide
theorem wordOnly_fixV : fixV.wordOnly = true := by decide

section fix
variable {P : Input} {W : ℕ}

/-- The invariant of `fixD`. -/
structure DInv (e : Config) (c : Config) : Prop where
  wb : WordsBounded W c
  le : c.nreg 60 ≤ e.nreg 61
  regs : ∀ r, (r < 60 ∨ 70 ≤ r ∨ (60 < r ∧ r < 65)) → c.nreg r = e.nreg r
  done : ∀ i < c.nreg 60, c.nmem (e.nreg 62 + 5 * i + 4) =
    (e.nmem (e.nreg 63 + e.nmem (e.nreg 62 + 5 * i)) + 1) % 2
  frame : ∀ a, (∀ i < c.nreg 60, a ≠ e.nreg 62 + 5 * i + 4) → c.nmem a = e.nmem a
  out : c.output = e.output

theorem fixD_exec {e : Config} (hw : WordsBounded W e) (h1 : e.nreg 1 = 1) (h2 : e.nreg 2 = 2)
    (h60 : e.nreg 60 = 0) (h64 : e.nreg 64 = 5) (h70 : e.nreg 70 = 4)
    (hb : e.nreg 62 + 5 * e.nreg 61 ≤ W)
    (hfl : ∀ i < e.nreg 61, e.nreg 63 + e.nmem (e.nreg 62 + 5 * i) < e.nreg 62)
    (hfw : ∀ i < e.nreg 61, e.nmem (e.nreg 63 + e.nmem (e.nreg 62 + 5 * i)) + 1 ≤ W) :
    ∃ e' k, Exec P W fixD e e' k ∧ k ≤ 12 * e.nreg 61 + 2 ∧
      (∀ i < e.nreg 61, e'.nmem (e.nreg 62 + 5 * i + 4) =
        (e.nmem (e.nreg 63 + e.nmem (e.nreg 62 + 5 * i)) + 1) % 2) ∧
      (∀ a, (∀ i < e.nreg 61, a ≠ e.nreg 62 + 5 * i + 4) → e'.nmem a = e.nmem a) ∧
      (∀ r, (r < 60 ∨ 70 ≤ r ∨ (60 < r ∧ r < 65)) → e'.nreg r = e.nreg r) ∧
      e'.output = e.output := by
  have hI0 : DInv (W := W) e e :=
    ⟨hw, by omega, fun _ _ => rfl, fun i hi => by omega, fun _ _ => rfl, rfl⟩
  obtain ⟨c', k, ex, hI, hexit, hk⟩ := Exec.whileLtN_potential (P := P) (W := W) (a := 60)
    (b := 61) (body := dartBody) (DInv (W := W) e)
    (fun c => 12 * (e.nreg 61 - c.nreg 60)) (fun c h => h.wb) (fun c hI ht => by
      have hw := hI.wb
      have hle := hI.le
      have r1 := hI.regs 1 (by omega)
      have r2 := hI.regs 2 (by omega)
      have r61 := hI.regs 61 (by omega)
      have r62 := hI.regs 62 (by omega)
      have r63 := hI.regs 63 (by omega)
      have r64 := hI.regs 64 (by omega)
      have r70 := hI.regs 70 (by omega)
      rw [r61] at ht
      have hfl' := hfl _ ht
      have hfw' := hfw _ ht
      have hfr0 : c.nmem (e.nreg 62 + 5 * c.nreg 60) = e.nmem (e.nreg 62 + 5 * c.nreg 60) :=
        hI.frame _ (fun j _ => by omega)
      have hfr1 : c.nmem (e.nreg 63 + e.nmem (e.nreg 62 + 5 * c.nreg 60)) =
          e.nmem (e.nreg 63 + e.nmem (e.nreg 62 + 5 * c.nreg 60)) :=
        hI.frame _ (fun j _ => by omega)
      have h5 : c.nreg 60 * 5 = 5 * c.nreg 60 := by omega
      unfold dartBody
      exec_block
      all_goals first
        | (config_simp; simp only [r1, r2, r61, r62, r63, r64, r70, h1, h2, h64, h70, h5, hfr0,
            hfr1]; omega)
        | skip
      refine ⟨⟨‹_›, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> config_simp
      · rw [r1, h1]; omega
      · intro r hr
        simp only [upd_apply]
        split_ifs <;> first | omega | exact hI.regs r hr
      · intro i hi
        rw [r1, h1] at hi
        simp only [r1, r2, r62, r63, r64, r70, h1, h2, h64, h70, h5, hfr0, hfr1, upd_apply]
        by_cases hi' : i = c.nreg 60
        · subst hi'; simp
        · rw [Interp.ite_neg' (by omega)]; exact hI.done i (by omega)
      · intro a ha
        simp only [r62, r64, r70, h64, h70, h5, upd_apply]
        rw [Interp.ite_neg' (ha _ (by rw [r1, h1]; omega))]
        exact hI.frame a (fun j hj => ha j (by rw [r1, h1]; omega))
      · exact hI.out
      · rw [r1, h1]; omega) hI0
  have h60' : c'.nreg 60 = e.nreg 61 := by
    have := hI.le; rw [hI.regs 61 (by omega)] at hexit; omega
  refine ⟨c', k, ex, by rw [h60] at hk; omega, fun j hj => hI.done j (by omega),
    fun a ha => hI.frame a (fun j hj => ha j (by omega)), hI.regs, hI.out⟩

/-- The invariant of `fixV`. -/
structure VInv (e : Config) (c : Config) : Prop where
  wb : WordsBounded W c
  le : c.nreg 60 ≤ e.nreg 61
  regs : ∀ r, (r < 60 ∨ 70 ≤ r ∨ (60 < r ∧ r < 65)) → c.nreg r = e.nreg r
  done : ∀ v < c.nreg 60, c.nmem (e.nreg 62 + 2 * v) = (e.nmem (e.nreg 63 + v) + 1) % 2 ∧
    c.nmem (e.nreg 62 + 2 * v + 1) = 1 - (e.nmem (e.nreg 63 + v) + 1) % 2
  frame : ∀ a, (a < e.nreg 62 ∨ e.nreg 62 + 2 * c.nreg 60 ≤ a) → c.nmem a = e.nmem a
  out : c.output = e.output

theorem fixV_exec {e : Config} (hw : WordsBounded W e) (h1 : e.nreg 1 = 1) (h2 : e.nreg 2 = 2)
    (h60 : e.nreg 60 = 0) (hb : e.nreg 62 + 2 * e.nreg 61 ≤ W)
    (hfl : e.nreg 63 + e.nreg 61 ≤ e.nreg 62)
    (hfw : ∀ v < e.nreg 61, e.nmem (e.nreg 63 + v) + 1 ≤ W) :
    ∃ e' k, Exec P W fixV e e' k ∧ k ≤ 13 * e.nreg 61 + 2 ∧
      (∀ v < e.nreg 61, e'.nmem (e.nreg 62 + 2 * v) = (e.nmem (e.nreg 63 + v) + 1) % 2 ∧
        e'.nmem (e.nreg 62 + 2 * v + 1) = 1 - (e.nmem (e.nreg 63 + v) + 1) % 2) ∧
      (∀ a, (a < e.nreg 62 ∨ e.nreg 62 + 2 * e.nreg 61 ≤ a) → e'.nmem a = e.nmem a) ∧
      (∀ r, (r < 60 ∨ 70 ≤ r ∨ (60 < r ∧ r < 65)) → e'.nreg r = e.nreg r) ∧
      e'.output = e.output := by
  have hI0 : VInv (W := W) e e :=
    ⟨hw, by omega, fun _ _ => rfl, fun i hi => by omega, fun _ _ => rfl, rfl⟩
  obtain ⟨c', k, ex, hI, hexit, hk⟩ := Exec.whileLtN_potential (P := P) (W := W) (a := 60)
    (b := 61) (body := vertBody) (VInv (W := W) e)
    (fun c => 13 * (e.nreg 61 - c.nreg 60)) (fun c h => h.wb) (fun c hI ht => by
      have hw := hI.wb
      have hle := hI.le
      have r1 := hI.regs 1 (by omega)
      have r2 := hI.regs 2 (by omega)
      have r61 := hI.regs 61 (by omega)
      have r62 := hI.regs 62 (by omega)
      have r63 := hI.regs 63 (by omega)
      rw [r61] at ht
      have hfw' := hfw _ ht
      have hfr : c.nmem (e.nreg 63 + c.nreg 60) = e.nmem (e.nreg 63 + c.nreg 60) :=
        hI.frame _ (by omega)
      have h2v : c.nreg 60 + c.nreg 60 = 2 * c.nreg 60 := by omega
      have hm2 : (e.nmem (e.nreg 63 + c.nreg 60) + 1) % 2 ≤ 1 := by omega
      unfold vertBody
      exec_block
      all_goals first
        | (config_simp; simp only [r1, r2, r61, r62, r63, h1, h2, h2v, hfr]; omega)
        | skip
      refine ⟨⟨‹_›, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> config_simp
      · rw [r1, h1]; omega
      · intro r hr
        simp only [upd_apply]
        split_ifs <;> first | omega | exact hI.regs r hr
      · intro v hv
        rw [r1, h1] at hv
        simp only [r1, r2, r62, r63, h1, h2, h2v, hfr, upd_apply]
        by_cases hv' : v = c.nreg 60
        · subst hv'; simp
        · rw [Interp.ite_neg' (by omega), Interp.ite_neg' (by omega), Interp.ite_neg' (by omega),
            Interp.ite_neg' (by omega)]
          exact hI.done v (by omega)
      · intro a ha
        rw [r1, h1] at ha
        simp only [r1, r62, h1, h2v, upd_apply]
        rw [Interp.ite_neg' (by omega), Interp.ite_neg' (by omega)]
        exact hI.frame a (by omega)
      · exact hI.out
      · rw [r1, h1]; omega) hI0
  have h60' : c'.nreg 60 = e.nreg 61 := by
    have := hI.le; rw [hI.regs 61 (by omega)] at hexit; omega
  refine ⟨c', k, ex, by rw [h60] at hk; omega, fun j hj => hI.done j (by omega),
    fun a ha => hI.frame a (by omega), hI.regs, hI.out⟩

end fix

/-! ### The matching by maximum flow -/

/-- Write `fixBk Bk Gc` at `r13` (`Bk` is read from input position `r30`, has `r32` words and
`r31` vertices; `Gc` is at `r10`), run `pe` on it, `pf` on what `pe` prints, write the drawing
followed by what `pf` prints to fresh memory and run `pq` on it; the address and the length of what
`pq` prints are left in `r11` and `r12`, the first free address in `r13`. -/
def flowPart (cbE LE cbF LF cbQ LQ : ℕ) : Stmt :=
  .seq (block [.copyN 20 30, .copyN 21 13, .copyN 22 32]) <|
  .seq copyIn <|
  .seq (block [.copyN 60 0, .copyN 61 4, .constN 27 3, .addN 62 13 27, .addN 63 10 2,
    .constN 64 5, .constN 70 4]) <|
  .seq fixD <|
  .seq (block [.copyN 60 0, .copyN 61 31, .mulN 62 64 4, .addN 62 62 13, .addN 62 62 27]) <|
  .seq fixV <|
  .seq (block [.copyN 103 13, .copyN 104 32]) <|
  .seq (callAt cbE LE) <|
  .seq (block [.copyN 103 28, .subN 104 105 28]) <|
  .seq (callAt cbF LF) <|
  .seq (block [.copyN 33 28, .subN 34 105 28, .copyN 35 105, .copyN 20 13, .copyN 21 105,
    .copyN 22 32]) <|
  .seq copyMem <|
  .seq (block [.copyN 20 33, .addN 21 35 32, .copyN 22 34]) <|
  .seq copyMem <|
  .seq (block [.copyN 103 35, .addN 104 32 34]) <|
  .seq (callAt cbQ LQ) <|
  block [.copyN 11 28, .subN 12 105 28, .copyN 13 105]

theorem wordOnly_flowPart (cbE LE cbF LF cbQ LQ : ℕ) :
    (flowPart cbE LE cbF LF cbQ LQ).wordOnly = true := by
  simp [flowPart, Stmt.wordOnly, block, Instr.isReal, wordOnly_callAt, wordOnly_fixD,
    wordOnly_fixV, wordOnly_copyIn, wordOnly_copyMem, fixD, fixV, dartBody, vertBody, copyIn,
    copyMem]

section part
variable {P : Input} {W' : ℕ}

set_option maxHeartbeats 2000000 in
theorem flowPart_exec {pe pf pq : Program} {Bk Gc ee out K : List ℕ}
    {T5 T6 T7 cbE LE cbF LF cbQ LQ : ℕ} {e : Config}
    (hpe : pe.IsWord) (hpf : pf.IsWord) (hpq : pq.IsWord)
    (hEB : ∀ i < Bk.length, P.data.getD (e.nreg 30 + i) 0 = Bk.getD i 0)
    (hre : RunsWithin pe ⟨fixBk Bk Gc, fun _ => 0⟩ (e.nreg 9) T5 ee)
    (hrf : RunsWithin pf ⟨ee, fun _ => 0⟩ (e.nreg 9) T6 out)
    (hrq : RunsWithin pq ⟨fixBk Bk Gc ++ out, fun _ => 0⟩ (e.nreg 9) T7 K)
    (hLE : Interp.progLit pe ≤ LE) (hLF : Interp.progLit pf ≤ LF)
    (hLQ : Interp.progLit pq ≤ LQ)
    (hw : WordsBounded W' e) (h0 : e.nreg 0 = 0) (h1 : e.nreg 1 = 1) (h2 : e.nreg 2 = 2)
    (h4 : e.nreg 4 = Bk.getD 2 0) (h31 : e.nreg 31 = Bk.getD 0 0)
    (h32 : e.nreg 32 = Bk.length)
    (hBl : Bk.length = 3 + 5 * Bk.getD 2 0 + 2 * Bk.getD 0 0)
    (hGc : ∀ i < Gc.length, e.nmem (e.nreg 10 + i) = Gc.getD i 0)
    (hGcR : e.nreg 10 + Gc.length ≤ e.nreg 13)
    (hatB : ∀ i < Bk.getD 2 0, 2 + Bk.getD (3 + 5 * i) 0 < Gc.length)
    (hvB : 2 + Bk.getD 0 0 ≤ Gc.length)
    (hfresh : ∀ x, e.nreg 13 ≤ x → e.nmem x = 0)
    (hce : ∀ i < 4 * pe.length, e.nmem (cbE + i) = (Interp.progWords pe).getD i 0)
    (hcf : ∀ i < 4 * pf.length, e.nmem (cbF + i) = (Interp.progWords pf).getD i 0)
    (hcq : ∀ i < 4 * pq.length, e.nmem (cbQ + i) = (Interp.progWords pq).getD i 0)
    (hceR : cbE + 4 * pe.length ≤ e.nreg 13) (hcfR : cbF + 4 * pf.length ≤ e.nreg 13)
    (hcqR : cbQ + 4 * pq.length ≤ e.nreg 13)
    (hinW : ∀ i, P.data.getD i 0 ≤ W') (hEW : e.nreg 30 + Bk.length ≤ W')
    (hGcW : ∀ i, Gc.getD i 0 + 2 ≤ W')
    (hbig : e.nreg 13 + 2 * Bk.length + LE + LF + LQ + 6 * e.nreg 9 + T5 + 3 * T6 + T7 + 20 ≤ W')
    (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (flowPart cbE LE cbF LF cbQ LQ) e e' k ∧
      k ≤ 14 * Bk.length + 12 * Bk.getD 2 0 + 13 * Bk.getD 0 0 + 7 * T6 +
        60 * (T5 + T6 + T7) + 200 ∧
      e.nreg 13 < e'.nreg 11 ∧ K.length < T7 ∧ e'.nreg 12 = K.length ∧
      e'.nreg 13 = e'.nreg 11 + K.length ∧
      e'.nreg 13 ≤ e.nreg 13 + 2 * Bk.length + LE + LF + LQ + 6 * e.nreg 9 + T5 + 3 * T6 +
        T7 + 20 ∧
      (∀ i, e'.nmem (e'.nreg 11 + i) = K.getD i 0) ∧
      (∀ x, e'.nreg 13 ≤ x → e'.nmem x = 0) ∧
      (∀ x < e.nreg 13, e'.nmem x = e.nmem x) ∧
      (∀ r, r < 100 → (r < 11 ∨ 13 < r) → (r < 20 ∨ 28 < r) → (r < 33 ∨ 35 < r) →
        (r < 60 ∨ 70 < r) → e'.nreg r = e.nreg r) ∧
      e'.output = e.output := by
  set R := e.nreg 13 with hR
  set D := Bk.getD 2 0 with hD
  set nB := Bk.getD 0 0 with hnB
  set Lb := Bk.length with hLb
  set Wc := e.nreg 9 with hWc
  -- 1: copy the drawing
  obtain ⟨e1, k1, ex1, hk1, a20, a21, a22, hr1, hm1, ho1⟩ :
      ∃ e1 k1, Exec P W' (block [.copyN 20 30, .copyN 21 13, .copyN 22 32]) e e1 k1 ∧ k1 = 3 ∧
        e1.nreg 20 = e.nreg 30 ∧ e1.nreg 21 = R ∧ e1.nreg 22 = Lb ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → e1.nreg r = e.nreg r) ∧ e1.nmem = e.nmem ∧
        e1.output = e.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rfl
    · exact h32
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
  have hBk2 : ∀ i < Lb, e2.nmem (R + i) = Bk.getD i 0 := fun i hi => by
    rw [hm2 i hi, hEB i hi]
  -- 2: the colour bits of the darts
  obtain ⟨e3, k3, ex3, hk3, b60, b61, b62, b63, b64, b70, b27, hr3, hm3, ho3⟩ :
      ∃ e3 k3, Exec P W' (block [.copyN 60 0, .copyN 61 4, .constN 27 3, .addN 62 13 27,
        .addN 63 10 2, .constN 64 5, .constN 70 4]) e2 e3 k3 ∧ k3 = 7 ∧
        e3.nreg 60 = 0 ∧ e3.nreg 61 = D ∧ e3.nreg 62 = R + 3 ∧ e3.nreg 63 = e.nreg 10 + 2 ∧
        e3.nreg 64 = 5 ∧ e3.nreg 70 = 4 ∧ e3.nreg 27 = 3 ∧
        (∀ r, r ≠ 27 → r ≠ 60 → r ≠ 61 → r ≠ 62 → r ≠ 63 → r ≠ 64 → r ≠ 70 →
          e3.nreg r = e2.nreg r) ∧ e3.nmem = e2.nmem ∧ e3.output = e2.output := by
    have q0 := hr12 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q2 := hr12 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q4 := hr12 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have q10 := hr12 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have q13 := hr12 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    exec_block
    all_goals first
      | omega
      | (config_simp; (try simp only [q0, q2, q4, q10, q13, h0, h2, h4]); omega)
      | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp <;>
      (try simp only [q0, q2, q4, q10, q13, h0, h2, h4]) <;> (try rfl)
    · intro r p1 p2 p3 p4 p5 p6 p7; simp [upd_apply, p1, p2, p3, p4, p5, p6, p7]
  have hw3 := ex3.wb_right
  have hfl3 : ∀ i < D, e3.nmem (e3.nreg 62 + 5 * i) = Bk.getD (3 + 5 * i) 0 := fun i hi => by
    rw [hm3, b62, show R + 3 + 5 * i = R + (3 + 5 * i) by omega, hBk2 _ (by omega)]
  have hfg3 : ∀ i < Gc.length, e3.nmem (e.nreg 10 + i) = Gc.getD i 0 := fun i hi => by
    rw [hm3, hf2 _ (by omega), hm1]; exact hGc i hi
  obtain ⟨e4, k4, ex4, hk4, hm4, hf4, hr4, ho4⟩ := fixD_exec (P := P) (W := W') hw3
    (by rw [hr3 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hr12 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1])
    (by rw [hr3 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hr12 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2])
    b60 b64 b70 (by rw [b62, b61]; omega)
    (fun i hi => by rw [b61] at hi; rw [hfl3 i hi, b63, b62]; have := hatB i hi; omega)
    (fun i hi => by
      rw [b61] at hi; rw [hfl3 i hi, b63, show e.nreg 10 + 2 + Bk.getD (3 + 5 * i) 0 =
        e.nreg 10 + (2 + Bk.getD (3 + 5 * i) 0) by omega, hfg3 _ (hatB i hi)]
      have := hGcW (2 + Bk.getD (3 + 5 * i) 0); omega)
  simp only [b61, b62, b63] at hm4 hf4 hk4
  have hw4 := ex4.wb_right
  have hr14 : ∀ r, r < 100 → (r < 20 ∨ 28 < r) → (r < 60 ∨ 70 < r) → e4.nreg r = e.nreg r := by
    intro r h q1 q2
    rw [hr4 r (by omega), hr3 r (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),
      hr12 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  -- 3: the colour bits of the vertices
  obtain ⟨e5, k5, ex5, hk5, c60, c61, c62, cr5, cm5, co5⟩ :
      ∃ e5 k5, Exec P W' (block [.copyN 60 0, .copyN 61 31, .mulN 62 64 4, .addN 62 62 13,
        .addN 62 62 27]) e4 e5 k5 ∧ k5 = 5 ∧
        e5.nreg 60 = 0 ∧ e5.nreg 61 = nB ∧ e5.nreg 62 = R + 3 + 5 * D ∧
        (∀ r, r ≠ 60 → r ≠ 61 → r ≠ 62 → e5.nreg r = e4.nreg r) ∧ e5.nmem = e4.nmem ∧
        e5.output = e4.output := by
    have q0 := hr14 0 (by omega) (by omega) (by omega)
    have q4 := hr14 4 (by omega) (by omega) (by omega)
    have q13 := hr14 13 (by omega) (by omega) (by omega)
    have q31 := hr14 31 (by omega) (by omega) (by omega)
    have q64 : e4.nreg 64 = 5 := by rw [hr4 64 (by omega)]; exact b64
    have q27 : e4.nreg 27 = 3 := by rw [hr4 27 (by omega)]; exact b27
    exec_block
    all_goals first
      | (config_simp; (try simp only [q0, q4, q13, q31, q64, q27, h0, h4, h31]); omega)
      | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp <;>
      (try simp only [q0, q4, q13, q31, q64, q27, h0, h4, h31]) <;> (try rfl)
    · omega
    · intro r p1 p2 p3; simp [upd_apply, p1, p2, p3]
  have hw5 := ex5.wb_right
  have hfg5 : ∀ i < Gc.length, e5.nmem (e.nreg 10 + i) = Gc.getD i 0 := fun i hi => by
    rw [cm5, hf4 _ (fun j _ => by omega), hfg3 i hi]
  have q63 : e5.nreg 63 = e.nreg 10 + 2 := by
    rw [cr5 63 (by omega) (by omega) (by omega), hr4 63 (by omega)]; exact b63
  obtain ⟨e6, k6, ex6, hk6, hm6, hf6, hr6, ho6⟩ := fixV_exec (P := P) (W := W') hw5
    (by rw [cr5 1 (by omega) (by omega) (by omega), hr14 1 (by omega) (by omega) (by omega), h1])
    (by rw [cr5 2 (by omega) (by omega) (by omega), hr14 2 (by omega) (by omega) (by omega), h2])
    c60 (by rw [c62, c61]; omega) (by rw [c62, c61, q63]; omega)
    (fun v hv => by
      rw [c61] at hv; rw [q63, show e.nreg 10 + 2 + v = e.nreg 10 + (2 + v) by omega,
        hfg5 _ (by omega)]
      have := hGcW (2 + v); omega)
  simp only [c61, c62, q63] at hm6 hf6 hk6
  have hw6 := ex6.wb_right
  -- the drawing with the colour bits
  have hbk : ∀ j, e6.nmem (R + j) = (fixBk Bk Gc).getD j 0 := by
    intro j
    by_cases hj : j < Lb
    · rw [getD_fixBk hj]
      split_ifs with q1 q2 q3
      · obtain ⟨i, rfl⟩ : ∃ i, j = 3 + 5 * i + 4 := ⟨(j - 3) / 5, by omega⟩
        have hi : i < D := by omega
        rw [hf6 _ (by omega), cm5, show R + (3 + 5 * i + 4) = R + 3 + 5 * i + 4 by omega,
          hm4 i hi, show 3 + 5 * i + 4 - 4 = 3 + 5 * i by omega, hm3,
          show R + 3 + 5 * i = R + (3 + 5 * i) by omega, hBk2 _ (by omega),
          show e.nreg 10 + 2 + Bk.getD (3 + 5 * i) 0 = e.nreg 10 + (2 + Bk.getD (3 + 5 * i) 0)
            by omega, ← hm3, hfg3 _ (hatB i hi)]
      · obtain ⟨v, rfl⟩ : ∃ v, j = 3 + 5 * D + 2 * v := ⟨(j - (3 + 5 * D)) / 2, by omega⟩
        have hv : v < nB := by omega
        rw [show R + (3 + 5 * D + 2 * v) = R + 3 + 5 * D + 2 * v by omega, (hm6 v hv).1,
          show 3 + 5 * D + 2 * v - (3 + 5 * D) = 2 * v by omega,
              Nat.mul_div_cancel_left _ (by omega),
          show e.nreg 10 + 2 + v = e.nreg 10 + (2 + v) by omega, hfg5 _ (by omega)]
      · obtain ⟨v, rfl⟩ : ∃ v, j = 3 + 5 * D + 2 * v + 1 := ⟨(j - (3 + 5 * D)) / 2, by omega⟩
        have hv : v < nB := by omega
        rw [show R + (3 + 5 * D + 2 * v + 1) = R + 3 + 5 * D + 2 * v + 1 by omega, (hm6 v hv).2,
          show (3 + 5 * D + 2 * v + 1 - (3 + 5 * D)) / 2 = v by omega,
          show e.nreg 10 + 2 + v = e.nreg 10 + (2 + v) by omega, hfg5 _ (by omega)]
      · rw [hf6 _ (by omega), cm5, hf4 _ (fun i _ => by omega), hm3, hBk2 j hj]
    · rw [hf6 _ (by omega), cm5, hf4 _ (fun i _ => by omega), hm3, hf2 _ (by omega), hm1,
        hfresh _ (by omega), List.getD_eq_default _ _ (by rw [length_fixBk]; omega)]
  have hlow6 : ∀ x < R, e6.nmem x = e.nmem x := fun x hx => by
    rw [hf6 _ (by omega), cm5, hf4 _ (fun i _ => by omega), hm3, hf2 _ (by omega), hm1]
  have hr16 : ∀ r, r < 100 → (r < 20 ∨ 28 < r) → (r < 60 ∨ 70 < r) → e6.nreg r = e.nreg r := by
    intro r h q1 q2
    rw [hr6 r (by omega), cr5 r (by omega) (by omega) (by omega), hr14 r h q1 q2]
  have g9 : e6.nreg 9 = Wc := hr16 9 (by omega) (by omega) (by omega)
  have g1 : e6.nreg 1 = 1 := (hr16 1 (by omega) (by omega) (by omega)).trans h1
  have g13 : e6.nreg 13 = R := hr16 13 (by omega) (by omega) (by omega)
  have g32 : e6.nreg 32 = Lb := (hr16 32 (by omega) (by omega) (by omega)).trans h32
  have hlb := length_fixBk Bk Gc
  -- 4: the encoder
  obtain ⟨e7, k7, ex7, hk7, d103, d104, dr7, dm7, do7⟩ :
      ∃ e7 k7, Exec P W' (block [.copyN 103 13, .copyN 104 32]) e6 e7 k7 ∧ k7 = 2 ∧
        e7.nreg 103 = R ∧ e7.nreg 104 = Lb ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e7.nreg r = e6.nreg r) ∧ e7.nmem = e6.nmem ∧
        e7.output = e6.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · exact g13
    · exact g32
    · intro r p1 p2; simp [upd_apply, p1, p2]
  have hw7 := ex7.wb_right
  obtain ⟨e8, k8, ex8, hk8, hlt8, f28, f105, fout, fz, flow8, fr8, fo8⟩ :=
    callAt_exec (P := P) (W' := W') (e := e7) (cb := cbE) (L := LE) hpe
      (by rw [dr7 9 (by omega) (by omega), g9]; exact hre) hLE hw7
      (by rw [dr7 1 (by omega) (by omega), g1]) (by rw [d104, hlb])
      (fun i hi => by rw [dm7, hlow6 _ (by omega)]; exact hce i hi)
      (fun i => by rw [dm7, d103]; exact hbk i)
      (fun x hx => by
        rw [dm7]; rw [d103, hlb] at hx
        rw [show x = R + (x - R) by omega, hbk, List.getD_eq_default _ _ (by omega)])
      (by rw [d103]; omega)
      (by rw [d103, dr7 9 (by omega) (by omega), g9, hlb]; omega) k16
  rw [d103, dr7 9 (by omega) (by omega), g9, hlb] at f28 flow8
  have hw8 := ex8.wb_right
  -- 5: the maximum flow
  obtain ⟨e9, k9, ex9, hk9, i103, i104, ir9, im9, io9⟩ :
      ∃ e9 k9, Exec P W' (block [.copyN 103 28, .subN 104 105 28]) e8 e9 k9 ∧ k9 = 2 ∧
        e9.nreg 103 = e8.nreg 28 ∧ e9.nreg 104 = ee.length ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e9.nreg r = e8.nreg r) ∧ e9.nmem = e8.nmem ∧
        e9.output = e8.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rw [f105]; omega
    · intro r p1 p2; simp [upd_apply, p1, p2]
  have hw9 := ex9.wb_right
  have g9' : e9.nreg 9 = Wc := by rw [ir9 9 (by omega) (by omega), fr8 9 (by omega),
    dr7 9 (by omega) (by omega), g9]
  have g1' : e9.nreg 1 = 1 := by rw [ir9 1 (by omega) (by omega), fr8 1 (by omega),
    dr7 1 (by omega) (by omega), g1]
  obtain ⟨e10, k10, ex10, hk10, hlt10, h28, h105, hout, hz, hlow10, hr10, ho10⟩ :=
    callAt_exec (P := P) (W' := W') (e := e9) (cb := cbF) (L := LF) hpf
      (by rw [g9']; exact hrf) hLF hw9 g1' i104
      (fun i hi => by rw [im9, flow8 _ (by omega), dm7, hlow6 _ (by omega)]; exact hcf i hi)
      (fun i => by rw [im9, i103]; exact fout i)
      (fun x hx => by rw [im9]; rw [i103] at hx; exact fz x hx)
      (by rw [i103, f28]; omega)
      (by rw [i103, f28, g9']; omega) k16
  rw [i103, f28, g9'] at h28 hlow10
  have hw10 := ex10.wb_right
  -- 6: the input of the decoder
  obtain ⟨e11, k11, ex11, hk11, j33, j34, j35, j20, j21, j22, jr11, jm11, jo11⟩ :
      ∃ e11 k11, Exec P W' (block [.copyN 33 28, .subN 34 105 28, .copyN 35 105, .copyN 20 13,
        .copyN 21 105, .copyN 22 32]) e10 e11 k11 ∧ k11 = 6 ∧
        e11.nreg 33 = e10.nreg 28 ∧ e11.nreg 34 = out.length ∧
        e11.nreg 35 = e10.nreg 28 + out.length ∧ e11.nreg 20 = R ∧
        e11.nreg 21 = e10.nreg 28 + out.length ∧ e11.nreg 22 = Lb ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 33 → r ≠ 34 → r ≠ 35 → e11.nreg r = e10.nreg r) ∧
        e11.nmem = e10.nmem ∧ e11.output = e10.output := by
    have q13 : e10.nreg 13 = R := by
      rw [hr10 13 (by omega), ir9 13 (by omega) (by omega), fr8 13 (by omega),
        dr7 13 (by omega) (by omega), g13]
    have q32 : e10.nreg 32 = Lb := by
      rw [hr10 32 (by omega), ir9 32 (by omega) (by omega), fr8 32 (by omega),
        dr7 32 (by omega) (by omega), g32]
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rw [h105]; omega
    · rw [h105]
    · exact q13
    · rw [h105]
    · exact q32
    · intro r p1 p2 p3 p4 p5 p6; simp [upd_apply, p1, p2, p3, p4, p5, p6]
  have hw11 := ex11.wb_right
  set R2 := e10.nreg 28 + out.length with hR2
  have hR2b : R2 + Lb + out.length + LQ + 2 * Wc + 3 + T7 ≤ W' := by
    have := hlt8; have := hlt10; omega
  have hbk10 : ∀ j < Lb, e10.nmem (R + j) = (fixBk Bk Gc).getD j 0 := fun j hj => by
    rw [hlow10 _ (by omega), im9, flow8 _ (by omega), dm7]; exact hbk j
  obtain ⟨e12, k12, ex12, hk12, hm12, hf12, hr12', ho12⟩ := copyMem_exec (P := P) (W := W') hw11
    (by rw [jr11 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hr10 0 (by omega), ir9 0 (by omega) (by omega), fr8 0 (by omega),
          dr7 0 (by omega) (by omega), hr16 0 (by omega) (by omega) (by omega), h0])
    (by rw [jr11 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hr10 1 (by omega), g1'])
    (by rw [j20, j22]; omega) (by rw [j21, j22]; omega) (by rw [j20, j21, j22]; omega)
  simp only [j20, j21, j22] at hm12 hf12 hk12
  have hw12 := ex12.wb_right
  obtain ⟨e13, k13, ex13, hk13, l20, l21, l22, lr13, lm13, lo13⟩ :
      ∃ e13 k13, Exec P W' (block [.copyN 20 33, .addN 21 35 32, .copyN 22 34]) e12 e13 k13 ∧
        k13 = 3 ∧ e13.nreg 20 = e10.nreg 28 ∧ e13.nreg 21 = R2 + Lb ∧
        e13.nreg 22 = out.length ∧
        (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → e13.nreg r = e12.nreg r) ∧ e13.nmem = e12.nmem ∧
        e13.output = e12.output := by
    have q33 := hr12' 33 (by omega) (by omega) (by omega) (by omega)
    have q34 := hr12' 34 (by omega) (by omega) (by omega) (by omega)
    have q35 := hr12' 35 (by omega) (by omega) (by omega) (by omega)
    have q32 : e12.nreg 32 = Lb := by
      rw [hr12' 32 (by omega) (by omega) (by omega) (by omega),
        jr11 32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr10 32 (by omega), ir9 32 (by omega) (by omega), fr8 32 (by omega),
        dr7 32 (by omega) (by omega), g32]
    exec_block
    all_goals first
      | (config_simp; (try simp only [q33, q34, q35, q32, j33, j34, j35]); omega)
      | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp <;>
      (try simp only [q33, q34, q35, q32, j33, j34, j35]) <;> (try rfl)
    · intro r p1 p2 p3; simp [upd_apply, p1, p2, p3]
  have hw13 := ex13.wb_right
  obtain ⟨e14, k14, ex14, hk14, hm14, hf14, hr14', ho14⟩ :=
    copyMem_exec (P := P) (W := W') hw13
    (by rw [lr13 0 (by omega) (by omega) (by omega), hr12' 0 (by omega) (by omega) (by omega)
          (by omega), jr11 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hr10 0 (by omega), ir9 0 (by omega) (by omega), fr8 0 (by omega),
          dr7 0 (by omega) (by omega), hr16 0 (by omega) (by omega) (by omega), h0])
    (by rw [lr13 1 (by omega) (by omega) (by omega), hr12' 1 (by omega) (by omega) (by omega)
          (by omega), jr11 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hr10 1 (by omega), g1'])
    (by rw [l20, l22]; omega) (by rw [l21, l22]; omega) (by rw [l20, l21, l22]; omega)
  simp only [l20, l21, l22] at hm14 hf14 hk14
  have hw14 := ex14.wb_right
  have hdec : ∀ j, e14.nmem (R2 + j) = (fixBk Bk Gc ++ out).getD j 0 := by
    intro j
    by_cases q1 : j < Lb
    · rw [hf14 _ (by omega), lm13, hm12 j q1, jm11, hbk10 j q1,
        List.getD_append _ _ _ _ (by rw [hlb]; exact q1)]
    · by_cases q2 : j < Lb + out.length
      · rw [show R2 + j = R2 + Lb + (j - Lb) by omega, hm14 _ (by omega), lm13,
          hf12 _ (by omega), jm11, hout, List.getD_append_right _ _ _ _ (by rw [hlb]; omega),
          hlb]
      · rw [hf14 _ (by omega), lm13, hf12 _ (by omega), jm11, hz _ (by omega),
          List.getD_eq_default _ _ (by simp [hlb]; omega)]
  -- 7: the decoder
  obtain ⟨e15, k15, ex15, hk15, m103, m104, mr15, mm15, mo15⟩ :
      ∃ e15 k15, Exec P W' (block [.copyN 103 35, .addN 104 32 34]) e14 e15 k15 ∧ k15 = 2 ∧
        e15.nreg 103 = R2 ∧ e15.nreg 104 = (fixBk Bk Gc ++ out).length ∧
        (∀ r, r ≠ 103 → r ≠ 104 → e15.nreg r = e14.nreg r) ∧ e15.nmem = e14.nmem ∧
        e15.output = e14.output := by
    have q35 : e14.nreg 35 = R2 := by
      rw [hr14' 35 (by omega) (by omega) (by omega) (by omega),
        lr13 35 (by omega) (by omega) (by omega), hr12' 35 (by omega) (by omega) (by omega)
        (by omega), j35]
    have q34 : e14.nreg 34 = out.length := by
      rw [hr14' 34 (by omega) (by omega) (by omega) (by omega),
        lr13 34 (by omega) (by omega) (by omega), hr12' 34 (by omega) (by omega) (by omega)
        (by omega), j34]
    have q32 : e14.nreg 32 = Lb := by
      rw [hr14' 32 (by omega) (by omega) (by omega) (by omega),
        lr13 32 (by omega) (by omega) (by omega), hr12' 32 (by omega) (by omega) (by omega)
        (by omega), jr11 32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hr10 32 (by omega), ir9 32 (by omega) (by omega), fr8 32 (by omega),
        dr7 32 (by omega) (by omega), g32]
    exec_block
    all_goals first
      | (config_simp; (try simp only [q35, q34, q32]); omega)
      | skip
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp <;> (try simp only [q35, q34, q32])
    · simp [hlb, hLb]
    · intro r p1 p2; simp [upd_apply, p1, p2]
  have hw15 := ex15.wb_right
  have hr115 : ∀ r, r < 100 → (r < 20 ∨ 28 < r) → (r < 33 ∨ 35 < r) → (r < 60 ∨ 70 < r) →
      e15.nreg r = e.nreg r := by
    intro r h q1 q2 q3
    rw [mr15 r (by omega) (by omega), hr14' r (by omega) (by omega) (by omega) (by omega),
      lr13 r (by omega) (by omega) (by omega), hr12' r (by omega) (by omega) (by omega)
      (by omega), jr11 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hr10 r (by omega), ir9 r (by omega) (by omega), fr8 r (by omega),
      dr7 r (by omega) (by omega), hr16 r h q1 q3]
  obtain ⟨e16, k16', ex16, hk16, hlt16, n28, n105, nout, nz, nlow, nr16, no16⟩ :=
    callAt_exec (P := P) (W' := W') (e := e15) (cb := cbQ) (L := LQ) hpq
      (by rw [hr115 9 (by omega) (by omega) (by omega) (by omega)]; exact hrq) hLQ hw15
      (by rw [hr115 1 (by omega) (by omega) (by omega) (by omega), h1]) m104
      (fun i hi => by
        rw [mm15, hf14 _ (by omega), lm13, hf12 _ (by omega), jm11, hlow10 _ (by omega),
          im9, flow8 _ (by omega), dm7, hlow6 _ (by omega)]; exact hcq i hi)
      (fun i => by rw [mm15, m103]; exact hdec i)
      (fun x hx => by
        rw [mm15]; rw [m103] at hx
        rw [show x = R2 + (x - R2) by omega, hdec, List.getD_eq_default _ _ (by omega)])
      (by rw [m103]; omega)
      (by rw [m103, hr115 9 (by omega) (by omega) (by omega) (by omega)]; simp [hlb]; omega)
      k16
  rw [m103, hr115 9 (by omega) (by omega) (by omega) (by omega)] at n28 nlow
  simp only [List.length_append, hlb] at n28 nlow
  have hw16 := ex16.wb_right
  -- 8: the result
  obtain ⟨e17, k17, ex17, hk17, o11, o12, o13, or17, om17, oo17⟩ :
      ∃ e17 k17, Exec P W' (block [.copyN 11 28, .subN 12 105 28, .copyN 13 105]) e16 e17 k17 ∧
        k17 = 3 ∧ e17.nreg 11 = e16.nreg 28 ∧ e17.nreg 12 = K.length ∧
        e17.nreg 13 = e16.nreg 28 + K.length ∧
        (∀ r, r ≠ 11 → r ≠ 12 → r ≠ 13 → e17.nreg r = e16.nreg r) ∧ e17.nmem = e16.nmem ∧
        e17.output = e16.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · rw [n105]; omega
    · rw [n105]
    · intro r p1 p2 p3; simp [upd_apply, p1, p2, p3]
  refine ⟨e17, _,
    .seq ex1 (.seq ex2 (.seq ex3 (.seq ex4 (.seq ex5 (.seq ex6 (.seq ex7 (.seq ex8
      (.seq ex9 (.seq ex10 (.seq ex11 (.seq ex12 (.seq ex13 (.seq ex14 (.seq ex15 (.seq ex16
        ex17))))))))))))))), ?_, ?_, hlt16, o12, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hlt10; omega
  · rw [o11, n28]; omega
  · rw [o13, o11]
  · rw [o13, n28]; omega
  · intro i; rw [om17, o11]; exact nout i
  · intro x hx; rw [om17]; exact nz x (by rw [o13] at hx; exact hx)
  · intro x hx
    rw [om17, nlow x (by omega), mm15, hf14 _ (by omega), lm13, hf12 _ (by omega), jm11,
      hlow10 _ (by omega), im9, flow8 _ (by omega), dm7, hlow6 x hx]
  · intro r h q1 q2 q3 q4
    rw [or17 r (by omega) (by omega) (by omega), nr16 r (by omega),
      hr115 r h q2 q3 q4]
  · rw [oo17, no16, mo15, ho14, lo13, ho12, jo11, ho10, io9, fo8, do7, ho6, co5, ho4, ho3, ho2,
      ho1]


/-- The two halves and the answer, once `Gc` is at `r10` and `K` at `r11` (length `r12`). -/
def tailB (cbD LD cbS LS : ℕ) : Stmt :=
  .seq (block [.constN 29 0]) <| .seq (dwPart cbD LD cbS LS) <|
  .seq (block [.copyN 15 14, .constN 29 1]) <| .seq (dwPart cbD LD cbS LS) <|
  .seq (block [.copyN 16 14, .loadN 50 11]) decideB

theorem wordOnly_tailB (cbD LD cbS LS : ℕ) : (tailB cbD LD cbS LS).wordOnly = true := by
  simp [tailB, Stmt.wordOnly, block, Instr.isReal, wordOnly_dwPart, decideB]

set_option maxHeartbeats 2000000 in
theorem tailB_exec {pd ps : Program} {U H A Gc K c₀ c₁ : List ℕ} {a₀ a₁ Wc T3 T4 cbD cbS : ℕ}
    {e : Config} (hpd : pd.IsWord) (hps : ps.IsWord)
    (hEH : ∀ i < H.length, P.data.getD (U.length + i) 0 = H.getD i 0)
    (hEA : ∀ i < A.length, P.data.getD (U.length + H.length + i) 0 = A.getD i 0)
    (rd₀ : RunsWithin pd ⟨dwList H A Gc K 0, fun _ => 0⟩ Wc T3 c₀)
    (rs₀ : RunsWithin ps ⟨c₀, fun _ => 0⟩ Wc T4 [a₀])
    (rd₁ : RunsWithin pd ⟨dwList H A Gc K 1, fun _ => 0⟩ Wc T3 c₁)
    (rs₁ : RunsWithin ps ⟨c₁, fun _ => 0⟩ Wc T4 [a₁])
    (hw : WordsBounded W' e) (h0 : e.nreg 0 = 0) (h1 : e.nreg 1 = 1) (h2 : e.nreg 2 = 2)
    (h5 : e.nreg 5 = U.length) (h6 : e.nreg 6 = H.getD 0 0) (h7 : e.nreg 7 = H.length)
    (h8 : e.nreg 8 = U.length + H.length) (h9 : e.nreg 9 = Wc)
    (h12 : e.nreg 12 = K.length)
    (hHl : H.length = 3 + 2 * H.getD 0 0 + 2 * e.nreg 4) (hAl : A.length = 2 * e.nreg 4)
    (hGc : ∀ i < Gc.length, e.nmem (e.nreg 10 + i) = Gc.getD i 0)
    (hK : ∀ i < K.length, e.nmem (e.nreg 11 + i) = K.getD i 0)
    (hGcR : e.nreg 10 + Gc.length ≤ e.nreg 13) (hKR : e.nreg 11 + K.length ≤ e.nreg 13)
    (hKne : 0 < K.length)
    (hat : ∀ j < e.nreg 4, 2 + A.getD (2 * j) 0 < Gc.length)
    (hfresh : ∀ x, e.nreg 13 ≤ x → e.nmem x = 0)
    (hcd : ∀ i < 4 * pd.length, e.nmem (cbD + i) = (Interp.progWords pd).getD i 0)
    (hcs : ∀ i < 4 * ps.length, e.nmem (cbS + i) = (Interp.progWords ps).getD i 0)
    (hcdR : cbD + 4 * pd.length ≤ e.nreg 13) (hcsR : cbS + 4 * ps.length ≤ e.nreg 13)
    (hinW : ∀ i, P.data.getD i 0 ≤ W') (hEW : U.length + H.length + A.length ≤ W')
    (hGcW : ∀ i, Gc.getD i 0 + 2 ≤ W')
    (hbig : e.nreg 13 + 2 * (H.length + 2 * e.nreg 4 + K.length + Interp.progLit pd +
      Interp.progLit ps + 4 * Wc + 2 * T3 + T4 + 10) ≤ W') (k16 : 16 ≤ W') :
    ∃ e' k, Exec P W' (tailB cbD (Interp.progLit pd) cbS (Interp.progLit ps)) e e' k ∧
      k ≤ 2 * (7 * H.length + 26 * e.nreg 4 + 7 * K.length + 60 * (T3 + T4) + 200) + 30 ∧
      e'.output = e.output ++ [if K.getD 0 0 = 1 ∧ a₀ = 1 ∧ a₁ = 1 then 1 else 0] := by
  obtain ⟨e9, k9, ex9, hk9, x29, xr9, xm9, xo9⟩ :
      ∃ e9 k9, Exec P W' (block [.constN 29 0]) e e9 k9 ∧ k9 = 1 ∧ e9.nreg 29 = 0 ∧
        (∀ r, r ≠ 29 → e9.nreg r = e.nreg r) ∧ e9.nmem = e.nmem ∧ e9.output = e.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, rfl, rfl⟩ <;> config_simp
      intro r q; simp [upd_apply, q]
  have hw9 := ex9.wb_right
  have g : ∀ r, r ≠ 29 → e9.nreg r = e.nreg r := xr9
  obtain ⟨e10, k10, ex10, hk10, p14, p13a, p13b, pz, plow, pr10, po10⟩ :=
    dwPart_exec (P := P) (W' := W') (e := e9) (U := U) (H := H) (A := A) (Gc := Gc) (K := K)
      (neg := 0) (cbD := cbD) (LD := Interp.progLit pd) (cbS := cbS) (LS := Interp.progLit ps)
      hpd hps hEH hEA rd₀ rs₀ le_rfl le_rfl hw9
      ((g 0 (by omega)).trans h0) ((g 1 (by omega)).trans h1) ((g 2 (by omega)).trans h2)
      ((g 5 (by omega)).trans h5) ((g 6 (by omega)).trans h6) ((g 7 (by omega)).trans h7)
      ((g 8 (by omega)).trans h8) ((g 9 (by omega)).trans h9) ((g 12 (by omega)).trans h12)
      x29 (by rw [g 4 (by omega)]; exact hHl) (by rw [g 4 (by omega)]; exact hAl)
      (fun i hi => by rw [g 10 (by omega), xm9]; exact hGc i hi)
      (fun i hi => by rw [g 11 (by omega), xm9]; exact hK i hi)
      (by rw [g 10 (by omega), g 13 (by omega)]; exact hGcR)
      (by rw [g 11 (by omega), g 13 (by omega)]; exact hKR)
      (fun j hj => by rw [g 4 (by omega)] at hj; exact hat j hj)
      (fun x hx => by rw [xm9]; rw [g 13 (by omega)] at hx; exact hfresh x hx)
      (fun i hi => by rw [xm9]; exact hcd i hi) (fun i hi => by rw [xm9]; exact hcs i hi)
      (by rw [g 13 (by omega)]; exact hcdR) (by rw [g 13 (by omega)]; exact hcsR) hinW hEW
      (fun i => by have := hGcW i; omega)
      (by rw [g 13 (by omega), g 4 (by omega)]; omega) k16
  have g4 : e9.nreg 4 = e.nreg 4 := g 4 (by omega)
  have g13 : e9.nreg 13 = e.nreg 13 := g 13 (by omega)
  rw [g4] at hk10 p13b
  rw [g13] at p13a p13b plow
  have hw10 := ex10.wb_right
  obtain ⟨e11, k11, ex11, hk11, y15, y29, yr11, ym11, yo11⟩ :
      ∃ e11 k11, Exec P W' (block [.copyN 15 14, .constN 29 1]) e10 e11 k11 ∧ k11 = 2 ∧
        e11.nreg 15 = a₀ ∧ e11.nreg 29 = 1 ∧
        (∀ r, r ≠ 15 → r ≠ 29 → e11.nreg r = e10.nreg r) ∧ e11.nmem = e10.nmem ∧
        e11.output = e10.output := by
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
      · exact p14
      · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw11 := ex11.wb_right
  have h11r : ∀ r, r < 100 → r ≠ 13 → r ≠ 14 → r ≠ 15 → (r < 20 ∨ 28 < r) → r ≠ 29 →
      (r < 40 ∨ 49 < r) → e11.nreg r = e.nreg r := fun r h q1 q2 q3 q4 q5 q6 => by
    rw [yr11 r q3 q5, pr10 r h q1 q2 q4 q6, g r q5]
  obtain ⟨e12, k12, ex12, hk12, z14, z13a, z13b, zz, zlow, zr12, zo12⟩ :=
    dwPart_exec (P := P) (W' := W') (e := e11) (U := U) (H := H) (A := A) (Gc := Gc) (K := K)
      (neg := 1) (cbD := cbD) (LD := Interp.progLit pd) (cbS := cbS) (LS := Interp.progLit ps)
      hpd hps hEH hEA rd₁ rs₁ le_rfl le_rfl hw11
      ((h11r 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        h0)
      ((h11r 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        h1)
      ((h11r 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        h2)
      ((h11r 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        h5)
      ((h11r 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        h6)
      ((h11r 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        h7)
      ((h11r 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        h8)
      ((h11r 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        h9)
      ((h11r 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans h12) y29
      (by rw [h11r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact hHl)
      (by rw [h11r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact hAl)
      (fun i hi => by
        rw [h11r 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          ym11, plow _ (by omega), xm9]; exact hGc i hi)
      (fun i hi => by
        rw [h11r 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          ym11, plow _ (by omega), xm9]; exact hK i hi)
      (by rw [h11r 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega), yr11 13 (by omega) (by omega)]; omega)
      (by rw [h11r 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega), yr11 13 (by omega) (by omega)]; omega)
      (fun j hj => by
        rw [h11r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)] at hj
        exact hat j hj)
      (fun x hx => by rw [ym11]; rw [yr11 13 (by omega) (by omega)] at hx; exact pz x hx)
      (fun i hi => by rw [ym11, plow _ (by omega), xm9]; exact hcd i hi)
      (fun i hi => by rw [ym11, plow _ (by omega), xm9]; exact hcs i hi)
      (by rw [yr11 13 (by omega) (by omega)]; omega)
      (by rw [yr11 13 (by omega) (by omega)]; omega) hinW hEW
      (fun i => by have := hGcW i; omega)
      (by rw [yr11 13 (by omega) (by omega), h11r 4 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)]; omega) k16
  rw [h11r 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    at hk12
  have hw12 := ex12.wb_right
  obtain ⟨e13, k13, ex13, hk13, u16, u50, ur13, um13, uo13⟩ :
      ∃ e13 k13, Exec P W' (block [.copyN 16 14, .loadN 50 11]) e12 e13 k13 ∧ k13 = 2 ∧
        e13.nreg 16 = a₁ ∧ e13.nreg 50 = K.getD 0 0 ∧
        (∀ r, r ≠ 16 → r ≠ 50 → e13.nreg r = e12.nreg r) ∧ e13.nmem = e12.nmem ∧
        e13.output = e12.output := by
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> config_simp
    · exact z14
    · rw [zr12 11 (by omega) (by omega) (by omega) (by omega) (by omega),
        h11r 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        zlow (e.nreg 11) (by rw [yr11 13 (by omega) (by omega)]; omega), ym11,
        plow (e.nreg 11) (by omega), xm9]
      have := hK 0 hKne; simpa using this
    · intro r q1 q2; simp [upd_apply, q1, q2]
  have hw13 := ex13.wb_right
  obtain ⟨e14, k14, ex14, hk14, out14⟩ := decideB_exec (P := P) (W' := W') hw13
    (by rw [ur13 0 (by omega) (by omega), zr12 0 (by omega) (by omega) (by omega) (by omega)
          (by omega)]
        exact (h11r 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)).trans h0)
    (by rw [ur13 1 (by omega) (by omega), zr12 1 (by omega) (by omega) (by omega) (by omega)
          (by omega)]
        exact (h11r 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)).trans h1)
  have h15 : e13.nreg 15 = a₀ := by
    rw [ur13 15 (by omega) (by omega), zr12 15 (by omega) (by omega) (by omega) (by omega)
      (by omega), y15]
  rw [u16, u50, h15] at out14
  refine ⟨e14, _, .seq ex9 (.seq ex10 (.seq ex11 (.seq ex12 (.seq ex13 ex14)))), ?_, ?_⟩
  · omega
  · rw [out14, uo13, zo12, yo11, po10, xo9]

/-- `r9 := r9 * r38 ^ r37`, counting in `r36` (from `0`). -/
def powLoop : Stmt := .whileLtN 36 37 (block [.mulN 9 9 38, .addN 36 36 1])

theorem powLoop_exec {e : Config} (hw : WordsBounded W' e) (h1 : e.nreg 1 = 1)
    (h36 : e.nreg 36 = 0) (h38 : 1 ≤ e.nreg 38)
    (hb : e.nreg 9 * e.nreg 38 ^ e.nreg 37 ≤ W') (hk : e.nreg 37 ≤ W') :
    ∃ e' k, Exec P W' powLoop e e' k ∧ k ≤ 4 * e.nreg 37 + 2 ∧
      e'.nreg 9 = e.nreg 9 * e.nreg 38 ^ e.nreg 37 ∧
      (∀ r, r ≠ 9 → r ≠ 36 → e'.nreg r = e.nreg r) ∧ e'.nmem = e.nmem ∧
      e'.output = e.output := by
  let I : Config → Prop := fun c => WordsBounded W' c ∧ c.nreg 36 ≤ e.nreg 37 ∧
    c.nreg 9 = e.nreg 9 * e.nreg 38 ^ c.nreg 36 ∧
    (∀ r, r ≠ 9 → r ≠ 36 → c.nreg r = e.nreg r) ∧ c.nmem = e.nmem ∧ c.output = e.output
  have hI0 : I e := ⟨hw, by omega, by rw [h36]; simp, fun _ _ _ => rfl, rfl, rfl⟩
  obtain ⟨c', k, ex, ⟨-, hle, h9, hr, hm, ho⟩, hexit, hk'⟩ := Exec.whileLtN_potential (P := P)
    (W := W') (a := 36) (b := 37) (body := block [.mulN 9 9 38, .addN 36 36 1]) I
    (fun c => 4 * (e.nreg 37 - c.nreg 36)) (fun c h => h.1)
    (fun c hI ht => by
      obtain ⟨hwc, hle, h9, hr, hm, ho⟩ := hI
      have r37 := hr 37 (by omega) (by omega)
      have r38 := hr 38 (by omega) (by omega)
      have r1 := hr 1 (by omega) (by omega)
      rw [r37] at ht
      have hpow : e.nreg 9 * e.nreg 38 ^ (c.nreg 36 + 1) ≤ W' :=
        le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h38 (by omega))) hb
      have hw := hwc
      exec_block
      · config_simp; rw [h9, r38, Nat.mul_assoc, ← pow_succ]; exact hpow
      · config_simp; rw [r1]; omega
      · refine ⟨⟨‹_›, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> config_simp
        · rw [r1]; omega
        · rw [r1, h1, h9, r38, pow_succ, Nat.mul_assoc]
        · intro r q1 q2; simp only [upd_apply, q1, q2, ite_false]; exact hr r q1 q2
        · exact hm
        · exact ho
        · rw [r1]; omega) hI0
  have : c'.nreg 36 = e.nreg 37 := by rw [hr 37 (by omega) (by omega)] at hexit; omega
  refine ⟨c', k, ex, by rw [h36] at hk'; omega, by rw [h9, this], hr, hm, ho⟩

end part

end Single

end ClarFries
