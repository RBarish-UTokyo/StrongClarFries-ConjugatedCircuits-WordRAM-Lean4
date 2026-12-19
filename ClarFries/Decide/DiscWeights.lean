module

public import ClarFries.Decide.Common

/-!
# The discordance weights on the machine (the glue between matching and search)

The bipartite decision runs Hopcroft–Karp on the code of the graph, then two searches
on the code of the discordance digraph of the Kekulé structure found. The second code is the
code of the faces with one weight word per dart slot, the weight being `1` iff the dart is
discordant. The program `DW.dw` of this file computes those weights from the output of
Hopcroft–Karp. Its input is

`[F, S, flags (F words), offsets (F + 1 words), (tgt₀, c₀), …, (tgt_{S-1}, c_{S-1}),
  (t₀, h₀), …, (t_{S-1}, h_{S-1}), b, μ₀, μ₁, …]`:

the code of the faces in which the weight word `cᵢ` of slot `i` is a colour bit, followed by the
numbers `tᵢ`, `hᵢ` of the tail and head atoms of the dart of slot `i`, followed by the output
`[b] ++ μ` of Hopcroft–Karp. The program prints the same code with the weight `cᵢ` replaced by
`(ιᵢ + cᵢ) mod 2`, where `ιᵢ = 1` iff `μ (tᵢ) = hᵢ + 1`, i.e. iff the bond of slot `i` is double
(`DW.dw_runsWithin`, within `5 (3 + 2 F) + 25 S + 19` steps).

## Main results

* `ClarFries.DW.dw_runsWithin`: correctness and cost of the program.
-/

@[expose] public section

namespace ClarFries

namespace DW

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset Code

/-! ### The input -/

/-- The number of words before the slot pairs: header, flags and offsets. -/
def hd (d : List ℕ) : ℕ := 3 + 2 * nv d

/-- The start of the atom pairs. -/
def la (d : List ℕ) : ℕ := hd d + 2 * ns d

/-- The start of the mate array (after the answer word of the matching). -/
def mb (d : List ℕ) : ℕ := la d + 2 * ns d + 1

/-- The tail atom, the head atom and the colour bit of slot `i`. -/
def tl (d : List ℕ) (i : ℕ) : ℕ := word d (la d + 2 * i)
def hh (d : List ℕ) (i : ℕ) : ℕ := word d (la d + 2 * i + 1)
def cb (d : List ℕ) (i : ℕ) : ℕ := word d (hd d + 2 * i + 1)

/-- The bond of slot `i` is double: the mate of its tail is its head. -/
def ind (d : List ℕ) (i : ℕ) : ℕ := if word d (mb d + tl d i) = hh d i + 1 then 1 else 0

/-- The new weight of slot `i`. -/
def ow (d : List ℕ) (i : ℕ) : ℕ := (ind d i + cb d i) % 2

/-- Word `j` of the slot part of the output. -/
def sw (d : List ℕ) (j : ℕ) : ℕ := if j % 2 = 0 then word d (hd d + j) else ow d (j / 2)

/-- The output: the head of the input, then target and new weight for every slot. -/
def dout (d : List ℕ) : List ℕ :=
  (List.range (hd d)).map (word d) ++ (List.range (2 * ns d)).map (sw d)

/-- Well-formed inputs. -/
structure DEnc (d : List ℕ) (W : ℕ) : Prop where
  word_le : ∀ i, word d i ≤ W
  size : mb d + 1 ≤ W
  tl_le : ∀ i < ns d, mb d + tl d i ≤ W
  hh_lt : ∀ i < ns d, hh d i + 1 ≤ W
  cb_lt : ∀ i < ns d, cb d i + 1 ≤ W

/-! ### The program -/

/-- Set up: `r1 = 1`, `r2 = 2`, `r3 = F`, `r4 = S`, `r5 = 3 + 2F`, `r7 = 3 + 2F + 2S`,
`r8 = 3 + 2F + 4S + 1`, `r10 = r11 = 0`. -/
def dsetup : Stmt := block [.constN 1 1, .constN 2 2, .readIn 3 0, .readIn 4 1, .constN 6 3,
  .mulN 5 3 2, .addN 5 5 6, .mulN 7 4 2, .addN 7 7 5, .mulN 8 4 2, .addN 8 8 7, .addN 8 8 1,
  .copyN 10 0, .copyN 11 0]

/-- Copy input word `r10`. -/
def dcopy : Stmt := block [.readIn 12 10, .outN 12, .addN 10 10 1]

/-- Print the target and the new weight of slot `r11`. -/
def dslot : Stmt := block [.mulN 13 11 2, .addN 14 5 13, .readIn 15 14, .outN 15,
  .addN 14 14 1, .readIn 16 14, .addN 14 7 13, .readIn 17 14, .addN 14 14 1, .readIn 18 14,
  .addN 14 8 17, .readIn 19 14, .addN 18 18 1, .subN 20 19 18, .subN 21 18 19, .addN 20 20 21,
  .subN 21 20 1, .subN 21 20 21, .subN 21 1 21, .addN 21 21 16, .modN 21 21 2, .outN 21,
  .addN 11 11 1]

/-- **The discordance weights.** -/
def dw : Stmt := .seq dsetup (.seq (.whileLtN 10 5 dcopy) (.whileLtN 11 4 dslot))

/-! ### Correctness and cost -/

/-- The constant registers of `dw`. -/
def DRegs (d : List ℕ) (c : Config) : Prop :=
  c.nreg 0 = 0 ∧ c.nreg 1 = 1 ∧ c.nreg 2 = 2 ∧ c.nreg 4 = ns d ∧ c.nreg 5 = hd d ∧
    c.nreg 7 = la d ∧ c.nreg 8 = mb d

/-- The state of the copying loop. -/
structure IA (d : List ℕ) (W : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  regs : DRegs d c
  r10 : c.nreg 10 ≤ hd d
  r11 : c.nreg 11 = 0
  out : c.output = (List.range (c.nreg 10)).map (word d)

/-- The state of the slot loop. -/
structure IB (d : List ℕ) (W : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  regs : DRegs d c
  r11 : c.nreg 11 ≤ ns d
  out : c.output = (List.range (hd d)).map (word d) ++ (List.range (2 * c.nreg 11)).map (sw d)

section dw
variable {d : List ℕ} {W : ℕ}

theorem dregs_of {c c' : Config} (hR : DRegs d c)
    (h : ∀ x, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 7 ∨ x = 8 →
      c'.nreg x = c.nreg x) : DRegs d c' := by
  obtain ⟨h0, h1, h2, h4, h5, h7, h8⟩ := hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h _ (by omega)] <;> assumption

/-- The slot part of the output grows by one slot. -/
theorem sw_succ (k : ℕ) : (List.range (2 * (k + 1))).map (sw d) =
    (List.range (2 * k)).map (sw d) ++ [word d (hd d + 2 * k), ow d k] := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.range_succ, List.range_succ]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append, List.append_cancel_left_eq, List.cons.injEq, and_true]
  unfold sw
  refine ⟨?_, ?_⟩
  · simp
  · rw [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]; simp

/-- The double-bond test by truncated subtraction. -/
theorem ind_arith (m h : ℕ) :
    1 - ((m - (h + 1) + (h + 1 - m)) - ((m - (h + 1) + (h + 1 - m)) - 1)) =
      if m = h + 1 then 1 else 0 := by
  split_ifs with hm <;> omega

theorem dcopy_exec (he : DEnc d W) (c : Config) (hI : IA d W c) (hlt : c.nreg 10 < c.nreg 5) :
    ∃ c' k, Exec (inp d) W dcopy c c' k ∧ IA d W c' ∧
      (hd d - c'.nreg 10) * 5 + k + 2 ≤ (hd d - c.nreg 10) * 5 := by
  have hc := hI.wb
  have hW := he.size
  obtain ⟨h0, h1, h2, h4, h5, h7, h8⟩ := hI.regs
  rw [h5] at hlt
  have hmb : hd d ≤ mb d := by unfold mb la; omega
  unfold dcopy
  exec_block
  any_goals exact he.word_le _
  any_goals (config_simp; rw [h1]; omega)
  refine ⟨⟨‹_›, dregs_of hI.regs fun x hx => ?_, by config_simp; rw [h1]; omega,
    by config_simp; exact hI.r11, ?_⟩, ?_⟩
  · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · config_simp
    rw [h1, hI.out, List.range_succ, List.map_append]; rfl
  · config_simp; rw [h1]; omega

theorem dslot_exec (he : DEnc d W) (c : Config) (hI : IB d W c) (hlt : c.nreg 11 < c.nreg 4) :
    ∃ c' k, Exec (inp d) W dslot c c' k ∧ IB d W c' ∧
      (ns d - c'.nreg 11) * 25 + k + 2 ≤ (ns d - c.nreg 11) * 25 := by
  have hc := hI.wb
  have hW := he.size
  obtain ⟨h0, h1, h2, h4, h5, h7, h8⟩ := hI.regs
  rw [h4] at hlt
  set i := c.nreg 11 with hi
  have htl := he.tl_le i hlt
  have hhh := he.hh_lt i hlt
  have hcb := he.cb_lt i hlt
  have hla : la d = hd d + 2 * ns d := rfl
  have hmb : mb d = la d + 2 * ns d + 1 := rfl
  have hT : (inp d).data.getD (c.nreg 5 + c.nreg 11 * c.nreg 2) 0 = word d (hd d + 2 * i) := by
    simp only [inp, word, h5, h2, hi]; congr 1; ring
  have hC : (inp d).data.getD (c.nreg 5 + c.nreg 11 * c.nreg 2 + c.nreg 1) 0 = cb d i := by
    simp only [inp, word, cb, h5, h2, h1, hi]; congr 1; ring
  have hTl : (inp d).data.getD (c.nreg 7 + c.nreg 11 * c.nreg 2) 0 = tl d i := by
    simp only [inp, word, tl, h7, h2, hi]; congr 1; ring
  have hHh : (inp d).data.getD (c.nreg 7 + c.nreg 11 * c.nreg 2 + c.nreg 1) 0 = hh d i := by
    simp only [inp, word, hh, h7, h2, h1, hi]; congr 1; ring
  have hM : (inp d).data.getD (c.nreg 8 + tl d i) 0 = word d (mb d + tl d i) := by
    simp only [inp, word, h8]
  have hwM := he.word_le (mb d + tl d i)
  have hwT := he.word_le (hd d + 2 * i)
  have hwTl : tl d i ≤ W := he.word_le _
  unfold dslot
  exec_block
  any_goals exact he.word_le _
  any_goals
    config_simp
    try simp only [hT, hC, hTl, hHh, hM] at *
    try simp only [h1, h2, h5, h7, h8] at *
    try simp only [inp] at *
    omega
  refine ⟨⟨‹_›, dregs_of hI.regs fun x hx => ?_, by config_simp; rw [h1]; omega, ?_⟩, ?_⟩
  · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · config_simp
    simp only [hT, hC, hTl, hHh, hM]
    rw [h1, h2, hI.out, sw_succ, ind_arith]
    simp only [List.append_assoc, List.cons_append, List.nil_append, ow, ind]
    rfl
  · config_simp; rw [h1]; omega

/-- **The discordance weights on the machine.** -/
theorem dw_exec (he : DEnc d W) :
    ∃ c' k, Exec (inp d) W dw initConfig c' k ∧ c'.output = dout d ∧
      k ≤ 5 * hd d + 25 * ns d + 18 := by
  have hW := he.size
  have hmb : mb d = hd d + 4 * ns d + 1 := by unfold mb la; omega
  have hw0 : WordsBounded W initConfig := ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  have e₁ : ∃ c₁ k₁, Exec (inp d) W dsetup initConfig c₁ k₁ ∧ IA d W c₁ ∧ k₁ = 14 := by
    unfold dsetup
    exec_block
    any_goals exact he.word_le _
    any_goals
      config_simp
      try simp only [inp, hd, la, mb, nv, ns, word, initConfig] at *
      omega
    refine ⟨⟨‹_›, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, rfl⟩
    all_goals config_simp
    any_goals rfl
    any_goals (simp only [inp, hd, la, mb, nv, ns, word]; ring)
    all_goals (simp [initConfig])
  obtain ⟨c₁, k₁, e₁, hC₁, rfl⟩ := e₁
  obtain ⟨c₂, k₂, e₂, hC₂, hn₂, hk₂⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 10)
    (b := 5) (body := dcopy) (IA d W) (fun c => (hd d - c.nreg 10) * 5)
    (fun c h => h.wb) (fun c hc hlt => dcopy_exec he c hc hlt) hC₁
  have h10 : c₂.nreg 10 = hd d := by
    have := hC₂.r10; rw [hC₂.regs.2.2.2.2.1] at hn₂; omega
  have hB : IB d W c₂ := ⟨hC₂.wb, hC₂.regs, by rw [hC₂.r11]; omega, by
    rw [hC₂.out, h10, hC₂.r11]; simp⟩
  obtain ⟨c₃, k₃, e₃, hC₃, hn₃, hk₃⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 11)
    (b := 4) (body := dslot) (IB d W) (fun c => (ns d - c.nreg 11) * 25)
    (fun c h => h.wb) (fun c hc hlt => dslot_exec he c hc hlt) hB
  have h11 : c₃.nreg 11 = ns d := by
    have := hC₃.r11; rw [hC₃.regs.2.2.2.1] at hn₃; omega
  refine ⟨c₃, _, .seq e₁ (.seq e₂ e₃), by rw [hC₃.out, h11]; rfl, ?_⟩
  have := Nat.sub_le (hd d) (c₁.nreg 10)
  have := Nat.sub_le (ns d) (c₂.nreg 11)
  omega

/-- **The discordance weights**: the compiled program halts within `5 (3 + 2F) + 25 S + 19`
steps and prints the head of its input followed by the target and the new weight
`(ι + c) mod 2` of every slot. -/
theorem dw_runsWithin (he : DEnc d W) :
    RunsWithin (compile dw 0 ++ [Instr.halt]) (inp d) W (5 * hd d + 25 * ns d + 19) (dout d) := by
  obtain ⟨c', k, e, hout, hk⟩ := dw_exec he
  obtain ⟨k', hk', h1, h2⟩ := runsWithin_of_exec_output e hout
  exact ⟨k', by omega, h1, h2⟩

end dw

end DW

end ClarFries
