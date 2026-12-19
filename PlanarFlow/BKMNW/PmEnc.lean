module

public import PlanarFlow.BKMNW.PmNet
public import WordRAM.Programs.Tactics

/-!
# The encoder of the matching network on the machine

`PmP.encP` reads a plane bipartite graph in the encoding of `PlanarFlow/Spec.lean`
(`PmP.PmIn d`) and prints the matching network `PmP.penc d` (`PlanarFlow/BKMNW/PmNet.lean`):

1. for every dart `i`, `mem[tl i] := i`, so that `mem[v]` is the last dart leaving `v`
   (`PmP.eD`);
2. the header `[2K, F, N + 2K]`;
3. for every dart its five words, the next dart redirected into the pendant edge at its head
   when it is the dart before which that edge is drawn (by arithmetic on the comparison);
4. the ten words of the two darts of every pendant edge;
5. the supplies and demands, `0` for the vertices of the input and the colours for their
   pendant neighbours.

* `PmP.encP_runsWithin`: **the encoder within `40 N + 42 K + 30` steps** on natural words, for
  any word size `W ≥ 5 (N + 2K) + 8` at least the words of the input.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PlanarFlow

namespace BKMNW

namespace PmP

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset Feas

/-! ### The program -/

/-- Set up: `r1 = 1`, `r2 = 2`, `r6 = 5`, `r8 = 3`, `r3 = K`, `r4 = F`, `r5 = N`,
`r9 = 5N + 3`, `r11 = 2K`, `r10 = N + 2K`, `r7 = 0`. -/
def eSetup : Stmt := block [.constN 1 1, .constN 2 2, .constN 6 5, .constN 8 3, .readIn 3 0,
  .readIn 4 1, .readIn 5 2, .mulN 9 5 6, .addN 9 9 8, .mulN 11 3 2, .addN 10 5 11, .copyN 7 0]

/-- `mem[tl i] := i` for the dart `i = r7`. -/
def eLast : Stmt := block [.mulN 12 7 6, .addN 12 12 8, .readIn 13 12, .storeN 13 7,
  .addN 7 7 1]

/-- The header. -/
def eHead : Stmt := block [.outN 11, .outN 4, .outN 10, .copyN 7 0]

/-- The five words of the dart `i = r7`. -/
def eDart : Stmt := block [.mulN 12 7 6, .addN 12 12 8, .readIn 13 12, .outN 13,
  .addN 12 12 1, .readIn 14 12, .outN 14, .addN 12 12 1, .readIn 15 12, .outN 15,
  .addN 12 12 1, .readIn 16 12, .mulN 17 14 6, .addN 17 17 8, .readIn 18 17, .loadN 19 18,
  .subN 20 16 19, .subN 21 19 16, .addN 20 20 21, .subN 21 1 20, .mulN 22 18 2,
  .addN 22 22 5, .mulN 22 22 21, .mulN 23 16 21, .addN 24 16 22, .subN 24 24 23, .outN 24,
  .addN 12 12 1, .readIn 25 12, .outN 25, .addN 7 7 1]

/-- The ten words of the pendant edge of `v = r7`. -/
def ePend : Stmt := block [.mulN 12 7 2, .addN 12 12 5, .addN 13 12 1, .loadN 14 7,
  .mulN 15 14 6, .addN 15 15 8, .addN 15 15 2, .readIn 16 15, .mulN 17 7 2, .addN 17 17 9,
  .readIn 18 17, .addN 17 17 1, .readIn 19 17, .addN 20 3 7, .outN 7, .outN 13, .outN 16,
  .outN 13, .outN 19, .outN 20, .outN 12, .outN 16, .outN 14, .outN 18, .addN 7 7 1]

/-- The two words of an input vertex. -/
def eZero : Stmt := block [.outN 0, .outN 0, .addN 7 7 1]

/-- The two words of the pendant neighbour of `v = r7`. -/
def eCol : Stmt := block [.mulN 17 7 2, .addN 17 17 9, .readIn 18 17, .outN 18, .addN 17 17 1,
  .readIn 19 17, .outN 19, .addN 7 7 1]

/-- Reset the loop counter. -/
def eReset : Stmt := .instr (.copyN 7 0)

/-- **The encoder.** -/
def enc : Stmt :=
  .seq eSetup (.seq (.whileLtN 7 5 eLast) (.seq eHead (.seq (.whileLtN 7 5 eDart)
    (.seq eReset (.seq (.whileLtN 7 3 ePend) (.seq eReset (.seq (.whileLtN 7 3 eZero)
      (.seq eReset (.whileLtN 7 3 eCol)))))))))

/-- The compiled encoder. -/
def encP : Program := compile enc 0 ++ [Instr.halt]

/-! ### The words of the network, in the order printed -/

section words

variable {d : List ℕ}

theorem pw_dart {i r : ℕ} (hi : i < pnd d) (hr : r < 5) : pw d (3 + 5 * i + r) = dW d i r := by
  rw [pw, iteF (by omega), iteF (by omega), iteF (by omega), iteT (by omega)]
  congr 1 <;> omega

theorem pw_vert {v r : ℕ} (_hv : v < 2 * nv d) (hr : r < 2) :
    pw d (3 + 5 * pnd d + 2 * v + r) = vW d v r := by
  rw [pw, iteF (by omega), iteF (by omega), iteF (by omega), iteF (by omega)]
  congr 1 <;> omega

theorem range_map_add (f : ℕ → ℕ) (m k : ℕ) :
    (List.range (m + k)).map f = (List.range m).map f ++ (List.range k).map (fun j => f (m + j)) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

theorem dW_lt (i r : ℕ) (hi : i < nd d) :
    dW d i r = (if r = 0 then tl d i else if r = 1 then rv d i else if r = 2 then fc d i
      else if r = 3 then nxP d i else cp d i) := by
  rw [dW, iteT hi]

theorem dW_t (v r : ℕ) :
    dW d (nd d + 2 * v) r = (if r = 0 then v else if r = 1 then nd d + 2 * v + 1
      else if r = 2 then fc d (eD d v) else if r = 3 then nd d + 2 * v + 1 else bn d v) := by
  rw [dW, iteF (by omega), iteT (by omega)]
  have e : (nd d + 2 * v - nd d) / 2 = v := by omega
  rw [e]

theorem dW_f (v r : ℕ) :
    dW d (nd d + 2 * v + 1) r = (if r = 0 then nv d + v else if r = 1 then nd d + 2 * v
      else if r = 2 then fc d (eD d v) else if r = 3 then eD d v else bp d v) := by
  rw [dW, iteF (by omega), iteF (by omega)]
  have e : (nd d + 2 * v + 1 - nd d) / 2 = v := by omega
  rw [e, show nd d + 2 * v + 1 - 1 = nd d + 2 * v by omega]

theorem ind_eq (a b : ℕ) : 1 - (a - b + (b - a)) = if a = b then 1 else 0 := by
  split_ifs <;> omega

theorem eK_succ (k v : ℕ) : eK d (k + 1) v = if tl d k = v then k else eK d k v := rfl

end words

/-! ### Correctness and cost -/

/-- The constant registers of the encoder. -/
def ERegs (d : List ℕ) (c : Config) : Prop :=
  c.nreg 0 = 0 ∧ c.nreg 1 = 1 ∧ c.nreg 2 = 2 ∧ c.nreg 3 = nv d ∧ c.nreg 4 = nf d ∧
    c.nreg 5 = nd d ∧ c.nreg 6 = 5 ∧ c.nreg 8 = 3 ∧ c.nreg 9 = 5 * nd d + 3 ∧
    c.nreg 10 = pnd d ∧ c.nreg 11 = 2 * nv d

theorem eregs_of {d : List ℕ} {c c' : Config} (hR : ERegs d c)
    (h : ∀ x, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨
      x = 11 → c'.nreg x = c.nreg x) : ERegs d c' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩ := hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h _ (by omega)] <;> assumption

/-- The input of the encoder is well formed for the word bound `W`. -/
structure EIn (d : List ℕ) (W : ℕ) : Prop where
  pm : PmIn d
  word_le : ∀ i, word d i ≤ W
  size : 5 * pnd d + 8 ≤ W

/-- The state of the first loop. -/
structure IA (d : List ℕ) (W : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  regs : ERegs d c
  r7 : c.nreg 7 ≤ nd d
  mem : ∀ v, c.nmem v = eK d (c.nreg 7) v
  out : c.output = []

/-- The state of the dart loop. -/
structure IB (d : List ℕ) (W : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  regs : ERegs d c
  r7 : c.nreg 7 ≤ nd d
  mem : ∀ v, c.nmem v = eD d v
  out : c.output = (List.range (3 + 5 * c.nreg 7)).map (pw d)

/-- The state of the pendant loop. -/
structure IC (d : List ℕ) (W : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  regs : ERegs d c
  r7 : c.nreg 7 ≤ nv d
  mem : ∀ v, c.nmem v = eD d v
  out : c.output = (List.range (3 + 5 * nd d + 10 * c.nreg 7)).map (pw d)

/-- The state of the vertex loops (`off = 0` for the input vertices, `nv d` for their pendant
neighbours). -/
structure ID (d : List ℕ) (W : ℕ) (off : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  regs : ERegs d c
  r7 : c.nreg 7 ≤ nv d
  out : c.output = (List.range (3 + 5 * pnd d + 2 * off + 2 * c.nreg 7)).map (pw d)

section enc

variable {d : List ℕ} {W : ℕ}

theorem eLast_exec (he : EIn d W) (c : Config) (hI : IA d W c) (hlt : c.nreg 7 < c.nreg 5) :
    ∃ c' k, Exec (inp d) W eLast c c' k ∧ IA d W c' ∧
      (nd d - c'.nreg 7) * 7 + k + 2 ≤ (nd d - c.nreg 7) * 7 := by
  have hc := hI.wb
  have hW := he.size
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩ := hI.regs
  rw [h5] at hlt
  set i := c.nreg 7 with hi
  have hp : pnd d = nd d + 2 * nv d := rfl
  have htl := he.pm.wf.tl_lt i hlt
  have hT : (inp d).data.getD (c.nreg 7 * c.nreg 6 + c.nreg 8) 0 = tl d i := by
    simp only [inp, tl, word, h6, h8, hi]
  unfold eLast
  exec_block
  any_goals exact he.word_le _
  any_goals (config_simp; try simp only [h1, h6, h8] at *; omega)
  refine ⟨⟨‹_›, eregs_of hI.regs fun x hx => ?_, by config_simp; rw [h1]; omega,
    fun v => ?_, by config_simp; exact hI.out⟩, ?_⟩
  · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · config_simp
    rw [hT, h1, eK_succ]; simp only [upd]
    by_cases hv : v = tl d i
    · rw [iteT hv, iteT hv.symm]
    · rw [iteF hv, iteF (Ne.symm hv), hI.mem]
  · config_simp; rw [h1]; omega

theorem eDart_exec (he : EIn d W) (c : Config) (hI : IB d W c) (hlt : c.nreg 7 < c.nreg 5) :
    ∃ c' k, Exec (inp d) W eDart c c' k ∧ IB d W c' ∧
      (nd d - c'.nreg 7) * 33 + k + 2 ≤ (nd d - c.nreg 7) * 33 := by
  have hc := hI.wb
  have hW := he.size
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩ := hI.regs
  rw [h5] at hlt
  have hp : pnd d = nd d + 2 * nv d := rfl
  have wf := he.pm.wf
  have hrv := wf.rv_lt _ hlt
  have hnx := wf.nx_lt _ hlt
  have hhd : hdW d (c.nreg 7) < nv d := wf.tl_lt _ hrv
  have heD := (eD_spec he.pm hhd).1
  have hT : (inp d).data.getD (c.nreg 7 * 5 + 3) 0 = tl d (c.nreg 7) := by
    simp only [inp, tl, word]
  have hR : (inp d).data.getD (c.nreg 7 * 5 + 3 + 1) 0 = rv d (c.nreg 7) := by
    simp only [inp, rv, word]
  have hF : (inp d).data.getD (c.nreg 7 * 5 + 3 + 1 + 1) 0 = fc d (c.nreg 7) := by
    simp only [inp, fc, word]
  have hN : (inp d).data.getD (c.nreg 7 * 5 + 3 + 1 + 1 + 1) 0 = nx d (c.nreg 7) := by
    simp only [inp, nx, word]
  have hC : (inp d).data.getD (c.nreg 7 * 5 + 3 + 1 + 1 + 1 + 1) 0 = cp d (c.nreg 7) := by
    simp only [inp, cp, word]
  have hH : (inp d).data.getD (rv d (c.nreg 7) * 5 + 3) 0 = hdW d (c.nreg 7) := by
    simp only [inp, hdW, tl, word]
  have hM : c.nmem (hdW d (c.nreg 7)) = eD d (hdW d (c.nreg 7)) := hI.mem _
  have htl := wf.tl_lt _ hlt
  have hwF : fc d (c.nreg 7) ≤ W := he.word_le _
  have hwC : cp d (c.nreg 7) ≤ W := he.word_le _
  unfold eDart
  exec_block
  all_goals try
    (config_simp
     try simp only [h1, h2, h5, h6, h8]
     try simp only [hT, hR, hF, hN, hC, hH, hM]
     first | omega | (simp only [ind_eq, mul_ite, mul_one, mul_zero]; split_ifs <;> omega))
  rename_i hfin
  refine ⟨⟨hfin, eregs_of hI.regs fun x hx => ?_, ?_, fun v => ?_, ?_⟩, ?_⟩
  · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · config_simp; rw [h1]; omega
  · config_simp; exact hI.mem v
  · config_simp
    simp only [h1, h2, h5, h6, h8]
    simp only [hT, hR, hF, hN, hC, hH, hM]
    rw [hI.out, show 3 + 5 * (c.nreg 7 + 1) = (3 + 5 * c.nreg 7) + 5 by ring,
      range_map_add (pw d) (3 + 5 * c.nreg 7) 5,
      show List.range 5 = [0, 1, 2, 3, 4] from rfl]
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    have hi' : c.nreg 7 < pnd d := by omega
    rw [pw_dart hi' (by omega : 0 < 5), pw_dart hi' (by omega : 1 < 5),
      pw_dart hi' (by omega : 2 < 5), pw_dart hi' (by omega : 3 < 5),
      pw_dart hi' (by omega : 4 < 5), dW_lt _ _ hlt, dW_lt _ _ hlt, dW_lt _ _ hlt,
      dW_lt _ _ hlt, dW_lt _ _ hlt]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
      List.append_cancel_left_eq, List.cons.injEq, and_true, true_and, ind_eq, mul_ite, mul_one,
      mul_zero]
    unfold nxP
    split_ifs <;> omega
  · config_simp; rw [h1]; omega

theorem ePend_exec (he : EIn d W) (c : Config) (hI : IC d W c) (hlt : c.nreg 7 < c.nreg 3) :
    ∃ c' k, Exec (inp d) W ePend c c' k ∧ IC d W c' ∧
      (nv d - c'.nreg 7) * 27 + k + 2 ≤ (nv d - c.nreg 7) * 27 := by
  have hc := hI.wb
  have hW := he.size
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩ := hI.regs
  rw [h3] at hlt
  have hp : pnd d = nd d + 2 * nv d := rfl
  have heD := (eD_spec he.pm hlt).1
  have hM : c.nmem (c.nreg 7) = eD d (c.nreg 7) := hI.mem _
  have hFE : (inp d).data.getD (eD d (c.nreg 7) * 5 + 3 + 2) 0 = fc d (eD d (c.nreg 7)) := by
    simp only [inp, fc, word]
  have hBP : (inp d).data.getD (c.nreg 7 * 2 + (5 * nd d + 3)) 0 = bp d (c.nreg 7) := by
    simp only [inp, bp, word]; congr 1; ring
  have hBN : (inp d).data.getD (c.nreg 7 * 2 + (5 * nd d + 3) + 1) 0 = bn d (c.nreg 7) := by
    simp only [inp, bn, word]; congr 1; ring
  have hwF : fc d (eD d (c.nreg 7)) ≤ W := he.word_le _
  have hbp := bp_le he.pm (c.nreg 7)
  have hbn := bn_le he.pm (c.nreg 7)
  unfold ePend
  exec_block
  all_goals try
    (config_simp
     try simp only [h1, h2, h3, h5, h6, h8, h9]
     try simp only [hM, hFE, hBP, hBN]
     omega)
  rename_i hfin
  refine ⟨⟨hfin, eregs_of hI.regs fun x hx => ?_, ?_, fun v => ?_, ?_⟩, ?_⟩
  · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · config_simp; rw [h1]; omega
  · config_simp; exact hI.mem v
  · config_simp
    simp only [h1, h2, h3, h5, h6, h8, h9]
    simp only [hM, hFE, hBP, hBN]
    rw [hI.out, show 3 + 5 * nd d + 10 * (c.nreg 7 + 1) = (3 + 5 * nd d + 10 * c.nreg 7) + 10 by
        ring, range_map_add (pw d) (3 + 5 * nd d + 10 * c.nreg 7) 10,
      show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    have ht : nd d + 2 * c.nreg 7 < pnd d := by omega
    have hf : nd d + 2 * c.nreg 7 + 1 < pnd d := by omega
    have e : ∀ j < 5, pw d (3 + 5 * nd d + 10 * c.nreg 7 + j) = dW d (nd d + 2 * c.nreg 7) j :=
      fun j hj => by rw [← pw_dart ht hj]; congr 1; ring
    have e' : ∀ j < 5, pw d (3 + 5 * nd d + 10 * c.nreg 7 + (5 + j)) =
        dW d (nd d + 2 * c.nreg 7 + 1) j :=
      fun j hj => by rw [← pw_dart hf hj]; congr 1; ring
    rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
      e' 0 (by omega), e' 1 (by omega), e' 2 (by omega), e' 3 (by omega), e' 4 (by omega)]
    rw [dW_t, dW_t, dW_t, dW_t, dW_t, dW_f, dW_f, dW_f, dW_f, dW_f]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
      List.append_cancel_left_eq, List.cons.injEq, and_true, true_and]
    omega
  · config_simp; rw [h1]; omega

theorem eZero_exec (c : Config) (hI : ID d W 0 c) (hlt : c.nreg 7 < c.nreg 3) :
    ∃ c' k, Exec (inp d) W eZero c c' k ∧ ID d W 0 c' ∧
      (nv d - c'.nreg 7) * 5 + k + 2 ≤ (nv d - c.nreg 7) * 5 := by
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩ := hI.regs
  rw [h3] at hlt
  have hW : c.nreg 7 + 1 ≤ W := by have := hc.1 3; omega
  unfold eZero
  exec_block
  all_goals try (config_simp; try simp only [h1]; omega)
  rename_i hfin
  refine ⟨⟨hfin, eregs_of hI.regs fun x hx => ?_, ?_, ?_⟩, ?_⟩
  · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · config_simp; rw [h1]; omega
  · config_simp
    simp only [h0, h1]
    rw [hI.out, show 3 + 5 * pnd d + 2 * 0 + 2 * (c.nreg 7 + 1) =
        (3 + 5 * pnd d + 2 * 0 + 2 * c.nreg 7) + 2 by ring,
      range_map_add (pw d) (3 + 5 * pnd d + 2 * 0 + 2 * c.nreg 7) 2,
      show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    have hv : c.nreg 7 < 2 * nv d := by omega
    have e : ∀ j < 2, pw d (3 + 5 * pnd d + 2 * 0 + 2 * c.nreg 7 + j) = vW d (c.nreg 7) j :=
      fun j hj => by rw [← pw_vert hv hj]; congr 1
    rw [e 0 (by omega), e 1 (by omega)]
    simp [vW, hlt]
  · config_simp; rw [h1]; omega

theorem eCol_exec (he : EIn d W) (c : Config) (hI : ID d W (nv d) c)
    (hlt : c.nreg 7 < c.nreg 3) :
    ∃ c' k, Exec (inp d) W eCol c c' k ∧ ID d W (nv d) c' ∧
      (nv d - c'.nreg 7) * 10 + k + 2 ≤ (nv d - c.nreg 7) * 10 := by
  have hc := hI.wb
  have hW := he.size
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩ := hI.regs
  rw [h3] at hlt
  have hp : pnd d = nd d + 2 * nv d := rfl
  have hBP : (inp d).data.getD (c.nreg 7 * 2 + (5 * nd d + 3)) 0 = bp d (c.nreg 7) := by
    simp only [inp, bp, word]; congr 1; ring
  have hBN : (inp d).data.getD (c.nreg 7 * 2 + (5 * nd d + 3) + 1) 0 = bn d (c.nreg 7) := by
    simp only [inp, bn, word]; congr 1; ring
  have hbp := bp_le he.pm (c.nreg 7)
  have hbn := bn_le he.pm (c.nreg 7)
  unfold eCol
  exec_block
  all_goals try
    (config_simp
     try simp only [h1, h2, h9]
     try simp only [hBP, hBN]
     omega)
  rename_i hfin
  refine ⟨⟨hfin, eregs_of hI.regs fun x hx => ?_, ?_, ?_⟩, ?_⟩
  · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · config_simp; rw [h1]; omega
  · config_simp
    simp only [h1, h2, h9]
    simp only [hBP, hBN]
    rw [hI.out, show 3 + 5 * pnd d + 2 * nv d + 2 * (c.nreg 7 + 1) =
        (3 + 5 * pnd d + 2 * nv d + 2 * c.nreg 7) + 2 by ring,
      range_map_add (pw d) (3 + 5 * pnd d + 2 * nv d + 2 * c.nreg 7) 2,
      show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    have hv : nv d + c.nreg 7 < 2 * nv d := by omega
    have e : ∀ j < 2, pw d (3 + 5 * pnd d + 2 * nv d + 2 * c.nreg 7 + j) =
        vW d (nv d + c.nreg 7) j :=
      fun j hj => by rw [← pw_vert hv hj]; congr 1; ring
    rw [e 0 (by omega), e 1 (by omega), vW, vW, iteF (by omega)]
    simp
  · config_simp; rw [h1]; omega

/-- **The encoder on the machine.** -/
theorem enc_exec (he : EIn d W) :
    ∃ c' k, Exec (inp d) W enc initConfig c' k ∧ c'.output = penc d ∧
      k ≤ 40 * nd d + 42 * nv d + 29 := by
  have hW := he.size
  have hp : pnd d = nd d + 2 * nv d := rfl
  have hw0 : WordsBounded W initConfig := ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  have hK : nv d ≤ W := he.word_le 0
  have hF : nf d ≤ W := he.word_le 1
  have hN : nd d ≤ W := he.word_le 2
  have e₁ : ∃ c₁ k₁, Exec (inp d) W eSetup initConfig c₁ k₁ ∧ IA d W c₁ ∧ k₁ = 12 := by
    have eK0 : (inp d).data.getD 0 0 = nv d := rfl
    have eF0 : (inp d).data.getD 1 0 = nf d := rfl
    have eN0 : (inp d).data.getD 2 0 = nd d := rfl
    have ei : initConfig.nreg 0 = 0 := rfl
    unfold eSetup
    exec_block
    all_goals try (config_simp; (try simp only [ei, eK0, eF0, eN0]); omega)
    rename_i hfin
    refine ⟨⟨hfin, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun v => ?_, ?_⟩, rfl⟩
    all_goals config_simp
    all_goals try simp only [ei, eK0, eF0, eN0]
    all_goals try omega
    all_goals rfl
  obtain ⟨c₁, k₁, e₁, hC₁, rfl⟩ := e₁
  obtain ⟨c₂, k₂, e₂, hC₂, hn₂, hk₂⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 7)
    (b := 5) (body := eLast) (IA d W) (fun c => (nd d - c.nreg 7) * 7)
    (fun c h => h.wb) (fun c hc hlt => eLast_exec he c hc hlt) hC₁
  have h7₂ : c₂.nreg 7 = nd d := by
    have := hC₂.r7; rw [hC₂.regs.2.2.2.2.2.1] at hn₂; omega
  have e₃ : ∃ c₃ k₃, Exec (inp d) W eHead c₂ c₃ k₃ ∧ IB d W c₃ ∧ k₃ = 4 := by
    have hc := hC₂.wb
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩ := hC₂.regs
    unfold eHead
    exec_block
    rename_i hfin
    refine ⟨⟨hfin, eregs_of hC₂.regs fun x hx => ?_, ?_, fun v => ?_, ?_⟩, rfl⟩
    · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    · config_simp; rw [h0]; omega
    · config_simp; rw [hC₂.mem, h7₂]; rfl
    · config_simp
      rw [hC₂.out, h0, h11, h4, h10]
      simp only [Nat.mul_zero, Nat.add_zero, show List.range 3 = [0, 1, 2] from rfl,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append]
      simp [pw]
  obtain ⟨c₃, k₃, e₃, hC₃, rfl⟩ := e₃
  obtain ⟨c₄, k₄, e₄, hC₄, hn₄, hk₄⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 7)
    (b := 5) (body := eDart) (IB d W) (fun c => (nd d - c.nreg 7) * 33)
    (fun c h => h.wb) (fun c hc hlt => eDart_exec he c hc hlt) hC₃
  have h7₄ : c₄.nreg 7 = nd d := by
    have := hC₄.r7; rw [hC₄.regs.2.2.2.2.2.1] at hn₄; omega
  have reset : ∀ (Q : Config → Prop) (c : Config), WordsBounded W c → ERegs d c →
      (∀ c', WordsBounded W c' → ERegs d c' → c'.nreg 7 = 0 → c'.nmem = c.nmem →
        c'.output = c.output → Q c') →
      ∃ c' k, Exec (inp d) W eReset c c' k ∧ Q c' ∧ k = 1 := by
    intro Q c hc hR hQ
    have h0 := hR.1
    refine ⟨_, 1, Exec.instr (by trivial) rfl hc ?_, hQ _ ?_ (eregs_of hR fun x hx => ?_) ?_ rfl rfl,
      rfl⟩
    · exact ⟨fun r => by
        simp only [upd]; split_ifs
        · exact hc.1 0
        · exact hc.1 r, hc.2⟩
    · exact ⟨fun r => by
        simp only [upd]; split_ifs
        · exact hc.1 0
        · exact hc.1 r, hc.2⟩
    · simp only [upd]; split_ifs <;> first | rfl | omega
    · simp [upd, h0]
  obtain ⟨c₅, k₅, e₅, hC₅, rfl⟩ := reset (IC d W) c₄ hC₄.wb hC₄.regs fun c' hw hR h7 hm ho =>
    ⟨hw, hR, by omega, fun v => by rw [hm, hC₄.mem], by
      rw [ho, hC₄.out, h7₄, h7]; ring_nf⟩
  obtain ⟨c₆, k₆, e₆, hC₆, hn₆, hk₆⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 7)
    (b := 3) (body := ePend) (IC d W) (fun c => (nv d - c.nreg 7) * 27)
    (fun c h => h.wb) (fun c hc hlt => ePend_exec he c hc hlt) hC₅
  have h7₆ : c₆.nreg 7 = nv d := by
    have := hC₆.r7; rw [hC₆.regs.2.2.2.1] at hn₆; omega
  obtain ⟨c₇, k₇, e₇, hC₇, rfl⟩ := reset (ID d W 0) c₆ hC₆.wb hC₆.regs fun c' hw hR h7 hm ho =>
    ⟨hw, hR, by omega, by rw [ho, hC₆.out, h7₆, h7, hp]; ring_nf⟩
  obtain ⟨c₈, k₈, e₈, hC₈, hn₈, hk₈⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 7)
    (b := 3) (body := eZero) (ID d W 0) (fun c => (nv d - c.nreg 7) * 5)
    (fun c h => h.wb) (fun c hc hlt => eZero_exec c hc hlt) hC₇
  have h7₈ : c₈.nreg 7 = nv d := by
    have := hC₈.r7; rw [hC₈.regs.2.2.2.1] at hn₈; omega
  obtain ⟨c₉, k₉, e₉, hC₉, rfl⟩ := reset (ID d W (nv d)) c₈ hC₈.wb hC₈.regs
    fun c' hw hR h7 hm ho => ⟨hw, hR, by omega, by rw [ho, hC₈.out, h7₈, h7]; ring_nf⟩
  obtain ⟨c₁₀, k₁₀, e₁₀, hC₁₀, hn₁₀, hk₁₀⟩ := Exec.whileLtN_potential (P := inp d) (W := W)
    (a := 7) (b := 3) (body := eCol) (ID d W (nv d)) (fun c => (nv d - c.nreg 7) * 10)
    (fun c h => h.wb) (fun c hc hlt => eCol_exec he c hc hlt) hC₉
  have h7₁₀ : c₁₀.nreg 7 = nv d := by
    have := hC₁₀.r7; rw [hC₁₀.regs.2.2.2.1] at hn₁₀; omega
  refine ⟨c₁₀, _, .seq e₁ (.seq e₂ (.seq e₃ (.seq e₄ (.seq e₅ (.seq e₆ (.seq e₇ (.seq e₈
    (.seq e₉ e₁₀)))))))), ?_, ?_⟩
  · rw [hC₁₀.out, h7₁₀, penc, pLen]; congr 2; ring
  · have := Nat.sub_le (nd d) (c₁.nreg 7)
    have := Nat.sub_le (nd d) (c₃.nreg 7)
    have := Nat.sub_le (nv d) (c₅.nreg 7)
    have := Nat.sub_le (nv d) (c₇.nreg 7)
    have := Nat.sub_le (nv d) (c₉.nreg 7)
    omega

/-- **The encoder of the matching network on the machine**: the compiled program prints
`penc d` within `40 N + 42 K + 30` steps. -/
theorem encP_runsWithin (he : EIn d W) :
    RunsWithin encP (inp d) W (40 * nd d + 42 * nv d + 30) (penc d) := by
  obtain ⟨c', k, e, hout, hk⟩ := enc_exec he
  obtain ⟨k', hk', h1, h2⟩ := runsWithin_of_exec_output e hout
  exact ⟨k', by omega, h1, h2⟩

end enc

end PmP

end BKMNW

end PlanarFlow
