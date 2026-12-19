module

public import PlanarFlow.BKMNW.PmEnc

/-!
# The decoder of the matching network on the machine

`PmP.decP` reads a plane bipartite graph `d` (`PmP.PmIn d`) followed by the output
`out = p ++ Z :: q` of the maximum-flow program on `PmP.penc d` (the flow on dart `x` is
`q[p[x]] - Z`), and prints `[b] ++ μ`: `μ v = w + 1` if `v` is matched to `w` by the darts from
white vertices carrying one unit, `μ v = 0` if `v` is unmatched, and `b = 1` iff every vertex is
matched.

1. For every dart `k` of `d`, with tail `t`, head `h`: `ind = bp t · [q[p[k]] = Z + 1]`, then
   `mem[ind (t + 1)] := h + 1` and `mem[ind (h + 1)] := t + 1` (cell `v + 1` holds `μ v`, cell
   `0` is a dump, so there is no branch);
2. `cnt = ∑ min (μ v, 1)`, `b = 1 - (K - cnt)`;
3. print `b`, then `μ`.

* `PmP.decP_runsWithin`: **the decoder within `30 N + 14 K + 29` steps**.
* `PmP.mK_tl`, `PmP.mK_hd`, `PmP.mK_zero`: the printed array when the darts carrying one unit
  form a matching; `PmP.dmu_spec`: `μ v = w + 1` iff `v` and `w` are matched;
  `PmP.dmu_all_iff`: every vertex is matched iff the matching is perfect.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PlanarFlow

namespace BKMNW

namespace PmP

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset Feas

/-! ### The printed array -/

/-- The dart `k` carries one unit and leaves a white vertex. -/
def dC (d out : List ℕ) (k : ℕ) : Prop :=
  bp d (tl d k) = 1 ∧ word out (pnd d + 1 + word out k) = word out (pnd d) + 1

instance (d out : List ℕ) (k : ℕ) : Decidable (dC d out k) := by unfold dC; infer_instance

/-- The array after the first `k` darts. -/
def mK (d out : List ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k + 1 => if dC d out k then
      upd (upd (mK d out k) (tl d k) (hdW d k + 1)) (hdW d k) (tl d k + 1)
    else mK d out k

/-- The printed array. -/
def dmu (d out : List ℕ) : ℕ → ℕ := mK d out (nd d)

/-- The printed answer bit. -/
def dbit (d out : List ℕ) : ℕ := if ∀ v < nv d, dmu d out v ≠ 0 then 1 else 0

/-- The output of the decoder. -/
def dout (d out : List ℕ) : List ℕ := dbit d out :: (List.range (nv d)).map (dmu d out)

/-- The count after the first `k` vertices. -/
def cK (μ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cK μ k + (1 - (1 - μ k))

theorem cK_le (μ : ℕ → ℕ) (k : ℕ) : cK μ k ≤ k := by
  induction k with
  | zero => simp [cK]
  | succ k ih => simp only [cK]; omega

theorem cK_eq_iff (μ : ℕ → ℕ) (k : ℕ) : cK μ k = k ↔ ∀ v < k, μ v ≠ 0 := by
  induction k with
  | zero => simp [cK]
  | succ k ih =>
    simp only [cK]
    have := cK_le μ k
    constructor
    · intro h v hv
      have h1 : cK μ k = k := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · exact ih.1 h1 v hv
      · omega
    · intro h
      have h1 := ih.2 fun v hv => h v (by omega)
      have h2 := h k (by omega)
      omega

theorem mK_le (d out : List ℕ) (hd : Wf d) (k : ℕ) (hk : k ≤ nd d) (v : ℕ) :
    mK d out k v ≤ nv d := by
  induction k generalizing v with
  | zero => simp [mK]
  | succ k ih =>
    simp only [mK]
    have h1 := hd.tl_lt k (by omega)
    have h2 : hdW d k < nv d := hd.tl_lt _ (hd.rv_lt k (by omega))
    split_ifs
    · simp only [upd]; split_ifs
      · omega
      · omega
      · exact ih (by omega) v
    · exact ih (by omega) v

/-! ### The words of the input -/

theorem word_append_lt {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    word (l₁ ++ l₂) i = word l₁ i := by
  simp only [word, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem word_append_ge {l₁ l₂ : List ℕ} {i : ℕ} (hi : l₁.length ≤ i) :
    word (l₁ ++ l₂) i = word l₂ (i - l₁.length) := by
  simp only [word, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-! ### The program -/

/-- Set up: `r1 = 1`, `r2 = 2`, `r6 = 5`, `r8 = 3`, `r3 = K`, `r5 = N`, `r9 = 5N + 3`,
`r10 = 5N + 3 + 2K` (the start of `p`), `r12 = Z + 1`, `r11` the start of `q`, `r7 = r22 = 0`. -/
def dSetup : Stmt := block [.constN 1 1, .constN 2 2, .constN 6 5, .constN 8 3, .readIn 3 0,
  .readIn 5 2, .mulN 9 5 6, .addN 9 9 8, .mulN 13 3 2, .addN 10 9 13, .addN 14 5 13,
  .addN 14 14 10, .readIn 12 14, .addN 12 12 1, .addN 11 14 1, .copyN 7 0, .copyN 22 0]

/-- The dart `k = r7`. -/
def dDart : Stmt := block [.mulN 13 7 6, .addN 13 13 8, .readIn 14 13, .addN 13 13 1,
  .readIn 15 13, .mulN 16 15 6, .addN 16 16 8, .readIn 16 16, .mulN 17 14 2, .addN 17 17 9,
  .readIn 17 17, .addN 18 10 7, .readIn 18 18, .addN 18 18 11, .readIn 18 18, .subN 19 18 12,
  .subN 20 12 18, .addN 19 19 20, .subN 20 1 19, .mulN 20 20 17, .addN 21 14 1,
  .mulN 21 21 20, .addN 23 16 1, .storeN 21 23, .mulN 24 23 20, .addN 25 14 1, .storeN 24 25,
  .addN 7 7 1]

/-- Count the vertex `v = r7` if matched. -/
def dCount : Stmt := block [.addN 13 7 1, .loadN 13 13, .subN 14 1 13, .subN 14 1 14,
  .addN 22 22 14, .addN 7 7 1]

/-- Print the answer bit. -/
def dBit : Stmt := block [.subN 13 3 22, .subN 13 1 13, .outN 13, .copyN 7 0]

/-- Print `μ v`, `v = r7`. -/
def dPrint : Stmt := block [.addN 13 7 1, .loadN 13 13, .outN 13, .addN 7 7 1]

/-- **The decoder.** -/
def dec : Stmt :=
  .seq dSetup (.seq (.whileLtN 7 5 dDart) (.seq eReset (.seq (.whileLtN 7 3 dCount)
    (.seq dBit (.whileLtN 7 3 dPrint)))))

/-- The compiled decoder. -/
def decP : Program := compile dec 0 ++ [Instr.halt]

/-! ### Correctness and cost -/

/-- The constant registers of the decoder. -/
def DRegs (d out : List ℕ) (c : Config) : Prop :=
  c.nreg 0 = 0 ∧ c.nreg 1 = 1 ∧ c.nreg 2 = 2 ∧ c.nreg 3 = nv d ∧ c.nreg 5 = nd d ∧
    c.nreg 6 = 5 ∧ c.nreg 8 = 3 ∧ c.nreg 9 = 5 * nd d + 3 ∧
    c.nreg 10 = 5 * nd d + 3 + 2 * nv d ∧ c.nreg 11 = 5 * nd d + 3 + 2 * nv d + pnd d + 1 ∧
    c.nreg 12 = word out (pnd d) + 1

theorem dregs_of {d out : List ℕ} {c c' : Config} (hR : DRegs d out c)
    (h : ∀ x, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨
      x = 11 ∨ x = 12 → c'.nreg x = c.nreg x) : DRegs d out c' := by
  obtain ⟨h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h12⟩ := hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h _ (by omega)] <;> assumption

/-- The input of the decoder is well formed for the word bound `W`. -/
structure DIn (d out : List ℕ) (W : ℕ) : Prop where
  pm : PmIn d
  word_le : ∀ i, word d i ≤ W
  out_le : ∀ i, 6 * nd d + 4 * nv d + 6 + word out i ≤ W

/-- The state of the dart loop. -/
structure JF (d out : List ℕ) (W : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  regs : DRegs d out c
  r7 : c.nreg 7 ≤ nd d
  r22 : c.nreg 22 = 0
  mem : ∀ v, c.nmem (v + 1) = mK d out (c.nreg 7) v
  out : c.output = []

/-- The state of the counting loop. -/
structure JG (d out : List ℕ) (W : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  regs : DRegs d out c
  r7 : c.nreg 7 ≤ nv d
  r22 : c.nreg 22 = cK (dmu d out) (c.nreg 7)
  mem : ∀ v, c.nmem (v + 1) = dmu d out v
  out : c.output = []

/-- The state of the printing loop. -/
structure JH (d out : List ℕ) (W : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  regs : DRegs d out c
  r7 : c.nreg 7 ≤ nv d
  mem : ∀ v, c.nmem (v + 1) = dmu d out v
  out : c.output = dbit d out :: (List.range (c.nreg 7)).map (dmu d out)

section dec

variable {d out : List ℕ} {W : ℕ}

theorem dDart_exec (he : DIn d out W) (c : Config) (hI : JF d out W c)
    (hlt : c.nreg 7 < c.nreg 5) :
    ∃ c' k, Exec (inp (d ++ out)) W dDart c c' k ∧ JF d out W c' ∧
      (nd d - c'.nreg 7) * 30 + k + 2 ≤ (nd d - c.nreg 7) * 30 := by
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h12⟩ := hI.regs
  rw [h5] at hlt
  have hp : pnd d = nd d + 2 * nv d := rfl
  have wf := he.pm.wf
  have hlen := he.pm.len
  have hrv := wf.rv_lt _ hlt
  have htl := wf.tl_lt _ hlt
  have hhd : hdW d (c.nreg 7) < nv d := wf.tl_lt _ hrv
  have hbp := bp_le he.pm (tl d (c.nreg 7))
  have hwo := he.out_le (pnd d + 1 + word out (c.nreg 7))
  have hwp := he.out_le (c.nreg 7)
  have hwz := he.out_le (pnd d)
  have hT : (inp (d ++ out)).data.getD (c.nreg 7 * 5 + 3) 0 = tl d (c.nreg 7) := by
    show word (d ++ out) _ = _; rw [word_append_lt (by omega)]; rfl
  have hR : (inp (d ++ out)).data.getD (c.nreg 7 * 5 + 3 + 1) 0 = rv d (c.nreg 7) := by
    show word (d ++ out) _ = _; rw [word_append_lt (by omega)]; rfl
  have hH : (inp (d ++ out)).data.getD (rv d (c.nreg 7) * 5 + 3) 0 = hdW d (c.nreg 7) := by
    show word (d ++ out) _ = _; rw [word_append_lt (by omega)]; rfl
  have hB : (inp (d ++ out)).data.getD (tl d (c.nreg 7) * 2 + (5 * nd d + 3)) 0 =
      bp d (tl d (c.nreg 7)) := by
    show word (d ++ out) _ = _; rw [word_append_lt (by omega)]
    simp only [bp]; congr 1; ring
  have hP : (inp (d ++ out)).data.getD (5 * nd d + 3 + 2 * nv d + c.nreg 7) 0 =
      word out (c.nreg 7) := by
    show word (d ++ out) _ = _; rw [word_append_ge (by omega)]; congr 1; omega
  have hQ : (inp (d ++ out)).data.getD (word out (c.nreg 7) +
      (5 * nd d + 3 + 2 * nv d + pnd d + 1)) 0 = word out (pnd d + 1 + word out (c.nreg 7)) := by
    show word (d ++ out) _ = _; rw [word_append_ge (by omega)]; congr 1; omega
  have hb01 : bp d (tl d (c.nreg 7)) = 0 ∨ bp d (tl d (c.nreg 7)) = 1 := by omega
  unfold dDart
  exec_block
  all_goals try
    (config_simp
     try simp only [h1, h2, h5, h6, h8, h9, h10, h11, h12]
     try simp only [hT, hR, hH, hB, hP, hQ]
     first
      | omega
      | (simp only [ind_eq, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero]
         rcases hb01 with hb | hb <;> simp only [hb, mul_one, mul_zero] <;> split_ifs <;> omega))
  rename_i hfin
  refine ⟨⟨hfin, dregs_of hI.regs fun x hx => ?_, ?_, ?_, fun v => ?_, ?_⟩, ?_⟩
  · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · config_simp; rw [h1]; omega
  · config_simp; exact hI.r22
  · config_simp
    simp only [h1, h2, h5, h6, h8, h9, h10, h11, h12]
    simp only [hT, hR, hH, hB, hP, hQ]
    have hm := hI.mem v
    rcases hb01 with hb | hb <;>
      by_cases hq : word out (pnd d + 1 + word out (c.nreg 7)) = word out (pnd d) + 1 <;>
      simp only [mK, dC, hb, hq, ind_eq, ite_true, ite_false, and_true, and_false, false_and,
        Nat.mul_one, Nat.mul_zero, Nat.one_mul, Nat.zero_mul, one_ne_zero, zero_ne_one,
        OfNat.ofNat_ne_one] <;>
      simp only [upd] <;>
      split_ifs <;> first | omega | exact hm | contradiction
  · config_simp; exact hI.out
  · config_simp; rw [h1]; omega


theorem dCount_exec (c : Config) (hI : JG d out W c) (hlt : c.nreg 7 < c.nreg 3) :
    ∃ c' k, Exec (inp (d ++ out)) W dCount c c' k ∧ JG d out W c' ∧
      (nv d - c'.nreg 7) * 8 + k + 2 ≤ (nv d - c.nreg 7) * 8 := by
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h12⟩ := hI.regs
  rw [h3] at hlt
  have hW : nv d ≤ W := by have := hc.1 3; omega
  have hM : c.nmem (c.nreg 7 + 1) = dmu d out (c.nreg 7) := hI.mem _
  have hck := cK_le (dmu d out) (c.nreg 7)
  unfold dCount
  exec_block
  all_goals try (config_simp; (try simp only [h1]); (try simp only [hM, hI.r22]); omega)
  rename_i hfin
  refine ⟨⟨hfin, dregs_of hI.regs fun x hx => ?_, ?_, ?_, fun v => ?_, ?_⟩, ?_⟩
  · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · config_simp; rw [h1]; omega
  · config_simp; simp only [h1, hM, hI.r22, cK]
  · config_simp; exact hI.mem v
  · config_simp; exact hI.out
  · config_simp; rw [h1]; omega

theorem dPrint_exec (c : Config) (hI : JH d out W c) (hlt : c.nreg 7 < c.nreg 3) :
    ∃ c' k, Exec (inp (d ++ out)) W dPrint c c' k ∧ JH d out W c' ∧
      (nv d - c'.nreg 7) * 6 + k + 2 ≤ (nv d - c.nreg 7) * 6 := by
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h12⟩ := hI.regs
  rw [h3] at hlt
  have hW : nv d ≤ W := by have := hc.1 3; omega
  have hM : c.nmem (c.nreg 7 + 1) = dmu d out (c.nreg 7) := hI.mem _
  unfold dPrint
  exec_block
  all_goals try (config_simp; (try simp only [h1]); (try simp only [hM]); omega)
  rename_i hfin
  refine ⟨⟨hfin, dregs_of hI.regs fun x hx => ?_, ?_, fun v => ?_, ?_⟩, ?_⟩
  · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · config_simp; rw [h1]; omega
  · config_simp; exact hI.mem v
  · config_simp; simp only [h1, hM, hI.out, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.cons_append]
  · config_simp; rw [h1]; omega

/-- **The decoder on the machine.** -/
theorem dec_exec (he : DIn d out W) :
    ∃ c' k, Exec (inp (d ++ out)) W dec initConfig c' k ∧ c'.output = dout d out ∧
      k ≤ 30 * nd d + 14 * nv d + 28 := by
  have hp : pnd d = nd d + 2 * nv d := rfl
  have hlen := he.pm.len
  have hw0 : WordsBounded W initConfig := ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  have hWo := he.out_le (pnd d)
  have e₁ : ∃ c₁ k₁, Exec (inp (d ++ out)) W dSetup initConfig c₁ k₁ ∧ JF d out W c₁ ∧
      k₁ = 17 := by
    have hlt : ∀ j < 3, j < d.length := fun j hj => by omega
    have eK0 : (inp (d ++ out)).data.getD 0 0 = nv d := by
      show word (d ++ out) 0 = _; rw [word_append_lt (hlt 0 (by omega))]; rfl
    have eN0 : (inp (d ++ out)).data.getD 2 0 = nd d := by
      show word (d ++ out) 2 = _; rw [word_append_lt (hlt 2 (by omega))]; rfl
    have eZ : (inp (d ++ out)).data.getD (nd d + nv d * 2 + (nd d * 5 + 3 + nv d * 2)) 0 =
        word out (pnd d) := by
      show word (d ++ out) _ = _; rw [word_append_ge (by omega)]; congr 1; omega
    have ei : initConfig.nreg 0 = 0 := rfl
    unfold dSetup
    exec_block
    all_goals try (config_simp; (try simp only [ei, eK0, eN0, eZ]); omega)
    rename_i hfin
    refine ⟨⟨hfin, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun v => ?_, ?_⟩, rfl⟩
    all_goals config_simp
    all_goals try simp only [ei, eK0, eN0, eZ]
    all_goals try omega
    all_goals rfl
  obtain ⟨c₁, k₁, e₁, hC₁, rfl⟩ := e₁
  obtain ⟨c₂, k₂, e₂, hC₂, hn₂, hk₂⟩ := Exec.whileLtN_potential (P := inp (d ++ out)) (W := W)
    (a := 7) (b := 5) (body := dDart) (JF d out W) (fun c => (nd d - c.nreg 7) * 30)
    (fun c h => h.wb) (fun c hc hlt => dDart_exec he c hc hlt) hC₁
  have h7₂ : c₂.nreg 7 = nd d := by
    have := hC₂.r7; rw [hC₂.regs.2.2.2.2.1] at hn₂; omega
  have e₃ : ∃ c₃ k₃, Exec (inp (d ++ out)) W eReset c₂ c₃ k₃ ∧ JG d out W c₃ ∧ k₃ = 1 := by
    have hc := hC₂.wb
    have h0 := hC₂.regs.1
    refine ⟨_, 1, Exec.instr (by trivial) rfl hc ?_, ⟨?_, dregs_of hC₂.regs fun x hx => ?_, ?_,
      ?_, fun v => ?_, ?_⟩, rfl⟩
    all_goals try exact ⟨fun r => by
        simp only [upd]; split_ifs
        · exact hc.1 0
        · exact hc.1 r, hc.2⟩
    · simp only [upd]; split_ifs <;> first | rfl | omega
    · simp [upd, h0]
    · simp only [upd, ite_true, h0, cK]; rw [hC₂.r22]; simp
    · rw [hC₂.mem, h7₂]; rfl
    · exact hC₂.out
  obtain ⟨c₃, k₃, e₃, hC₃, rfl⟩ := e₃
  obtain ⟨c₄, k₄, e₄, hC₄, hn₄, hk₄⟩ := Exec.whileLtN_potential (P := inp (d ++ out)) (W := W)
    (a := 7) (b := 3) (body := dCount) (JG d out W) (fun c => (nv d - c.nreg 7) * 8)
    (fun c h => h.wb) (fun c hc hlt => dCount_exec c hc hlt) hC₃
  have h7₄ : c₄.nreg 7 = nv d := by
    have := hC₄.r7; rw [hC₄.regs.2.2.2.1] at hn₄; omega
  have e₅ : ∃ c₅ k₅, Exec (inp (d ++ out)) W dBit c₄ c₅ k₅ ∧ JH d out W c₅ ∧ k₅ = 4 := by
    have hc := hC₄.wb
    obtain ⟨h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h12⟩ := hC₄.regs
    have hck := cK_le (dmu d out) (nv d)
    have hbit : 1 - (nv d - cK (dmu d out) (nv d)) = dbit d out := by
      unfold dbit
      split_ifs with hb
      · have := (cK_eq_iff (dmu d out) (nv d)).2 hb; omega
      · have : cK (dmu d out) (nv d) ≠ nv d := fun h' => hb ((cK_eq_iff _ _).1 h')
        omega
    unfold dBit
    exec_block
    all_goals try (config_simp; omega)
    rename_i hfin
    refine ⟨⟨hfin, dregs_of hC₄.regs fun x hx => ?_, ?_, fun v => ?_, ?_⟩, rfl⟩
    · config_simp; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    · config_simp; rw [h0]; omega
    · config_simp; exact hC₄.mem v
    · config_simp
      rw [hC₄.out, h3, hC₄.r22, h7₄, h1, hbit, h0]; rfl
  obtain ⟨c₅, k₅, e₅, hC₅, rfl⟩ := e₅
  obtain ⟨c₆, k₆, e₆, hC₆, hn₆, hk₆⟩ := Exec.whileLtN_potential (P := inp (d ++ out)) (W := W)
    (a := 7) (b := 3) (body := dPrint) (JH d out W) (fun c => (nv d - c.nreg 7) * 6)
    (fun c h => h.wb) (fun c hc hlt => dPrint_exec c hc hlt) hC₅
  have h7₆ : c₆.nreg 7 = nv d := by
    have := hC₆.r7; rw [hC₆.regs.2.2.2.1] at hn₆; omega
  refine ⟨c₆, _, .seq e₁ (.seq e₂ (.seq e₃ (.seq e₄ (.seq e₅ e₆)))), ?_, ?_⟩
  · rw [hC₆.out, h7₆]; rfl
  · have := Nat.sub_le (nd d) (c₁.nreg 7)
    have := Nat.sub_le (nv d) (c₃.nreg 7)
    have := Nat.sub_le (nv d) (c₅.nreg 7)
    omega

/-- **The decoder of the matching network on the machine**: the compiled program prints
`dout d out` within `30 N + 14 K + 29` steps. -/
theorem decP_runsWithin (he : DIn d out W) :
    RunsWithin decP (inp (d ++ out)) W (30 * nd d + 14 * nv d + 29) (dout d out) := by
  obtain ⟨c', k, e, hout, hk⟩ := dec_exec he
  obtain ⟨k', hk', h1, h2⟩ := runsWithin_of_exec_output e hout
  exact ⟨k', by omega, h1, h2⟩

end dec


/-! ### The printed array of a matching -/

section array

variable {d out : List ℕ} (h : PmIn d)
  (hC : ∀ k < nd d, ∀ j < nd d, dC d out k → dC d out j →
    (tl d k = tl d j ∨ hdW d k = hdW d j) → k = j)
include h hC

theorem dC_ne {k j : ℕ} (hk : k < nd d) (hj : j < nd d) (hck : dC d out k) (hcj : dC d out j) :
    tl d k ≠ hdW d j := fun e => by
  have h1 := hck.1
  have h2 := (h.bip j hj).1 hcj.1
  rw [e] at h1; exact h2 h1

theorem mK_tl : ∀ n ≤ nd d, ∀ k < n, dC d out k → mK d out n (tl d k) = hdW d k + 1 := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro hn k hk hck
    simp only [mK]
    split_ifs with hcn
    · simp only [upd]
      rw [iteF (dC_ne h hC (by omega) (by omega) hck hcn)]
      split_ifs with e
      · rw [hC k (by omega) n (by omega) hck hcn (.inl e)]
      · have hkn : k ≠ n := fun h' => e (h' ▸ rfl)
        exact ih (by omega) k (by omega) hck
    · have hkn : k ≠ n := fun h' => hcn (h' ▸ hck)
      exact ih (by omega) k (by omega) hck

theorem mK_hd : ∀ n ≤ nd d, ∀ k < n, dC d out k → mK d out n (hdW d k) = tl d k + 1 := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro hn k hk hck
    simp only [mK]
    split_ifs with hcn
    · simp only [upd]
      split_ifs with e e'
      · rw [hC k (by omega) n (by omega) hck hcn (.inr e)]
      · exact absurd e'.symm (dC_ne h hC (by omega) (by omega) hcn hck)
      · have hkn : k ≠ n := fun h' => e (h' ▸ rfl)
        exact ih (by omega) k (by omega) hck
    · have hkn : k ≠ n := fun h' => hcn (h' ▸ hck)
      exact ih (by omega) k (by omega) hck

omit hC in
theorem mK_zero : ∀ n ≤ nd d, ∀ v, (∀ k < n, dC d out k → tl d k ≠ v ∧ hdW d k ≠ v) →
    mK d out n v = 0 := by
  intro n
  induction n with
  | zero => intro _ v _; rfl
  | succ n ih =>
    intro hn v hv
    simp only [mK]
    split_ifs with hcn
    · obtain ⟨h1, h2⟩ := hv n (by omega) hcn
      simp only [upd]
      rw [iteF (Ne.symm h2), iteF (Ne.symm h1)]
      exact ih (by omega) v fun k hk => hv k (by omega)
    · exact ih (by omega) v fun k hk => hv k (by omega)

/-- **The printed array is the matching**: `μ v = w + 1` only if `v` and `w` are the ends of a
dart carrying one unit, and then `μ w = v + 1`. -/
theorem dmu_spec {v w : ℕ} (hvw : dmu d out v = w + 1) :
    dmu d out w = v + 1 ∧ ∃ k < nd d, (tl d k = v ∧ hdW d k = w) ∨ (tl d k = w ∧ hdW d k = v) := by
  by_cases hex : ∃ k < nd d, dC d out k ∧ (tl d k = v ∨ hdW d k = v)
  · obtain ⟨k, hk, hck, hv | hv⟩ := hex
    · have e := mK_tl h hC (nd d) le_rfl k hk hck
      rw [dmu, ← hv] at hvw
      rw [e] at hvw
      have hw : w = hdW d k := by omega
      subst hw hv
      exact ⟨mK_hd h hC (nd d) le_rfl k hk hck, k, hk, .inl ⟨rfl, rfl⟩⟩
    · have e := mK_hd h hC (nd d) le_rfl k hk hck
      rw [dmu, ← hv] at hvw
      rw [e] at hvw
      have hw : w = tl d k := by omega
      subst hw hv
      exact ⟨mK_tl h hC (nd d) le_rfl k hk hck, k, hk, .inr ⟨rfl, rfl⟩⟩
  · have := mK_zero h (out := out) (nd d) le_rfl v fun k hk hck =>
      ⟨fun e => hex ⟨k, hk, hck, .inl e⟩, fun e => hex ⟨k, hk, hck, .inr e⟩⟩
    rw [dmu] at hvw; omega

/-- **Every vertex is matched iff every white vertex is the tail and every black vertex the head
of a dart carrying one unit.** -/
theorem dmu_all_iff :
    (∀ v < nv d, dmu d out v ≠ 0) ↔ ∀ v < nv d,
      (bp d v = 1 → ∃ k < nd d, dC d out k ∧ tl d k = v) ∧
        (bp d v ≠ 1 → ∃ k < nd d, dC d out k ∧ hdW d k = v) := by
  constructor
  · intro hall v hv
    have hex : ∃ k < nd d, dC d out k ∧ (tl d k = v ∨ hdW d k = v) := by
      by_contra hn
      exact hall v hv (mK_zero h (nd d) le_rfl v fun k hk hck =>
        ⟨fun e => hn ⟨k, hk, hck, .inl e⟩, fun e => hn ⟨k, hk, hck, .inr e⟩⟩)
    obtain ⟨k, hk, hck, hv' | hv'⟩ := hex
    · refine ⟨fun _ => ⟨k, hk, hck, hv'⟩, fun hb => absurd (hv' ▸ hck.1) hb⟩
    · refine ⟨fun hb => absurd hb ?_, fun _ => ⟨k, hk, hck, hv'⟩⟩
      rw [← hv']; exact (h.bip k hk).1 hck.1
  · intro hall v hv
    by_cases hb : bp d v = 1
    · obtain ⟨k, hk, hck, rfl⟩ := (hall v hv).1 hb
      rw [dmu, mK_tl h hC (nd d) le_rfl k hk hck]; omega
    · obtain ⟨k, hk, hck, rfl⟩ := (hall v hv).2 hb
      rw [dmu, mK_hd h hC (nd d) le_rfl k hk hck]; omega

end array

/-- The darts carrying one unit, from the printed flow. -/
theorem dC_iff {d p q : List ℕ} {Z : ℕ} (hp : p.length = pnd d) (k : ℕ) (_hk : k < pnd d) :
    dC d (p ++ Z :: q) k ↔ bp d (tl d k) = 1 ∧ ((q.getD (p.getD k 0) 0 : ℕ) : ℤ) - Z = 1 := by
  unfold dC
  have e1 : word (p ++ Z :: q) k = p.getD k 0 := by
    rw [word_append_lt (by omega)]; rfl
  have e2 : word (p ++ Z :: q) (pnd d) = Z := by
    rw [word_append_ge (by omega), hp, Nat.sub_self]; rfl
  have e3 : ∀ j, word (p ++ Z :: q) (pnd d + 1 + j) = q.getD j 0 := fun j => by
    rw [word_append_ge (by omega), hp, show pnd d + 1 + j - pnd d = j + 1 by omega]; rfl
  rw [e1, e2, e3]
  omega

end PmP

end BKMNW

end PlanarFlow
