module

public import ClarFries.Decide.HK

/-!
# Hopcroft–Karp on the random-access machine: the depth-first search

The search of a phase on the machine (`dfs`), one step at a time (`dfsBody`): with an empty
stack, start from the next free black atom (`rootStep`); otherwise advance the top black atom
along its next slot (`dAdv`: skip, push, or record a found path with `recStep`), or pop it if
its slots are exhausted (`dDead`).

Memory and registers as in `ClarFries/Decide/HK.lean`.
-/

@[expose] public section

namespace ClarFries

namespace HK

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset Code Matching

/-! ### Recording a found path -/

/-- Record the stack entry `r24` of a found path (the free white in `r8`): new partners of the
black atom and its white, and the black atom marked used. -/
def recStep : Stmt :=
  .seq (block [.addN 10 29 24, .loadN 9 10, .addN 23 24 1])
    (.seq (.ifLtN 23 32 (block [.addN 10 30 24, .loadN 22 10]) (.instr (.addN 22 8 0)))
      (block [.addN 10 28 9, .addN 23 22 1, .storeN 10 23, .addN 10 28 22, .addN 23 9 1,
        .storeN 10 23, .addN 10 27 9, .storeN 10 14, .addN 24 24 1]))

/-- The stack of a found path is well formed: in range, injective, black atoms and whites
distinct. -/
def RecOK (d : List ℕ) (w : ℕ) (c₁ : Config) : Prop :=
  (∀ k < c₁.nreg 32, stb d c₁ k < nv d ∧ ywh d c₁ w k < nv d) ∧
    (∀ k < c₁.nreg 32, ∀ l < c₁.nreg 32, stb d c₁ k = stb d c₁ l → k = l) ∧
    (∀ k < c₁.nreg 32, ∀ l < c₁.nreg 32, ywh d c₁ w k = ywh d c₁ w l → k = l) ∧
    (∀ k < c₁.nreg 32, ∀ l < c₁.nreg 32, stb d c₁ k ≠ ywh d c₁ w l)

/-- The state of the recording loop, started from `c₁`. -/
structure IR (d : List ℕ) (W : ℕ) (w : ℕ) (c₁ c : Config) : Prop where
  wb : WordsBounded W c
  regs : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 22 → r ≠ 23 → r ≠ 24 → c.nreg r = c₁.nreg r
  r24 : c.nreg 24 ≤ c₁.nreg 32
  mem : ∀ a, (a < 5 * nv d ∨ 7 * nv d ≤ a) → c.nmem a = c₁.nmem a
  bf_b : ∀ k < c.nreg 24, bfl d c (stb d c₁ k) = 2
  bf_o : ∀ x < nv d, (∀ k < c.nreg 24, stb d c₁ k ≠ x) → bfl d c x = bfl d c₁ x
  nm_b : ∀ k < c.nreg 24, nmf d c (stb d c₁ k) = ywh d c₁ w k + 1
  nm_w : ∀ k < c.nreg 24, nmf d c (ywh d c₁ w k) = stb d c₁ k + 1
  nm_o : ∀ x < nv d, (∀ k < c.nreg 24, stb d c₁ k ≠ x ∧ ywh d c₁ w k ≠ x) →
    nmf d c x = nmf d c₁ x
  out : c.output = c₁.output

section record
variable {d : List ℕ} {W : ℕ}

theorem iteN {α : Type} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := by simp [h]

theorem iteP {α : Type} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by simp [h]

theorem IR.step {w : ℕ} {c₁ c c' : Config} (hS : RecOK d w c₁) (hI : IR d W w c₁ c)
    (hj : c.nreg 24 < c₁.nreg 32) (hwb : WordsBounded W c')
    (hr : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 22 → r ≠ 23 → r ≠ 24 → c'.nreg r = c.nreg r)
    (h24 : c'.nreg 24 = c.nreg 24 + 1) (hout : c'.output = c.output)
    (hmem : c'.nmem = upd (upd (upd c.nmem (6 * nv d + stb d c₁ (c.nreg 24))
      (ywh d c₁ w (c.nreg 24) + 1)) (6 * nv d + ywh d c₁ w (c.nreg 24))
      (stb d c₁ (c.nreg 24) + 1)) (5 * nv d + stb d c₁ (c.nreg 24)) 2) :
    IR d W w c₁ c' := by
  obtain ⟨hlt, hbi, hyi, hby⟩ := hS
  set j := c.nreg 24 with hj_def
  obtain ⟨hbn, hyn⟩ := hlt j hj
  have hbf : ∀ x < nv d, bfl d c' x = if x = stb d c₁ j then 2 else bfl d c x := fun x hx => by
    simp only [bfl, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hnm : ∀ x < nv d, nmf d c' x = if x = ywh d c₁ w j then stb d c₁ j + 1 else
      if x = stb d c₁ j then ywh d c₁ w j + 1 else nmf d c x := fun x hx => by
    simp only [nmf, hmem, upd_apply, hx, ↓reduceIte]; split_ifs <;> first | rfl | omega
  refine ⟨hwb, fun r a b e f g => (hr r a b e f g).trans (hI.regs r a b e f g), by omega,
    fun a ha => ?_, fun k hk => ?_, fun x hx hne => ?_, fun k hk => ?_, fun k hk => ?_,
    fun x hx hne => ?_, hout.trans hI.out⟩
  · rw [hmem, upd_other _ _ _ (by omega), upd_other _ _ _ (by omega),
      upd_other _ _ _ (by omega)]
    exact hI.mem a ha
  · rw [h24] at hk
    have hkn := (hlt k (by omega)).1
    rw [hbf _ hkn]
    split_ifs with h
    · rfl
    · exact hI.bf_b k (by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · exact hk
        · exact absurd (hk ▸ rfl) h)
  · rw [h24] at hne
    rw [hbf x hx, iteN (fun h => hne j (by omega) h.symm)]
    exact hI.bf_o x hx fun k hk => hne k (by omega)
  · rw [h24] at hk
    have hkn := (hlt k (by omega)).1
    rw [hnm _ hkn, iteN (hby k (by omega) j hj)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
    · rw [iteN (fun h => by have := hbi k (by omega) j hj h; omega)]
      exact hI.nm_b k hk'
    · rw [hk', iteP rfl]
  · rw [h24] at hk
    have hkn := (hlt k (by omega)).2
    rw [hnm _ hkn]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
    · rw [iteN (fun h => by have := hyi k (by omega) j hj h; omega),
        iteN (fun h => hby j hj k (by omega) h.symm)]
      exact hI.nm_w k hk'
    · rw [hk', iteP rfl]
  · rw [h24] at hne
    rw [hnm x hx, iteN (fun h => (hne j (by omega)).2 h.symm),
      iteN (fun h => (hne j (by omega)).1 h.symm)]
    exact hI.nm_o x hx fun k hk => hne k (by omega)

/-- The constant registers needed by the recording loop. -/
def RecRegs (d : List ℕ) (w : ℕ) (c : Config) : Prop :=
  c.nreg 0 = 0 ∧ c.nreg 1 = 1 ∧ c.nreg 14 = 2 ∧ c.nreg 27 = 5 * nv d ∧ c.nreg 28 = 6 * nv d ∧
    c.nreg 29 = 7 * nv d ∧ c.nreg 30 = 8 * nv d ∧ c.nreg 8 = w ∧ c.nreg 32 ≤ nv d

theorem recStep_exec (hW : 9 * nv d + 2 ≤ W) {w : ℕ} {c₁ : Config} (hS : RecOK d w c₁)
    (hR : RecRegs d w c₁) (c : Config) (hI : IR d W w c₁ c) (hj : c.nreg 24 < c.nreg 32) :
    ∃ c' k, Exec (inp d) W recStep c c' k ∧ IR d W w c₁ c' ∧
      (c₁.nreg 32 - c'.nreg 24) * 20 + k + 2 ≤ (c₁.nreg 32 - c.nreg 24) * 20 := by
  have hc := hI.wb
  obtain ⟨h0, h1, h14, h27, h28, h29, h30, h8, h32⟩ := hR
  have e : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 22 → r ≠ 23 → r ≠ 24 → c.nreg r = c₁.nreg r := hI.regs
  have e0 := e 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have e1 := e 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have e14 := e 14 (by omega) (by omega) (by omega) (by omega) (by omega)
  have e27 := e 27 (by omega) (by omega) (by omega) (by omega) (by omega)
  have e28 := e 28 (by omega) (by omega) (by omega) (by omega) (by omega)
  have e29 := e 29 (by omega) (by omega) (by omega) (by omega) (by omega)
  have e30 := e 30 (by omega) (by omega) (by omega) (by omega) (by omega)
  have e8 := e 8 (by omega) (by omega) (by omega) (by omega) (by omega)
  have e32 := e 32 (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [e32] at hj
  obtain ⟨hbn, hyn⟩ := hS.1 _ hj
  have hb : c.nmem (c.nreg 29 + c.nreg 24) = stb d c₁ (c.nreg 24) := by
    rw [e29, h29, hI.mem _ (by omega)]; rfl
  have hfin : ∀ (y : ℕ) (k : ℕ), y = ywh d c₁ w (c.nreg 24) → k ≤ 15 →
      ∀ c' : Config, WordsBounded W c' →
      (∀ r, r ≠ 9 → r ≠ 10 → r ≠ 22 → r ≠ 23 → r ≠ 24 → c'.nreg r = c.nreg r) →
      c'.nreg 24 = c.nreg 24 + 1 → c'.output = c.output →
      c'.nmem = upd (upd (upd c.nmem (6 * nv d + stb d c₁ (c.nreg 24)) (y + 1))
        (6 * nv d + y) (stb d c₁ (c.nreg 24) + 1)) (5 * nv d + stb d c₁ (c.nreg 24)) 2 →
      IR d W w c₁ c' ∧
        (c₁.nreg 32 - c'.nreg 24) * 20 + k + 2 ≤ (c₁.nreg 32 - c.nreg 24) * 20 := by
    rintro y k rfl hk c' hw hr h24 hout hmem
    refine ⟨hI.step hS hj hw hr h24 hout hmem, ?_⟩
    rw [h24]; omega
  unfold recStep
  refine spec_seq ?_
  exec_block
  · config_simp; omega
  · config_simp; omega
  config_simp
  have hb' := hb
  simp only [hb'] at *
  by_cases hlast : c.nreg 24 + 1 < c₁.nreg 32
  · have hy : ywh d c₁ w (c.nreg 24) = stw d c₁ (c.nreg 24) := by simp [ywh, hlast]
    have hyr : c.nmem (c.nreg 30 + c.nreg 24) = ywh d c₁ w (c.nreg 24) := by
      rw [hy, e30, h30, hI.mem _ (by omega)]; rfl
    refine spec_seq ?_
    refine spec_ifLtN_true (by config_simp; rw [e32, e1, h1]; omega) ?_
    exec_block
    any_goals first | (config_simp; omega) | (config_simp; rw [e28, h28, hyr]; omega) |
      (config_simp; rw [hyr]; omega) | (config_simp; rw [e27, h27]; omega)
    refine hfin _ _ hyr (by omega) _ ‹_› (fun r a b e f g => ?_) (by config_simp; rw [e1, h1])
      (by config_simp) (by config_simp; simp only [e28, h28, e1, h1, e27, h27, e14, h14])
    config_simp; simp only [upd_apply, a, b, e, f, g, ↓reduceIte]
  · have hy : ywh d c₁ w (c.nreg 24) = w := by simp [ywh, hlast]
    have hyr : c.nreg 8 = ywh d c₁ w (c.nreg 24) := by rw [hy, e8, h8]
    refine spec_seq ?_
    refine spec_ifLtN_false (by config_simp; rw [e32, e1, h1]; omega) ?_
    refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; rw [e0, h0]; have := hc.1 8; omega))
      fun hw => ?_
    exec_block
    any_goals first | (config_simp; omega) | (config_simp; rw [e28, h28, e0, h0, hyr]; omega) |
      (config_simp; rw [e0, h0, hyr]; omega) | (config_simp; rw [e27, h27]; omega)
    refine hfin (c.nreg 8 + c.nreg 0) _ (by rw [e0, h0, Nat.add_zero, hyr]) (by omega) _ ‹_› (fun r a b e f g => ?_)
      (by config_simp; rw [e1, h1]) (by config_simp)
      (by config_simp; simp only [e28, h28, e1, h1, e27, h27, e14, h14])
    config_simp; simp only [upd_apply, a, b, e, f, g, ↓reduceIte]

theorem IR.start {w : ℕ} {c₁ : Config} (hc : WordsBounded W c₁) (h24 : c₁.nreg 24 = 0) :
    IR d W w c₁ c₁ :=
  ⟨hc, fun _ _ _ _ _ _ => rfl, by omega, fun _ _ => rfl, fun k hk => by omega,
    fun _ _ _ => rfl, fun k hk => by omega, fun k hk => by omega, fun _ _ _ => rfl, rfl⟩

/-- **The recording loop.** -/
theorem recLoop_exec (hW : 9 * nv d + 2 ≤ W) {w : ℕ} {c₁ : Config} (hS : RecOK d w c₁)
    (hR : RecRegs d w c₁) (hc : WordsBounded W c₁) (h24 : c₁.nreg 24 = 0) :
    ∃ c' k, Exec (inp d) W (.whileLtN 24 32 recStep) c₁ c' k ∧ IR d W w c₁ c' ∧
      c'.nreg 24 = c₁.nreg 32 ∧ k ≤ 20 * c₁.nreg 32 + 2 := by
  obtain ⟨c', k, e, hI, hn, hk⟩ := Exec.whileLtN_potential (a := 24) (b := 32) (IR d W w c₁)
    (fun c => (c₁.nreg 32 - c.nreg 24) * 20) (fun c h => h.wb)
    (fun c hc hlt => recStep_exec hW hS hR c hc hlt) (IR.start (d := d) (w := w) hc h24)
  have e32 := hI.regs 32 (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨c', k, e, hI, by have := hI.r24; omega, ?_⟩
  rw [h24] at hk; omega

end record

/-! ### The potential of the search -/

/-- The slots not yet scanned. -/
def slack (d : List ℕ) (c : Config) : ℕ := ∑ b ∈ range (nv d), (off d (b + 1) - ptr d c b)

/-- The live labelled black atoms. -/
def liveL (d : List ℕ) (L : ℕ → ℕ) (c : Config) : ℕ :=
  ((range (nv d)).filter fun b => bfl d c b = 0 ∧ L b ≠ 0).card

/-- The potential of the search: roots left, the root flag, slots and live black atoms. -/
def potD (d : List ℕ) (L : ℕ → ℕ) (c : Config) : ℕ :=
  100 * (nv d - c.nreg 33) + (if c.nreg 34 = 0 then 40 else 0) + 80 * slack d c +
    120 * liveL d L c

section pot
variable {d : List ℕ} {L : ℕ → ℕ}

theorem slack_eq {c c' : Config} (h : ∀ b < nv d, ptr d c' b = ptr d c b) :
    slack d c' = slack d c :=
  sum_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]

theorem slack_succ {c c' : Config} {u : ℕ} (hu : u < nv d) (hlt : ptr d c u < off d (u + 1))
    (h : ∀ b < nv d, ptr d c' b = if b = u then ptr d c u + 1 else ptr d c b) :
    slack d c' + 1 = slack d c := by
  unfold slack
  rw [← add_sum_erase _ _ (mem_range.2 hu), ← add_sum_erase _ _ (mem_range.2 hu)]
  have : ∑ x ∈ (range (nv d)).erase u, (off d (x + 1) - ptr d c' x) =
      ∑ x ∈ (range (nv d)).erase u, (off d (x + 1) - ptr d c x) :=
    sum_congr rfl fun b hb => by
      obtain ⟨hne, hb⟩ := mem_erase.1 hb
      rw [h b (mem_range.1 hb), iteN hne]
  rw [this, h u hu, iteP rfl]
  omega

theorem liveL_eq {c c' : Config} (h : ∀ b < nv d, bfl d c' b = bfl d c b) :
    liveL d L c' = liveL d L c := by
  unfold liveL
  congr 1
  exact filter_congr fun b hb => by rw [h b (mem_range.1 hb)]

/-- Removing live labelled black atoms `f k`, `k < m`. -/
theorem liveL_remove {c c' : Config} {f : ℕ → ℕ} {m : ℕ}
    (hf : ∀ k < m, f k < nv d ∧ bfl d c (f k) = 0 ∧ L (f k) ≠ 0)
    (hinj : ∀ k < m, ∀ l < m, f k = f l → k = l)
    (h1 : ∀ k < m, bfl d c' (f k) ≠ 0)
    (h2 : ∀ x < nv d, (∀ k < m, f k ≠ x) → bfl d c' x = bfl d c x) :
    liveL d L c' + m = liveL d L c := by
  classical
  unfold liveL
  set S := (range m).image f
  have hS : S.card = m := by
    rw [card_image_of_injOn (fun k hk l hl h => hinj k (mem_range.1 hk) l (mem_range.1 hl) h),
      card_range]
  have hsub : S ⊆ (range (nv d)).filter fun b => bfl d c b = 0 ∧ L b ≠ 0 := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    obtain ⟨a, b, e⟩ := hf k (mem_range.1 hk)
    exact mem_filter.2 ⟨mem_range.2 a, b, e⟩
  have heq : ((range (nv d)).filter fun b => bfl d c' b = 0 ∧ L b ≠ 0) =
      ((range (nv d)).filter fun b => bfl d c b = 0 ∧ L b ≠ 0) \ S := by
    ext x
    simp only [mem_filter, mem_sdiff, mem_range, S, mem_image]
    constructor
    · rintro ⟨hx, h0, hl⟩
      have hno : ∀ k < m, f k ≠ x := fun k hk he => h1 k hk (he ▸ h0)
      refine ⟨⟨hx, by rw [← h2 x hx hno]; exact h0, hl⟩, ?_⟩
      rintro ⟨k, hk, he⟩; exact hno k hk he
    · rintro ⟨⟨hx, h0, hl⟩, hno⟩
      have hno' : ∀ k < m, f k ≠ x := fun k hk he => hno ⟨k, hk, he⟩
      exact ⟨hx, by rw [h2 x hx hno']; exact h0, hl⟩
  rw [heq, card_sdiff_of_subset hsub, hS]
  have := card_le_card hsub
  omega

end pot

/-! ### The steps of the search -/

/-- Read the top black atom `r5 = st[sp - 1]` (`r24 = sp - 1`), its pointer `r6` and the end of
its slots `r7`. -/
def dTop : Stmt := block [.subN 24 32 1, .addN 10 29 24, .loadN 5 10, .addN 10 26 5, .loadN 6 10,
  .addN 10 5 3, .addN 10 10 1, .readIn 7 10]

/-- The slots of the top black atom are exhausted: it is dead, pop it. -/
def dDead : Stmt := block [.addN 10 27 5, .storeN 10 1, .subN 32 32 1]

/-- Push the black atom `r9` (the mate of the white `r8`). -/
def dPush : Stmt := block [.addN 10 30 24, .storeN 10 8, .addN 10 29 32, .storeN 10 9,
  .addN 32 32 1]

/-- The white `r8` is matched to `r9 + 1`: push its mate if it is a live black atom one level up
(and the top is below level `s + 1`). -/
def dTry : Stmt :=
  .seq (block [.subN 9 9 1, .addN 10 19 5, .loadN 22 10, .addN 10 19 9, .loadN 23 10,
      .addN 25 22 1])
    (.ifLtN 22 31
      (.ifLtN 23 25 .skip (.ifLtN 25 23 .skip
        (.seq (block [.addN 10 27 9, .loadN 23 10]) (.ifLtN 0 23 .skip dPush))))
      .skip)

/-- The white `r8` is free: record the path and empty the stack. -/
def dFound : Stmt :=
  .seq (.instr (.copyN 24 0)) (.seq (.whileLtN 24 32 recStep) (.instr (.copyN 32 0)))

/-- Advance along the slot `r6` of the top black atom. -/
def dAdv : Stmt :=
  .seq readSlot (.seq (block [.addN 10 26 5, .addN 23 6 1, .storeN 10 23, .addN 10 28 8,
      .loadN 9 10])
    (.ifLtN 0 9 .skip (.seq (.instr (.loadN 9 8)) (.ifLtN 0 9 dTry dFound))))

/-- One step from a nonempty stack. -/
def dStep : Stmt := .seq dTop (.ifLtN 6 7 dAdv dDead)

/-- Advance the root. -/
def advRoot : Stmt := block [.addN 33 33 1, .copyN 34 0]

/-- One step from the empty stack: start from the root `r33` if it is a live free black atom not
yet tried (`r34 = 0`), else advance the root. -/
def rootStep : Stmt :=
  .ifLtN 0 34 advRoot
    (.seq (block [.addN 10 19 33, .loadN 9 10])
      (.ifLtN 21 9 advRoot
        (.ifLtN 0 9
          (.seq (block [.addN 10 27 33, .loadN 9 10])
            (.ifLtN 0 9 advRoot (block [.addN 10 29 0, .storeN 10 33, .copyN 32 1, .copyN 34 1])))
          advRoot)))

/-- One step of the search. -/
def dfsBody : Stmt := .ifLtN 0 32 dStep rootStep

/-- **The search of a phase.** -/
def dfs : Stmt := .whileLtN 33 2 dfsBody

/-- Well-formed inputs for Hopcroft–Karp: room for nine arrays of length `n`. -/
structure HEnc (d : List ℕ) (W : ℕ) : Prop where
  menc : MEnc d W
  size9 : 9 * nv d + 2 ≤ W

section steps
variable {d : List ℕ} {W : ℕ} {μ L : ℕ → ℕ} {s : ℕ}

theorem IDf.sp_lt {c : Config} (hI : IDf d W μ L s c) (hsp : 0 < c.nreg 32) :
    c.nreg 32 ≤ nv d := by
  have := (hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)).2.2
  have := hI.Lle (stb d c (c.nreg 32 - 1)); omega

theorem KeepsD.trans {c c₁ c' : Config} (h₁ : KeepsD c c₁) (h₂ : KeepsD c₁ c') : KeepsD c c' :=
  fun r hr => (h₂ r hr).trans (h₁ r hr)

/-- The configuration after `dTop`. -/
structure DTop (d : List ℕ) (c c₁ : Config) : Prop where
  keep : KeepsD c c₁
  r32 : c₁.nreg 32 = c.nreg 32
  r5 : c₁.nreg 5 = stb d c (c.nreg 32 - 1)
  r6 : c₁.nreg 6 = ptr d c (stb d c (c.nreg 32 - 1))
  r7 : c₁.nreg 7 = off d (stb d c (c.nreg 32 - 1) + 1)
  r24 : c₁.nreg 24 = c.nreg 32 - 1
  mem : c₁.nmem = c.nmem
  out : c₁.output = c.output

theorem pot_le_of {a b k m : ℕ} (h : a + m ≤ b) (hk : k + 20 ≤ m) : a + k + 20 ≤ b := by omega

theorem potD_dead {c c' : Config} (hI : IDf d W μ L s c) (hsp : 0 < c.nreg 32)
    (hK : KeepsD c c')
    (hmem : c'.nmem = upd c.nmem (5 * nv d + stb d c (c.nreg 32 - 1)) 1) :
    potD d L c' + 120 ≤ potD d L c := by
  obtain ⟨hun, hu0, hLu⟩ := hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)
  have hsl : slack d c' = slack d c := slack_eq fun b hb => by
    simp only [ptr, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hlv : liveL d L c' + 1 = liveL d L c := liveL_remove (f := fun _ => stb d c (c.nreg 32 - 1))
    (fun k hk => ⟨hun, hu0, by omega⟩) (fun k hk l hl _ => by omega)
    (fun k hk => by simp [bfl, hmem])
    (fun x hx hne => by
      have := hne 0 (by omega)
      simp only [bfl, hmem, upd_apply]; split_ifs <;> first | rfl | omega)
  unfold potD
  rw [hK 33 (by omega), hK 34 (by omega), hsl]
  omega

theorem dead_post (hμ : IsMat d μ) (hL : Levels d μ L s) {c : Config} (hI : IDf d W μ L s c)
    (hsp : 0 < c.nreg 32)
    (hex : ptr d c (stb d c (c.nreg 32 - 1)) = off d (stb d c (c.nreg 32 - 1) + 1)) {c' : Config}
    {k : ℕ} (hwb : WordsBounded W c') (hK : KeepsD c c') (h32 : c'.nreg 32 = c.nreg 32 - 1)
    (hout : c'.output = c.output)
    (hmem : c'.nmem = upd c.nmem (5 * nv d + stb d c (c.nreg 32 - 1)) 1) (hk : k ≤ 100) :
    IDf d W μ L s c' ∧ potD d L c' + k + 20 ≤ potD d L c :=
  ⟨hI.next_dead hμ hL hsp hex hwb hK h32 hout hmem, pot_le_of (potD_dead hI hsp hK hmem) (by omega)⟩

theorem potD_adv {c c' : Config} (hK : KeepsD c c') {u : ℕ} (hu : u < nv d)
    (hlt : ptr d c u < off d (u + 1))
    (hp : ∀ b < nv d, ptr d c' b = if b = u then ptr d c u + 1 else ptr d c b)
    (hb : ∀ b < nv d, bfl d c' b = bfl d c b) : potD d L c' + 80 ≤ potD d L c := by
  have hsl := slack_succ hu hlt hp
  have hlv : liveL d L c' = liveL d L c := liveL_eq hb
  unfold potD
  rw [hK 33 (by omega), hK 34 (by omega), hlv]
  omega

theorem skip_post (hL : Levels d μ L s) {c : Config} (hI : IDf d W μ L s c) {c' : Config} {k : ℕ}
    (hsp : 0 < c.nreg 32)
    (hi : ptr d c (stb d c (c.nreg 32 - 1)) < off d (stb d c (c.nreg 32 - 1) + 1))
    (hH : Handled d μ L s c (stb d c (c.nreg 32 - 1)) (tgt d (ptr d c (stb d c (c.nreg 32 - 1)))))
    (hwb : WordsBounded W c') (hK : KeepsD c c') (h32 : c'.nreg 32 = c.nreg 32)
    (hout : c'.output = c.output)
    (hmem : c'.nmem = upd c.nmem (4 * nv d + stb d c (c.nreg 32 - 1))
      (ptr d c (stb d c (c.nreg 32 - 1)) + 1)) (hk : k ≤ 60) :
    IDf d W μ L s c' ∧ potD d L c' + k + 20 ≤ potD d L c := by
  have hun := (hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)).1
  refine ⟨hI.next_skip hL hsp hi hH hwb hK h32 hout hmem, pot_le_of (potD_adv hK hun hi
    (fun b hb => ?_) (fun b hb => ?_)) (by omega)⟩
  · simp only [ptr, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  · simp only [bfl, hmem, upd_apply]; split_ifs <;> first | rfl | omega

theorem push_post (hμ : IsMat d μ) (hL : Levels d μ L s) {c : Config} (hI : IDf d W μ L s c)
    {c' : Config} {k : ℕ} (hsp : 0 < c.nreg 32)
    (hi : ptr d c (stb d c (c.nreg 32 - 1)) < off d (stb d c (c.nreg 32 - 1) + 1))
    (hnw : nmf d c (tgt d (ptr d c (stb d c (c.nreg 32 - 1)))) = 0)
    (hm : μ (tgt d (ptr d c (stb d c (c.nreg 32 - 1)))) ≠ 0)
    (hlv : L (μ (tgt d (ptr d c (stb d c (c.nreg 32 - 1)))) - 1) =
      L (stb d c (c.nreg 32 - 1)) + 1)
    (hls : L (stb d c (c.nreg 32 - 1)) < s + 1)
    (hbf : bfl d c (μ (tgt d (ptr d c (stb d c (c.nreg 32 - 1)))) - 1) = 0)
    (hwb : WordsBounded W c') (hK : KeepsD c c') (h32 : c'.nreg 32 = c.nreg 32 + 1)
    (hout : c'.output = c.output)
    (hmem : c'.nmem = upd (upd (upd c.nmem (4 * nv d + stb d c (c.nreg 32 - 1))
      (ptr d c (stb d c (c.nreg 32 - 1)) + 1)) (8 * nv d + (c.nreg 32 - 1))
      (tgt d (ptr d c (stb d c (c.nreg 32 - 1))))) (7 * nv d + c.nreg 32)
      (μ (tgt d (ptr d c (stb d c (c.nreg 32 - 1)))) - 1)) (hk : k ≤ 60) :
    IDf d W μ L s c' ∧ potD d L c' + k + 20 ≤ potD d L c := by
  have hun := (hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)).1
  refine ⟨hI.next_push hμ hL hsp hi hnw hm hlv hls hbf hwb hK h32 hout hmem,
    pot_le_of (potD_adv hK hun hi (fun b hb => ?_) (fun b hb => ?_)) (by omega)⟩
  · simp only [ptr, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  · simp only [bfl, hmem, upd_apply]; split_ifs <;> first | rfl | omega

theorem found_post (hG : GraphOK d) (hμ : IsMat d μ) (hL : Levels d μ L s)
    (hroot1 : ∀ b, L b = 1 → μ b = 0) {c : Config} (hI : IDf d W μ L s c) {c' : Config} {k : ℕ}
    (hsp : 0 < c.nreg 32) {w : ℕ}
    (hi : ptr d c (stb d c (c.nreg 32 - 1)) < off d (stb d c (c.nreg 32 - 1) + 1))
    (hadj : GAdj d (stb d c (c.nreg 32 - 1)) w) (hnw : nmf d c w = 0) (hm : μ w = 0)
    (hwb : WordsBounded W c') (hK : KeepsD c c') (h32 : c'.nreg 32 = 0)
    (hout : c'.output = c.output)
    (hfr : ∀ a, (a < 5 * nv d ∨ 7 * nv d ≤ a) → a ≠ 4 * nv d + stb d c (c.nreg 32 - 1) →
      c'.nmem a = c.nmem a)
    (hptr : ptr d c' (stb d c (c.nreg 32 - 1)) = ptr d c (stb d c (c.nreg 32 - 1)) + 1)
    (hbf_b : ∀ k < c.nreg 32, bfl d c' (stb d c k) = 2)
    (hbf_o : ∀ x < nv d, (∀ k < c.nreg 32, stb d c k ≠ x) → bfl d c' x = bfl d c x)
    (hnm_b : ∀ k < c.nreg 32, nmf d c' (stb d c k) = ywh d c w k + 1)
    (hnm_w : ∀ k < c.nreg 32, nmf d c' (ywh d c w k) = stb d c k + 1)
    (hnm_o : ∀ x < nv d, (∀ k < c.nreg 32, stb d c k ≠ x ∧ ywh d c w k ≠ x) →
      nmf d c' x = nmf d c x) (hk : k ≤ 60 + 20 * c.nreg 32) :
    IDf d W μ L s c' ∧ potD d L c' + k + 20 ≤ potD d L c := by
  have hun := (hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)).1
  refine ⟨hI.next_found hG hμ hL hroot1 hsp hadj hnw hm hwb hK h32 hout hfr (Or.inr hptr)
    (by omega) hbf_b hbf_o hnm_b hnm_w hnm_o, ?_⟩
  have hsl := slack_succ hun hi (c' := c') fun b hb => by
    split_ifs with h
    · subst h; exact hptr
    · exact hfr _ (by omega) (by omega)
  have hlv : liveL d L c' + c.nreg 32 = liveL d L c := liveL_remove (f := stb d c)
    (fun k hk => by
      obtain ⟨a, b, e⟩ := hI.stk k hk; exact ⟨a, b, by omega⟩)
    (fun k hk l hl h => by
      have a := (hI.stk k hk).2.2; have b := (hI.stk l hl).2.2; rw [h] at a; omega)
    (fun k hk => by rw [hbf_b k hk]; omega) hbf_o
  unfold potD
  rw [hK 33 (by omega), hK 34 (by omega)]
  omega

theorem dDead_exec (he : HEnc d W) (hμ : IsMat d μ) (hL : Levels d μ L s) {c c₁ : Config}
    (hI : IDf d W μ L s c) (hsp : 0 < c.nreg 32) (hT : DTop d c c₁) (hwb : WordsBounded W c₁)
    (hex : ¬ c₁.nreg 6 < c₁.nreg 7) :
    ∃ c' k, Exec (inp d) W dDead c₁ c' k ∧ IDf d W μ L s c' ∧ potD d L c' + k + 20 ≤ potD d L c := by
  have hW := he.size9
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  obtain ⟨h27, h1'⟩ : c₁.nreg 27 = 5 * nv d ∧ c₁.nreg 1 = 1 := by
    rw [hT.keep 27 (by omega), hT.keep 1 (by omega)]; exact ⟨hI.consts3.2.1, h1⟩
  obtain ⟨hun, hu0, hLu⟩ := hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)
  have hex' : ptr d c (stb d c (c.nreg 32 - 1)) = off d (stb d c (c.nreg 32 - 1) + 1) := by
    have := hI.ptr_le _ hun; rw [hT.r6, hT.r7] at hex; omega
  unfold dDead
  exec_block
  · config_simp; rw [hT.r5]; omega
  have hmem : ∀ c' : Config, c'.nmem = upd c₁.nmem (c₁.nreg 27 + c₁.nreg 5) (c₁.nreg 1) →
      c'.nmem = upd c.nmem (5 * nv d + stb d c (c.nreg 32 - 1)) 1 := by
    intro c' h; rw [h, h27, h1', hT.r5, hT.mem]
  have hK : ∀ c' : Config, (∀ r, r ≠ 10 → r ≠ 32 → c'.nreg r = c₁.nreg r) → KeepsD c c' :=
    fun c' h => hT.keep.trans fun r hr => h r (by omega) (by omega)
  refine dead_post hμ hL hI hsp hex' ‹_› (hK _ fun r a b => ?_) ?_ ?_ (hmem _ ?_) (by omega)
  · config_simp; simp only [upd_apply, a, b, ↓reduceIte]
  · config_simp; rw [hT.r32, h1']
  · config_simp; exact hT.out
  · config_simp

/-- The configuration after reading the slot and advancing the pointer. -/
structure DAdv (d : List ℕ) (c c₂ : Config) (u : ℕ) : Prop where
  keep : KeepsD c c₂
  r32 : c₂.nreg 32 = c.nreg 32
  r24 : c₂.nreg 24 = c.nreg 32 - 1
  r5 : c₂.nreg 5 = u
  r8 : c₂.nreg 8 = tgt d (ptr d c u)
  mem : c₂.nmem = upd c.nmem (4 * nv d + u) (ptr d c u + 1)
  out : c₂.output = c.output

theorem shift20 {P : Prop} {a k b : ℕ} (h : P ∧ a + (k + 20) + 20 ≤ b) : P ∧ a + k + 40 ≤ b :=
  ⟨h.1, by omega⟩

theorem dTry_exec (he : HEnc d W) (hμ : IsMat d μ) (hL : Levels d μ L s) {c c₃ : Config} {u : ℕ}
    (hI : IDf d W μ L s c) (hsp : 0 < c.nreg 32) (hgu : stb d c (c.nreg 32 - 1) = u)
    (hA : DAdv d c c₃ u) (h9 : c₃.nreg 9 = μ (tgt d (ptr d c u)))
    (hnw : nmf d c (tgt d (ptr d c u)) = 0) (hmw : μ (tgt d (ptr d c u)) ≠ 0)
    (hw₃ : WordsBounded W c₃) (hi : ptr d c u < off d (u + 1)) :
    ∃ c' k, Exec (inp d) W dTry c₃ c' k ∧ IDf d W μ L s c' ∧ potD d L c' + k + 40 ≤ potD d L c := by
  have hW := he.size9
  have hc := hI.wb
  obtain ⟨hC, hC2, hC3⟩ := consts_of_keepsD hI.consts hI.consts2 hI.consts3 hA.keep
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  obtain ⟨h17, h18, h19, h20, h21⟩ := hC2
  obtain ⟨h26, h27, h28, h29, h30, h31⟩ := hC3
  have hspn := hI.sp_lt hsp
  obtain ⟨hun, hu0, hLu⟩ := hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)
  rw [hgu] at hun hu0 hLu
  generalize hgw : tgt d (ptr d c u) = w at h9 hnw hmw
  have hu'n : μ w - 1 < nv d := (hμ.1 _ (by rw [(hμ.2 _ hmw).2]; omega)).1
  have hLle := hI.Lle u; have hLle' := hI.Lle (μ w - 1)
  have hlv : ∀ x < nv d, c₃.nmem (c₃.nreg 19 + x) = L x := fun x hx => by
    rw [hA.mem, h19, upd_other _ _ _ (by omega), ← hI.levm x]; simp [lev, hx]
  have hl1 : c₃.nmem (c₃.nreg 19 + c₃.nreg 5) = L u := by rw [hA.r5]; exact hlv u hun
  have hl2 : c₃.nmem (c₃.nreg 19 + (c₃.nreg 9 - c₃.nreg 1)) = L (μ w - 1) := by
    rw [h9, h1]; exact hlv _ hu'n
  have hl3 : c₃.nmem (c₃.nreg 27 + (c₃.nreg 9 - c₃.nreg 1)) = bfl d c (μ w - 1) := by
    rw [h9, h1, hA.mem, h27, upd_other _ _ _ (by omega)]; rfl
  have hK : ∀ c' : Config, (∀ r, r = 9 ∨ r = 10 ∨ r = 22 ∨ r = 23 ∨ r = 25 ∨ r = 32 ∨
      c'.nreg r = c₃.nreg r) → KeepsD c c' := fun c' h => hA.keep.trans fun r hr => by
    rcases h r with h | h | h | h | h | h | h <;> first | (subst h; omega) | exact h
  have hH : ∀ c' : Config, c'.nmem = c₃.nmem → c'.nmem = upd c.nmem
      (4 * nv d + stb d c (c.nreg 32 - 1)) (ptr d c (stb d c (c.nreg 32 - 1)) + 1) := by
    intro c' h; rw [h, hA.mem, hgu]
  unfold dTry
  refine spec_seq ?_
  exec_block
  · config_simp; rw [hA.r5]; omega
  · config_simp; rw [h9, h1]; omega
  · config_simp; rw [hl1]; omega
  config_simp
  simp only [hl1, hl2] at *
  by_cases ha : L u < s + 1
  · refine spec_ifLtN_true (by config_simp; rw [h31]; exact ha) ?_
    by_cases hb1 : L (μ w - 1) < L u + 1
    · refine spec_ifLtN_true (by config_simp; rw [h1]; exact hb1) ?_
      refine spec_skip ‹_› ?_
      refine shift20 (skip_post hL hI hsp (by rw [hgu]; exact hi) (by
          rw [hgu, hgw]; exact Or.inr ⟨hmw, Or.inl (by omega)⟩) ‹_›
        (hK _ fun r => by config_simp; simp only [upd_apply]; split_ifs <;> omega)
        (by config_simp; exact hA.r32) (by config_simp; exact hA.out) (hH _ (by config_simp))
        (by omega))
    refine spec_ifLtN_false (by config_simp; rw [h1]; exact hb1) ?_
    by_cases hb2 : L u + 1 < L (μ w - 1)
    · refine spec_ifLtN_true (by config_simp; rw [h1]; exact hb2) ?_
      refine spec_skip ‹_› ?_
      refine shift20 (skip_post hL hI hsp (by rw [hgu]; exact hi) (by
          rw [hgu, hgw]; exact Or.inr ⟨hmw, Or.inl (by omega)⟩) ‹_›
        (hK _ fun r => by config_simp; simp only [upd_apply]; split_ifs <;> omega)
        (by config_simp; exact hA.r32) (by config_simp; exact hA.out) (hH _ (by config_simp))
        (by omega))
    refine spec_ifLtN_false (by config_simp; rw [h1]; exact hb2) ?_
    refine spec_seq ?_
    exec_block
    · config_simp; rw [h9, h1]; omega
    config_simp
    simp only [hl3] at *
    by_cases hbf : bfl d c (μ w - 1) = 0
    · refine spec_ifLtN_false (by config_simp; omega) ?_
      unfold dPush
      exec_block
      · config_simp; rw [hA.r24]; omega
      · config_simp; rw [hA.r32]; omega
      · config_simp; rw [hA.r32, h1]; omega
      refine shift20 (push_post hμ hL hI hsp (by rw [hgu]; exact hi) (by rw [hgu, hgw]; exact hnw)
        (by rw [hgu, hgw]; exact hmw) (by rw [hgu, hgw]; omega) (by rw [hgu]; exact ha)
        (by rw [hgu, hgw]; exact hbf)
        ‹_› (hK _ fun r => by config_simp; simp only [upd_apply]; split_ifs <;> omega)
        (by config_simp; rw [hA.r32, h1]) (by config_simp; exact hA.out) ?_ (by omega))
      config_simp
      simp only [hgu, hA.mem, h30, hA.r24, hA.r8, hgw, h29, hA.r32, h9, h1]
    · refine spec_ifLtN_true (by config_simp; omega) ?_
      refine spec_skip ‹_› ?_
      refine shift20 (skip_post hL hI hsp (by rw [hgu]; exact hi) (by
          rw [hgu, hgw]; exact Or.inr ⟨hmw, Or.inr (Or.inr (Or.inl hbf))⟩) ‹_›
        (hK _ fun r => by config_simp; simp only [upd_apply]; split_ifs <;> omega)
        (by config_simp; exact hA.r32) (by config_simp; exact hA.out) (hH _ (by config_simp))
        (by omega))
  · refine spec_ifLtN_false (by config_simp; rw [h31]; exact ha) ?_
    refine spec_skip ‹_› ?_
    refine shift20 (skip_post hL hI hsp (by rw [hgu]; exact hi) (by
        rw [hgu, hgw]; exact Or.inr ⟨hmw, Or.inr (Or.inl (by omega))⟩) ‹_›
      (hK _ fun r => by config_simp; simp only [upd_apply]; split_ifs <;> omega)
      (by config_simp; exact hA.r32) (by config_simp; exact hA.out) (hH _ (by config_simp))
      (by omega))

theorem IDf.recOK (hG : GraphOK d) (hL : Levels d μ L s) {c : Config} (hI : IDf d W μ L s c)
    (hsp : 0 < c.nreg 32) {w : ℕ} (hadj : GAdj d (stb d c (c.nreg 32 - 1)) w) (hm : μ w = 0) :
    RecOK d w c := by
  have hsk := hI.stk
  have hsb_inj : ∀ k < c.nreg 32, ∀ l < c.nreg 32, stb d c k = stb d c l → k = l :=
    fun k hk l hl h => by
      have a := (hsk k hk).2.2; have b := (hsk l hl).2.2; rw [h] at a; omega
  have hsB : ∀ k < c.nreg 32, IsBlack d (stb d c k) := fun k hk =>
    hL.lblack _ (by rw [(hsk k hk).2.2]; omega)
  have hyadj : ∀ k < c.nreg 32, GAdj d (stb d c k) (ywh d c w k) := fun k hk => by
    unfold ywh; split_ifs with h
    · exact (hI.stkw k h).1
    · have : k = c.nreg 32 - 1 := by omega
      rw [this]; exact hadj
  have hyW : ∀ k < c.nreg 32, IsWhite d (ywh d c w k) := fun k hk =>
    hG.bip _ _ (hyadj k hk) (hsB k hk)
  have hymu : ∀ k < c.nreg 32, μ (ywh d c w k) =
      if k + 1 < c.nreg 32 then stb d c (k + 1) + 1 else 0 := fun k hk => by
    unfold ywh; split_ifs with h
    · exact (hI.stkw k h).2.1
    · exact hm
  refine ⟨fun k hk => ⟨(hsk k hk).1, (hyW k hk).1⟩, hsb_inj, fun k hk l hl h => ?_,
    fun k hk l hl h => not_black_white (hsB k hk) (h ▸ hyW l hl)⟩
  have a := hymu k hk; have b := hymu l hl; rw [h] at a
  rw [a] at b
  by_cases h1 : k + 1 < c.nreg 32 <;> by_cases h2 : l + 1 < c.nreg 32 <;>
    simp only [h1, h2, ↓reduceIte] at b
  · have := hsb_inj _ h1 _ h2 (by omega); omega
  · omega
  · omega
  · omega

theorem dFound_exec (he : HEnc d W) (hμ : IsMat d μ) (hL : Levels d μ L s)
    (hroot1 : ∀ b, L b = 1 → μ b = 0) {c c₃ : Config} {u : ℕ}
    (hI : IDf d W μ L s c) (hsp : 0 < c.nreg 32) (hgu : stb d c (c.nreg 32 - 1) = u)
    (hA : DAdv d c c₃ u) (hnw : nmf d c (tgt d (ptr d c u)) = 0) (hmw : μ (tgt d (ptr d c u)) = 0)
    (hw₃ : WordsBounded W c₃) (hi : ptr d c u < off d (u + 1)) :
    ∃ c' k, Exec (inp d) W dFound c₃ c' k ∧ IDf d W μ L s c' ∧
      potD d L c' + k + 40 ≤ potD d L c := by
  have hW := he.size9
  have hG := he.menc.graph
  obtain ⟨hC, hC2, hC3⟩ := consts_of_keepsD hI.consts hI.consts2 hI.consts3 hA.keep
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  obtain ⟨h17, h18, h19, h20, h21⟩ := hC2
  obtain ⟨h26, h27, h28, h29, h30, h31⟩ := hC3
  have hspn := hI.sp_lt hsp
  have hun := (hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)).1
  rw [hgu] at hun
  generalize hgw : tgt d (ptr d c u) = w at hnw hmw
  have hadj : GAdj d (stb d c (c.nreg 32 - 1)) w := by
    rw [hgu, ← hgw]
    exact ⟨black_atom (hL.lblack u (by
      have := (hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)).2.2; rw [hgu] at this; omega)),
      ptr d c u, hI.ptr_ge u hun, hi, rfl⟩
  set c₄ : Config := { c₃ with nreg := upd c₃.nreg 24 (c₃.nreg 0) } with hc₄
  have hw₄ : WordsBounded W c₄ := (Exec.copyN (P := inp d) hw₃ 24 0).wb_right
  have hm4 : ∀ a, a ≠ 4 * nv d + u → c₄.nmem a = c.nmem a := fun a ha => by
    simp only [hc₄, hA.mem, upd_other _ _ _ ha]
  have e32 : c₄.nreg 32 = c.nreg 32 := by simp only [hc₄]; config_simp; exact hA.r32
  have hst : stb d c₄ = stb d c := funext fun k => hm4 _ (by omega)
  have hsw : stw d c₄ = stw d c := funext fun k => hm4 _ (by omega)
  have hyw : ywh d c₄ w = ywh d c w := funext fun k => by simp only [ywh, e32, hsw]
  have hrec : RecOK d w c₄ := by
    unfold RecOK; rw [hst, hyw, e32]; exact hI.recOK hG hL hsp hadj hmw
  have hR : RecRegs d w c₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hc₄] <;> config_simp
    all_goals first | assumption | omega | (rw [hA.r8, hgw]) | (rw [hA.r32]; omega)
  obtain ⟨c₅, k₅, e₅, hIR, h24, hk₅⟩ := recLoop_exec hW hrec hR hw₄ (by simp only [hc₄]; config_simp; exact h0)
  unfold dFound
  refine ⟨_, _, .seq (Exec.copyN hw₃ 24 0) (.seq e₅ (Exec.copyN hIR.wb 32 0)), ?_⟩
  have hr5 : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 22 → r ≠ 23 → r ≠ 24 → c₅.nreg r = c₃.nreg r :=
    fun r a b e f g => by rw [hIR.regs r a b e f g]; simp only [hc₄]; config_simp; simp [g]
  rw [e32] at h24
  refine shift20 (found_post hG hμ hL hroot1 hI hsp (by rw [hgu]; exact hi) hadj hnw hmw
    (Exec.copyN (P := inp d) hIR.wb 32 0).wb_right (fun r hr => ?_) ?_ ?_ (fun a ha hne => ?_) ?_
    (fun k hk => ?_) (fun x hx hne => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun x hx hne => ?_)
    (by rw [e32] at hk₅; omega))
  · config_simp
    rw [upd_other _ _ _ (by omega), hr5 r (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hA.keep r hr
  · config_simp; rw [hr5 0 (by omega) (by omega) (by omega) (by omega) (by omega), h0]
  · config_simp; rw [hIR.out]; simp only [hc₄]; exact hA.out
  · config_simp; rw [hIR.mem a ha, hm4 a (by rw [hgu] at hne; exact hne)]
  · show c₅.nmem _ = _
    rw [hgu, hIR.mem _ (by omega)]; simp only [hc₄, hA.mem, upd_same]
  · show c₅.nmem _ = _
    have := hIR.bf_b k (by omega); rw [hst] at this; exact this
  · show c₅.nmem _ = _
    have := hIR.bf_o x hx fun k hk => by rw [hst]; exact hne k (by omega)
    unfold bfl at this; rw [this, hm4 _ (by omega)]; rfl
  · show nmf d c₅ _ = _
    have := hIR.nm_b k (by omega); rw [hst, hyw] at this; exact this
  · show nmf d c₅ _ = _
    have := hIR.nm_w k (by omega); rw [hst, hyw] at this; exact this
  · show nmf d c₅ _ = _
    have := hIR.nm_o x hx fun k hk => by rw [hst, hyw]; exact hne k (by omega)
    rw [this]; simp only [nmf, hx, ↓reduceIte]; exact hm4 _ (by omega)

theorem dAdv2_exec (he : HEnc d W) (hμ : IsMat d μ) (hL : Levels d μ L s)
    (hroot1 : ∀ b, L b = 1 → μ b = 0) {c c₂ : Config} {u : ℕ}
    (hI : IDf d W μ L s c) (hsp : 0 < c.nreg 32) (hgu : stb d c (c.nreg 32 - 1) = u)
    (hA : DAdv d c c₂ u) (h9 : c₂.nreg 9 = nmf d c (tgt d (ptr d c u)))
    (hw₂ : WordsBounded W c₂) (hi : ptr d c u < off d (u + 1)) :
    ∃ c' k, Exec (inp d) W (.ifLtN 0 9 .skip (.seq (.instr (.loadN 9 8)) (.ifLtN 0 9 dTry dFound)))
      c₂ c' k ∧ IDf d W μ L s c' ∧ potD d L c' + k + 30 ≤ potD d L c := by
  obtain ⟨hC, hC2, hC3⟩ := consts_of_keepsD hI.consts hI.consts2 hI.consts3 hA.keep
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  have hun := (hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)).1
  rw [hgu] at hun
  have hm : ptr d c u < ns d := by
    have := off_le_off_of_mono he.menc.off_mono (u := u + 1) (v := nv d) hun le_rfl
    rw [he.menc.off_last] at this; omega
  have hwn : tgt d (ptr d c u) < nv d := he.menc.tgt_lt _ hm
  by_cases hnz : nmf d c (tgt d (ptr d c u)) = 0
  · refine spec_ifLtN_false (by rw [h9, h0]; omega) ?_
    refine spec_seq ?_
    refine ⟨_, 1, Exec.loadN hw₂ 9 8, ?_⟩
    have hw₃ := (Exec.loadN (P := inp d) hw₂ 9 8).wb_right
    have hA3 : DAdv d c { c₂ with nreg := upd c₂.nreg 9 (c₂.nmem (c₂.nreg 8)) } u :=
      ⟨hA.keep.trans fun r hr => by config_simp; rw [upd_other _ _ _ (by omega)],
        by config_simp; exact hA.r32, by config_simp; exact hA.r24, by config_simp; exact hA.r5,
        by config_simp; exact hA.r8, by config_simp; exact hA.mem, by config_simp; exact hA.out⟩
    have h93 : c₂.nmem (c₂.nreg 8) = μ (tgt d (ptr d c u)) := by
      rw [hA.mem, hA.r8, upd_other _ _ _ (by omega)]; exact hI.mate _ hwn
    by_cases hmz : μ (tgt d (ptr d c u)) = 0
    · refine spec_ifLtN_false (by config_simp; rw [h93, h0]; omega) ?_
      obtain ⟨c', k, e, hI', hp⟩ := dFound_exec he hμ hL hroot1 hI hsp hgu hA3 hnz hmz hw₃ hi
      exact ⟨c', k, e, hI', by omega⟩
    · refine spec_ifLtN_true (by config_simp; rw [h93, h0]; omega) ?_
      obtain ⟨c', k, e, hI', hp⟩ := dTry_exec he hμ hL hI hsp hgu hA3
        (by config_simp; exact h93) hnz hmz hw₃ hi
      exact ⟨c', k, e, hI', by omega⟩
  · refine spec_ifLtN_true (by rw [h9, h0]; omega) ?_
    refine spec_skip hw₂ ?_
    obtain ⟨hI', hp⟩ := skip_post (k := 11) hL hI hsp (by rw [hgu]; exact hi)
      (by rw [hgu]; exact Or.inl hnz) hw₂ hA.keep hA.r32 hA.out (by rw [hA.mem, hgu]) (by omega)
    exact ⟨hI', by omega⟩

theorem dAdv_exec (he : HEnc d W) (hμ : IsMat d μ) (hL : Levels d μ L s)
    (hroot1 : ∀ b, L b = 1 → μ b = 0) {c c₁ : Config}
    (hI : IDf d W μ L s c) (hsp : 0 < c.nreg 32) (hT : DTop d c c₁) (hw₁ : WordsBounded W c₁)
    (hi : c₁.nreg 6 < c₁.nreg 7) :
    ∃ c' k, Exec (inp d) W dAdv c₁ c' k ∧ IDf d W μ L s c' ∧ potD d L c' + k + 20 ≤ potD d L c := by
  have hs := he.menc.size; have hW := he.size9
  have hc := hI.wb
  obtain ⟨hC, hC2, hC3⟩ := consts_of_keepsD hI.consts hI.consts2 hI.consts3 hT.keep
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  obtain ⟨h17, h18, h19, h20, h21⟩ := hC2
  obtain ⟨h26, h27, h28, h29, h30, h31⟩ := hC3
  have hspn := hI.sp_lt hsp
  obtain ⟨hun, hu0, hLu⟩ := hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)
  generalize hgu : stb d c (c.nreg 32 - 1) = u at hun hu0 hLu
  have hT5 : c₁.nreg 5 = u := hgu ▸ hT.r5
  have hT6 : c₁.nreg 6 = ptr d c u := hgu ▸ hT.r6
  have hT7 : c₁.nreg 7 = off d (u + 1) := hgu ▸ hT.r7
  rw [hT6, hT7] at hi
  have hge := hI.ptr_ge u hun
  have hm : c₁.nreg 6 < ns d := by
    have := off_le_off_of_mono he.menc.off_mono (u := u + 1) (v := nv d) hun le_rfl
    rw [he.menc.off_last] at this; omega
  have hwn : tgt d (c₁.nreg 6) < nv d := he.menc.tgt_lt _ hm
  have hadj : GAdj d u (tgt d (ptr d c u)) :=
    ⟨black_atom (hL.lblack u (by omega)), ptr d c u, hge, hi, rfl⟩
  have e₁ := readSlot_exec' (by intro i; exact he.menc.word_le i) (by omega) c₁ hw₁
    ⟨h0, h1, h2, h3, h4, h14, h16⟩ hm
  have hw₂ := e₁.wb_right
  unfold dAdv
  refine spec_seq ⟨_, 5, e₁, ?_⟩
  unfold afterRead at hw₂ ⊢
  refine spec_seq ?_
  exec_block
  · config_simp; omega
  · config_simp; have := hw₁.1 6; omega
  · config_simp; omega
  config_simp
  have key : ∀ c₂, DAdv d c c₂ u → c₂.nreg 9 = nmf d c (tgt d (ptr d c u)) →
      WordsBounded W c₂ → ∃ c' k₂, Exec (inp d) W
      (.ifLtN 0 9 .skip (.seq (.instr (.loadN 9 8)) (.ifLtN 0 9 dTry dFound))) c₂ c' k₂ ∧
      IDf d W μ L s c' ∧ potD d L c' + (5 + (5 + k₂)) + 20 ≤ potD d L c := by
    intro c₂ hA h9 hw
    obtain ⟨c', k, e, hI', hp⟩ := dAdv2_exec he hμ hL hroot1 hI hsp hgu hA h9 hw hi
    exact ⟨c', k, e, hI', by omega⟩
  refine key _ ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ‹_›
  · rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;> config_simp <;> exact hT.keep _ (by omega)
  · config_simp; exact hT.r32
  · config_simp; exact hT.r24
  · config_simp; exact hT5
  · config_simp; rw [hT6]
  · config_simp; rw [h26, hT5, hT6, h1, hT.mem]
  · config_simp; exact hT.out
  · config_simp
    rw [upd_other _ _ _ (by rw [h26, h28, hT5]; omega), hT.mem, h28, hT6]
    simp [nmf, ← hT6, hwn]

theorem dStep_exec (he : HEnc d W) (hμ : IsMat d μ) (hL : Levels d μ L s)
    (hroot1 : ∀ b, L b = 1 → μ b = 0) (c : Config) (hI : IDf d W μ L s c)
    (hsp : 0 < c.nreg 32) :
    ∃ c' k, Exec (inp d) W dStep c c' k ∧ IDf d W μ L s c' ∧ potD d L c' + k + 5 ≤ potD d L c := by
  have hs := he.menc.size; have hW := he.size9
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  obtain ⟨h17, h18, h19, h20, h21⟩ := hI.consts2
  obtain ⟨h26, h27, h28, h29, h30, h31⟩ := hI.consts3
  have hspn := hI.sp_lt hsp
  obtain ⟨hun, hu0, hLu⟩ := hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)
  have hum : c.nmem (c.nreg 29 + (c.nreg 32 - c.nreg 1)) = stb d c (c.nreg 32 - 1) := by
    rw [h29, h1]; rfl
  have hpm : c.nmem (c.nreg 26 + stb d c (c.nreg 32 - 1)) = ptr d c (stb d c (c.nreg 32 - 1)) := by
    rw [h26]; rfl
  have hoff1 : ∀ v, (inp d).data.getD (v + c.nreg 3 + c.nreg 1) 0 = off d (v + 1) := fun v => by
    simp only [inp, off, word, h3, h1]; congr 1; omega
  have key : ∀ c₁, DTop d c c₁ → WordsBounded W c₁ → ∃ c' k₂,
      Exec (inp d) W (.ifLtN 6 7 dAdv dDead) c₁ c' k₂ ∧ IDf d W μ L s c' ∧
        potD d L c' + (8 + k₂) + 5 ≤ potD d L c := by
    intro c₁ hT hw₁
    by_cases hi : c₁.nreg 6 < c₁.nreg 7
    · refine spec_ifLtN_true hi ?_
      obtain ⟨c', k, e, hI', hp⟩ := dAdv_exec he hμ hL hroot1 hI hsp hT hw₁ hi
      exact ⟨c', k, e, hI', by omega⟩
    · refine spec_ifLtN_false hi ?_
      obtain ⟨c', k, e, hI', hp⟩ := dDead_exec he hμ hL hI hsp hT hw₁ hi
      exact ⟨c', k, e, hI', by omega⟩
  unfold dStep
  refine spec_seq ?_
  exec_block
  · config_simp; omega
  · config_simp; rw [hum]; omega
  · config_simp; rw [hum]; omega
  · config_simp; rw [hum]; omega
  · exact he.menc.word_le _
  config_simp
  simp only [hum] at *
  simp only [hpm, hoff1] at *
  refine key _ ⟨fun r hr => ?_, by config_simp, by config_simp, by config_simp, by config_simp,
    by config_simp; rw [h1], by config_simp, by config_simp⟩ ‹_›
  config_simp
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp

end steps

/-! ### The root step -/

section root
variable {d : List ℕ} {W : ℕ} {μ L : ℕ → ℕ} {s : ℕ}

theorem consts_of_regs {c c' : Config} (hC : Consts d c) (hC2 : Consts2 d c) (hC3 : Consts3 d s c)
    (h : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 32 → r ≠ 33 → r ≠ 34 → c'.nreg r = c.nreg r) :
    Consts d c' ∧ Consts2 d c' ∧ Consts3 d s c' := by
  have hK : Keeps c c' := fun r hr => h r (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨a, b⟩ := consts_of_keeps hC hC2 hK
  obtain ⟨h26, h27, h28, h29, h30, h31⟩ := hC3
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega)] <;> assumption

/-- **Advance the root.** -/
theorem IDf.next_root_adv {c c' : Config} (hI : IDf d W μ L s c) (h32 : c.nreg 32 = 0)
    (h33 : c.nreg 33 < nv d)
    (hcond : c.nreg 34 ≠ 0 ∨ L (c.nreg 33) ≠ 1 ∨ bfl d c (c.nreg 33) ≠ 0)
    (hwb : WordsBounded W c')
    (hr : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 33 → r ≠ 34 → c'.nreg r = c.nreg r)
    (h33' : c'.nreg 33 = c.nreg 33 + 1) (h34' : c'.nreg 34 = 0) (hout : c'.output = c.output)
    (hmem : c'.nmem = c.nmem) :
    IDf d W μ L s c' ∧ potD d L c' + 60 ≤ potD d L c := by
  obtain ⟨hC, hC2, hC3⟩ := consts_of_regs hI.consts hI.consts2 hI.consts3
    fun r a b _ e f => hr r a b e f
  have e32 : c'.nreg 32 = c.nreg 32 := hr 32 (by omega) (by omega) (by omega) (by omega)
  have hb : bfl d c' = bfl d c := by funext x; simp [bfl, hmem]
  have hn : nmf d c' = nmf d c := by funext x; simp [nmf, hmem]
  have hp : ptr d c' = ptr d c := by funext x; simp [ptr, hmem]
  have hsb : stb d c' = stb d c := by funext x; simp [stb, hmem]
  have hsw : stw d c' = stw d c := by funext x; simp [stw, hmem]
  have hl : lev d c' = lev d c := by funext x; simp [lev, hmem]
  have hH : ∀ b w, Handled d μ L s c b w → Handled d μ L s c' b w := fun b w h => by
    unfold Handled at h ⊢; rw [hn, hb, hsb, e32]; exact h
  refine ⟨⟨hwb, hC, hC2, hC3, fun v hv => by rw [hmem]; exact hI.mate v hv,
    fun x => by rw [hl]; exact hI.levm x, hn ▸ hI.np, fun b hb' => by rw [hb, hn]; exact hI.bf_used b hb',
    fun b hb' => by rw [hb]; exact hI.bf_le b hb', fun b hb' h => by rw [hb] at h; exact hI.bf_black b hb' h,
    by rw [e32]; exact hI.sp_le, fun k hk => by omega, fun k hk => by omega,
    fun b hb' h => by rw [hb] at h; rw [hn]; exact hI.dead b hb' h,
    fun b hb' => by rw [hp]; exact hI.ptr_ge b hb', fun b hb' => by rw [hp]; exact hI.ptr_le b hb',
    fun b hb' h i h1 h2 => by rw [hb] at h; rw [hp] at h2; exact hH _ _ (hI.handled b hb' h i h1 h2),
    fun r hr' hLr => ?_, fun h => by omega, fun _ _ _ => Or.inr h34', hout.trans hI.out, hI.Lle⟩, ?_⟩
  · rw [hb]
    rw [h33'] at hr'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with hr' | rfl
    · exact hI.roots r hr' hLr
    · rcases hcond with h | h | h
      · rcases hI.rootdone h32 h33 hLr with h' | h'
        · exact h'
        · exact absurd h' h
      · exact absurd hLr h
      · exact h
  · have : slack d c' = slack d c := slack_eq fun b _ => by rw [hp]
    have : liveL d L c' = liveL d L c := liveL_eq fun b _ => by rw [hb]
    unfold potD
    rw [h33', h34']
    split_ifs <;> omega

/-- **Start the search from the root.** -/
theorem IDf.next_root_push (hμ : IsMat d μ) (hL : Levels d μ L s) {c c' : Config}
    (hI : IDf d W μ L s c) (h32 : c.nreg 32 = 0)
    (h33 : c.nreg 33 < nv d) (h34 : c.nreg 34 = 0) (hL1 : L (c.nreg 33) = 1)
    (hb0 : bfl d c (c.nreg 33) = 0) (hwb : WordsBounded W c')
    (hr : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 32 → r ≠ 34 → c'.nreg r = c.nreg r)
    (h32' : c'.nreg 32 = 1) (h34' : c'.nreg 34 = 1) (hout : c'.output = c.output)
    (hmem : c'.nmem = upd c.nmem (7 * nv d) (c.nreg 33)) :
    IDf d W μ L s c' ∧ potD d L c' + 40 ≤ potD d L c := by
  obtain ⟨hC, hC2, hC3⟩ := consts_of_regs hI.consts hI.consts2 hI.consts3
    fun r a b e _ f => hr r a b e f
  have e33 : c'.nreg 33 = c.nreg 33 := hr 33 (by omega) (by omega) (by omega) (by omega)
  have hb : ∀ x < nv d, bfl d c' x = bfl d c x := fun x hx => by
    simp only [bfl, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hn : nmf d c' = nmf d c := by
    funext x; simp only [nmf, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hp : ∀ x < nv d, ptr d c' x = ptr d c x := fun x hx => by
    simp only [ptr, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hl : ∀ x, lev d c' x = lev d c x := fun x => by
    simp only [lev, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hs0 : stb d c' 0 = c.nreg 33 := by simp [stb, hmem]
  have hH : ∀ b w, Handled d μ L s c b w → Handled d μ L s c' b w := fun b w h => by
    unfold Handled at h ⊢
    rw [hn]
    rcases h with h | ⟨hm, h⟩
    · exact Or.inl h
    · right; refine ⟨hm, ?_⟩
      rcases h with h | h | h | ⟨k, hk, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; left
        have hx : μ w - 1 < nv d := (hμ.1 _ (by rw [(hμ.2 _ hm).2]; omega)).1
        rw [hb _ hx]; exact h
      · omega
  refine ⟨⟨hwb, hC, hC2, hC3, fun v hv => by rw [hmem, upd_other _ _ _ (by omega)]; exact hI.mate v hv,
    fun x => by rw [hl]; exact hI.levm x, hn ▸ hI.np, fun b hb' => by rw [hb b hb', hn]; exact hI.bf_used b hb',
    fun b hb' => by rw [hb b hb']; exact hI.bf_le b hb',
    fun b hb' h => by rw [hb b hb'] at h; exact hI.bf_black b hb' h,
    by rw [h32']; omega, fun k hk => ?_, fun k hk => by omega,
    fun b hb' h => by rw [hb b hb'] at h; rw [hn]; exact hI.dead b hb' h,
    fun b hb' => by rw [hp b hb']; exact hI.ptr_ge b hb',
    fun b hb' => by rw [hp b hb']; exact hI.ptr_le b hb',
    fun b hb' h i h1 h2 => by
      rw [hb b hb'] at h; rw [hp b hb'] at h2; exact hH _ _ (hI.handled b hb' h i h1 h2),
    fun r hr' hLr => ?_, fun _ => ⟨by rw [hs0, e33], by rw [e33]; exact h33⟩, fun h => by omega,
    hout.trans hI.out, hI.Lle⟩, ?_⟩
  · obtain rfl : k = 0 := by omega
    rw [hs0]; exact ⟨h33, by rw [hb _ h33]; exact hb0, by rw [hL1]⟩
  · rw [e33] at hr'
    have hrn : r < nv d := (hL.lblack r (by omega)).1
    rw [hb r hrn]; exact hI.roots r hr' hLr
  · have : slack d c' = slack d c := slack_eq hp
    have : liveL d L c' = liveL d L c := liveL_eq hb
    unfold potD
    rw [e33, h34', h34]
    simp only [↓reduceIte, one_ne_zero]
    omega

theorem rootStep_exec (he : HEnc d W) (hμ : IsMat d μ) (hL : Levels d μ L s) (c : Config)
    (hI : IDf d W μ L s c) (h32 : c.nreg 32 = 0) (h33 : c.nreg 33 < nv d) :
    ∃ c' k, Exec (inp d) W rootStep c c' k ∧ IDf d W μ L s c' ∧ potD d L c' + k + 4 ≤ potD d L c := by
  have hW := he.size9
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  obtain ⟨h17, h18, h19, h20, h21⟩ := hI.consts2
  obtain ⟨h26, h27, h28, h29, h30, h31⟩ := hI.consts3
  have hadv : ∀ (k : ℕ) (c' : Config), k ≤ 50 → c.nreg 34 ≠ 0 ∨ L (c.nreg 33) ≠ 1 ∨
      bfl d c (c.nreg 33) ≠ 0 → WordsBounded W c' →
      (∀ r, r ≠ 9 → r ≠ 10 → r ≠ 33 → r ≠ 34 → c'.nreg r = c.nreg r) →
      c'.nreg 33 = c.nreg 33 + 1 → c'.nreg 34 = 0 → c'.output = c.output → c'.nmem = c.nmem →
      IDf d W μ L s c' ∧ potD d L c' + k + 4 ≤ potD d L c := by
    intro k c' hk hcond hw hr a b e f
    obtain ⟨h1', h2'⟩ := hI.next_root_adv h32 h33 hcond hw hr a b e f
    exact ⟨h1', by omega⟩
  have hlv : c.nmem (c.nreg 19 + c.nreg 33) = L (c.nreg 33) := by
    rw [h19, ← hI.levm]; simp [lev, h33]
  have hbf : c.nmem (c.nreg 27 + c.nreg 33) = bfl d c (c.nreg 33) := by rw [h27]; rfl
  have hLle := hI.Lle (c.nreg 33)
  unfold rootStep advRoot
  by_cases h34 : 0 < c.nreg 34
  · refine spec_ifLtN_true (by rw [h0]; exact h34) ?_
    exec_block
    · omega
    refine hadv _ _ (by omega) (Or.inl (by omega)) ‹_› (fun r a b e f => ?_) (by config_simp; rw [h1])
      (by config_simp; exact h0) (by config_simp) (by config_simp)
    config_simp; simp only [upd_apply, e, f, ↓reduceIte]
  refine spec_ifLtN_false (by rw [h0]; exact h34) ?_
  refine spec_seq ?_
  exec_block
  · omega
  config_simp
  simp only [hlv] at *
  by_cases hgt : 1 < L (c.nreg 33)
  · refine spec_ifLtN_true (by config_simp; rw [h21]; exact hgt) ?_
    exec_block
    · config_simp; omega
    refine hadv _ _ (by omega) (Or.inr (Or.inl (by omega))) ‹_› (fun r a b e f => ?_)
      (by config_simp; rw [h1]) (by config_simp; exact h0) (by config_simp) (by config_simp)
    config_simp; simp only [upd_apply, a, b, e, f, ↓reduceIte]
  refine spec_ifLtN_false (by config_simp; rw [h21]; exact hgt) ?_
  by_cases hpos : 0 < L (c.nreg 33)
  · refine spec_ifLtN_true (by config_simp; rw [h0]; exact hpos) ?_
    refine spec_seq ?_
    exec_block
    · config_simp; omega
    config_simp
    simp only [hbf] at *
    by_cases hb0 : 0 < bfl d c (c.nreg 33)
    · refine spec_ifLtN_true (by config_simp; rw [h0]; exact hb0) ?_
      exec_block
      · config_simp; omega
      refine hadv _ _ (by omega) (Or.inr (Or.inr (by omega))) ‹_› (fun r a b e f => ?_)
        (by config_simp; rw [h1]) (by config_simp; exact h0) (by config_simp) (by config_simp)
      config_simp; simp only [upd_apply, a, b, e, f, ↓reduceIte]
    · refine spec_ifLtN_false (by config_simp; rw [h0]; exact hb0) ?_
      exec_block
      · config_simp; omega
      obtain ⟨h1', h2'⟩ := hI.next_root_push hμ hL h32 h33 (by omega) (by omega) (by omega) ‹_›
        (fun r a b e f => by config_simp; simp only [upd_apply, a, b, e, f, ↓reduceIte])
        (by config_simp; exact h1) (by config_simp; exact h1) (by config_simp)
        (by config_simp; rw [h29, h0, Nat.add_zero])
      exact ⟨h1', by omega⟩
  · refine spec_ifLtN_false (by config_simp; rw [h0]; exact hpos) ?_
    exec_block
    · config_simp; omega
    refine hadv _ _ (by omega) (Or.inr (Or.inl (by omega))) ‹_› (fun r a b e f => ?_)
      (by config_simp; rw [h1]) (by config_simp; exact h0) (by config_simp) (by config_simp)
    config_simp; simp only [upd_apply, a, b, e, f, ↓reduceIte]

/-- **The search of a phase on the machine.** -/
theorem dfs_exec (he : HEnc d W) (hμ : IsMat d μ) (hL : Levels d μ L s)
    (hroot1 : ∀ b, L b = 1 → μ b = 0) (c : Config) (hI : IDf d W μ L s c) :
    ∃ c' k, Exec (inp d) W dfs c c' k ∧ IDf d W μ L s c' ∧ c'.nreg 32 = 0 ∧
      nv d ≤ c'.nreg 33 ∧ k ≤ potD d L c + 2 := by
  unfold dfs
  obtain ⟨c', k, e, hI', hn, hk⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 33) (b := 2)
    (body := dfsBody) (IDf d W μ L s)
    (potD d L) (fun c h => h.wb) (fun c hc hlt => by
      have h0 := hc.consts.1; have h2 := hc.consts.2.2.1
      unfold dfsBody
      by_cases hsp : 0 < c.nreg 32
      · refine spec_ifLtN_true (by rw [h0]; exact hsp) ?_
        obtain ⟨c', k, e, hI', hp⟩ := dStep_exec he hμ hL hroot1 c hc hsp
        exact ⟨c', k, e, hI', by omega⟩
      · refine spec_ifLtN_false (by rw [h0]; exact hsp) ?_
        obtain ⟨c', k, e, hI', hp⟩ := rootStep_exec he hμ hL c hc (by omega) (by rw [h2] at hlt; exact hlt)
        exact ⟨c', k, e, hI', by omega⟩) hI
  have h2 := hI'.consts.2.2.1
  rw [h2] at hn
  refine ⟨c', k, e, hI', ?_, by omega, hk⟩
  by_contra h
  have := (hI'.cur (by omega)).2
  omega

/-- **At the end of the search the hypotheses of `phase_progress` hold.** -/
theorem IDf.final {c : Config} (hI : IDf d W μ L s c) (hL : Levels d μ L s)
    (h33 : nv d ≤ c.nreg 33) :
    NewPartners d μ L s (nmf d c) ∧
      ∀ b, L b = 1 → nmf d c b ≠ 0 ∨ ¬ ReachFree d μ L s (fun x => nmf d c x ≠ 0) b := by
  refine ⟨hI.np, fun b hb => ?_⟩
  have hbn : b < nv d := (hL.lblack b (by omega)).1
  have h := hI.roots b (by omega) hb
  have hle := hI.bf_le b hbn
  rcases Nat.lt_or_ge (bfl d c b) 2 with h' | h'
  · exact Or.inr (hI.dead b hbn (by omega))
  · exact Or.inl ((hI.bf_used b hbn).1 (by omega)).2

end root

end HK

end ClarFries
