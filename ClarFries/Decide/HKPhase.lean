module

public import ClarFries.Decide.HKDfs

/-!
# Hopcroft–Karp on the random-access machine: one phase

Facts about a whole phase: a successful search with levels yields an augmenting walk of the
found length (`IBL.levelPath`), a failed one a cover certificate (`IBL.cert`), and the flips of
a phase that recorded a path enlarge the matching (`matchedB_flip`).
-/

@[expose] public section

namespace ClarFries

namespace HK

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset Code Matching

section phase
variable {d : List ℕ} {W : ℕ} {μ : ℕ → ℕ}

/-- Following predecessors down the levels. -/
theorem chain {lv : ℕ → ℕ}
    (hpred : ∀ b, 1 < lv b → ∃ u w, lv u + 1 = lv b ∧ GAdj d u w ∧ μ w = b + 1) :
    ∀ k x, lv x = k + 1 → ∃ b w : ℕ → ℕ, b k = x ∧ (∀ i ≤ k, lv (b i) = i + 1) ∧
      ∀ i < k, GAdj d (b i) (w i) ∧ μ (w i) = b (i + 1) + 1 := by
  intro k
  induction k with
  | zero => intro x hx; exact ⟨fun _ => x, fun _ => 0, rfl, fun i hi => by
      obtain rfl : i = 0 := by omega
      exact hx, fun i hi => by omega⟩
  | succ k ih =>
    intro x hx
    obtain ⟨u, y, h1, h2, h3⟩ := hpred x (by omega)
    obtain ⟨b, w, hb, hl, hp⟩ := ih u (by omega)
    refine ⟨fun i => if i ≤ k then b i else x, fun i => if i < k then w i else y, by simp,
      fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h : i ≤ k
      · simp only [h, ↓reduceIte]; exact hl i h
      · simp only [h, ↓reduceIte]; rw [hx]; omega
    · by_cases h : i < k
      · simp only [h, ↓reduceIte, show i ≤ k by omega, show i + 1 ≤ k by omega]
        exact hp i h
      · obtain rfl : i = k := by omega
        simp only [lt_irrefl, ↓reduceIte, le_refl, show ¬ i + 1 ≤ i by omega, hb]
        exact ⟨h2, h3⟩

/-- **A successful search yields a level path of the found length.** -/
theorem IBL.levelPath {c : Config} (hI : IBL d W μ c) (h13 : c.nreg 13 ≠ 0) :
    ∃ b w, LevelPath d μ (lev d c) (c.nreg 13 - 1) b w := by
  obtain ⟨hhp, hr13, w₀, hadj, hm₀⟩ := hI.found h13
  set u₀ := qu d c (c.nreg 12 - 1)
  obtain ⟨b, w, hb, hl, hp⟩ := chain hI.pred (c.nreg 13 - 1) u₀ (by omega)
  have hb0 : lev d c (b 0) = 1 := hl 0 (by omega)
  obtain ⟨k, hk, hqk⟩ := hI.lv_set (b 0) (by omega)
  refine ⟨b, fun i => if i < c.nreg 13 - 1 then w i else w₀, ⟨by rw [← hqk]; exact hI.q_black k hk,
    hI.lv_root _ hb0, fun i hi => ?_, fun i hi => ?_, by simp [hm₀]⟩, hl⟩
  · by_cases h : i < c.nreg 13 - 1
    · simp only [h, ↓reduceIte]; exact (hp i h).1
    · obtain rfl : i = c.nreg 13 - 1 := by omega
      simp only [lt_irrefl, ↓reduceIte, hb]; exact hadj
  · simp only [hi, ↓reduceIte]; exact (hp i hi).2

/-- **A failed search is a cover certificate.** -/
theorem IBL.cert (he : MEnc d W) {c : Config} (hI : IBL d W μ c) (h13 : c.nreg 13 = 0)
    (hend : ¬ c.nreg 12 < c.nreg 25) :
    ∀ ν, IsMat d ν → IsPerfect d ν → IsPerfect d μ := by
  classical
  intro ν hν hνp
  have h25 : c.nreg 25 = c.nreg 11 := by have := hI.r25; simp [h13] at this; exact this
  have h1211 : c.nreg 12 = c.nreg 11 := le_antisymm hI.head_le (by omega)
  have hsc : ∀ k < c.nreg 11, Scanned d μ c (qu d c k) := fun k hk => by
    rcases Nat.lt_or_ge (k + 1) (c.nreg 12) with h | h
    · exact hI.closed k h
    · obtain rfl : k = c.nreg 12 - 1 := by omega
      exact hI.closedLast h13 (by omega)
  refine perfect_of_cover he.graph hI.ismat (ZB := (range (c.nreg 11)).image (qu d c))
    (ZW := visited d c) (fun v hv => ?_) (fun v hv hv0 => ?_) (fun u hu w hw => ?_)
    (fun w hw => ?_) hν hνp
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hv; exact hI.q_black k (mem_range.1 hk)
  · obtain ⟨k, hk, he'⟩ := hI.lv_set v (by rw [hI.lv_free v hv hv0]; omega)
    exact mem_image.2 ⟨k, mem_range.2 hk, he'⟩
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hu
    exact mem_visited.2 ⟨gadj_lt he hw, (hsc k (mem_range.1 hk) w hw).1⟩
  · obtain ⟨hwn, hwv⟩ := mem_visited.1 hw
    have hm := hI.nofreeV h13 w hwn hwv
    obtain ⟨k, hk, he'⟩ := hI.lv_set _ (hI.v_lev w hwn hwv hm)
    exact ⟨hm, mem_image.2 ⟨k, mem_range.2 hk, he'⟩⟩

end phase

section flip
variable {d : List ℕ} {μ L : ℕ → ℕ} {s : ℕ}

/-- A used black atom leads down the levels to a used free black atom. -/
theorem exists_free_used (hG : GraphOK d) (hμ : IsMat d μ) {nm : ℕ → ℕ}
    (hN : NewPartners d μ L s nm) :
    ∀ n x, L x = n → IsBlack d x → nm x ≠ 0 → ∃ b, IsBlack d b ∧ μ b = 0 ∧ nm b ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hLx hx hnx
    by_cases hm : μ x = 0
    · exact ⟨x, hx, hm, hnx⟩
    · have h := (hN.black x hx hnx).resolve_left hm
      have hy := hG.bip _ _ (hμ.2 x hm).1 hx
      have hmy : μ (μ x - 1) = x + 1 := (hμ.2 x hm).2
      obtain ⟨-, hL0, hLe⟩ := hN.white_mated _ hy h (by rw [hmy]; omega)
      rw [hmy, Nat.add_sub_cancel] at hLe
      obtain ⟨e, hadj⟩ := hN.pair _ h
      exact ih _ (by omega) _ rfl (hG.bip' _ _ hadj hy) (by rw [e]; omega)

/-- **The flips of a phase that recorded a path enlarge the matching.** -/
theorem matchedB_flip (hG : GraphOK d) (hμ : IsMat d μ) {nm : ℕ → ℕ}
    (hN : NewPartners d μ L s nm) {x : ℕ} (hx : nm x ≠ 0) :
    (matchedB d μ).card + 1 ≤ (matchedB d (flipNm μ nm)).card := by
  classical
  obtain ⟨e, hadj⟩ := hN.pair x hx
  have hblack : ∃ y, IsBlack d y ∧ nm y ≠ 0 := by
    rcases black_or_white hadj.1 with hb | hw
    · exact ⟨x, hb, hx⟩
    · exact ⟨_, hG.bip' _ _ hadj hw, by rw [e]; omega⟩
  obtain ⟨y, hyb, hny⟩ := hblack
  obtain ⟨b, hb, hb0, hnb⟩ := exists_free_used hG hμ hN _ y rfl hyb hny
  have hsub : matchedB d μ ⊆ matchedB d (flipNm μ nm) := fun v hv => by
    rw [mem_matchedB] at hv ⊢
    refine ⟨hv.1, ?_⟩
    unfold flipNm; split_ifs with h
    · exact h
    · exact hv.2
  have hbin : b ∈ matchedB d (flipNm μ nm) := by
    rw [mem_matchedB]; exact ⟨hb, by simp [flipNm, hnb]⟩
  have hbout : b ∉ matchedB d μ := by rw [mem_matchedB]; exact fun h => h.2 hb0
  exact card_lt_card ⟨hsub, fun h => hbout (h hbin)⟩

end flip

/-! ### Setting up the search -/

/-- The registers of the search. -/
def dRegs : Stmt := block [.addN 26 19 19, .addN 27 26 2, .addN 28 27 2, .addN 29 28 2,
  .addN 30 29 2, .addN 31 13 0, .copyN 32 0, .copyN 33 0, .copyN 34 0, .copyN 24 0]

/-- One vertex `r24`: pointer to its first slot, flag `0`, no new partner. -/
def initV : Stmt := block [.addN 10 24 3, .readIn 9 10, .addN 10 26 24, .storeN 10 9,
  .addN 10 27 24, .storeN 10 0, .addN 10 28 24, .storeN 10 0, .addN 24 24 1]

/-- Setting up the search. -/
def dInit : Stmt := .seq dRegs (.whileLtN 24 2 initV)

/-- The state while setting up the search, from `c₀`. -/
structure IIn (d : List ℕ) (W : ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  regs : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 24 → c.nreg r = c₀.nreg r
  mem : ∀ a, (a < 4 * nv d ∨ 7 * nv d ≤ a) → c.nmem a = c₀.nmem a
  r24 : c.nreg 24 ≤ nv d
  ini : ∀ v < c.nreg 24, ptr d c v = off d v ∧ bfl d c v = 0 ∧ c.nmem (6 * nv d + v) = 0
  out : c.output = c₀.output

section init
variable {d : List ℕ} {W : ℕ}

theorem initV_exec (he : HEnc d W) {c₀ : Config} (hC : Consts d c₀)
    (h26 : c₀.nreg 26 = 4 * nv d) (h27 : c₀.nreg 27 = 5 * nv d) (h28 : c₀.nreg 28 = 6 * nv d)
    (c : Config) (hI : IIn d W c₀ c) (hv : c.nreg 24 < nv d) :
    ∃ c' k, Exec (inp d) W initV c c' k ∧ IIn d W c₀ c' ∧
      (nv d - c'.nreg 24) * 11 + k + 2 ≤ (nv d - c.nreg 24) * 11 := by
  have hs := he.menc.size; have hW := he.size9
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  have e : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 24 → c.nreg r = c₀.nreg r := hI.regs
  have e0 := e 0 (by omega) (by omega) (by omega)
  have e1 := e 1 (by omega) (by omega) (by omega)
  have e3 := e 3 (by omega) (by omega) (by omega)
  have e26 := e 26 (by omega) (by omega) (by omega)
  have e27 := e 27 (by omega) (by omega) (by omega)
  have e28 := e 28 (by omega) (by omega) (by omega)
  have hoff : (inp d).data.getD (c.nreg 24 + c.nreg 3) 0 = off d (c.nreg 24) := by
    simp only [inp, off, word, e3, h3]; congr 1; omega
  unfold initV
  exec_block
  · config_simp; omega
  · exact he.menc.word_le _
  · config_simp; omega
  · config_simp; omega
  · config_simp; omega
  · config_simp; omega
  simp only [hoff, e26, h26, e27, h27, e28, h28, e0, h0, e1, h1] at *
  refine ⟨⟨‹_›, fun r h9 h10 h24 => ?_, fun a ha => ?_, ?_, fun x hx => ?_,
    (by config_simp; exact hI.out)⟩, ?_⟩
  · config_simp; simp only [upd_apply, h9, h10, h24, ↓reduceIte]; exact hI.regs r h9 h10 h24
  · config_simp
    rw [upd_other _ _ _ (by omega), upd_other _ _ _ (by omega), upd_other _ _ _ (by omega)]
    exact hI.mem a ha
  · config_simp; omega
  · config_simp at hx
    simp only [ptr, bfl]
    config_simp
    simp only [upd_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · obtain ⟨a, b, f⟩ := hI.ini x hx
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | rfl | skip
      all_goals first | exact a | exact b | exact f
    · refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | rfl
  · config_simp; omega

theorem CoreL.lev_le {μ : ℕ → ℕ} {c : Config} (hI : CoreL d W μ c) (x : ℕ) : lev d c x ≤ nv d := by
  by_cases h : lev d c x = 0
  · omega
  · obtain ⟨k, hk, rfl⟩ := hI.lv_set x h
    have := (hI.lv_q k hk).2; have := hI.tail_le; omega

theorem slack_off (he : MEnc d W) : ∑ b ∈ range (nv d), (off d (b + 1) - off d b) = ns d := by
  have : ∀ k ≤ nv d, ∑ u ∈ range k, (off d (u + 1) - off d u) = off d k - off d 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih (by omega)]
      have := he.off_mono k (by omega)
      have := off_le_off_of_mono he.off_mono (Nat.zero_le k) (by omega : k ≤ nv d)
      omega
  rw [this _ le_rfl, he.off_last, he.off_zero]; omega

/-- The configuration after `dRegs`. -/
structure DIn0 (d : List ℕ) (W : ℕ) (cB c₀ : Config) : Prop where
  wb : WordsBounded W c₀
  regs : ∀ r, r < 26 → r ≠ 24 → c₀.nreg r = cB.nreg r
  r24 : c₀.nreg 24 = 0
  r26 : c₀.nreg 26 = 4 * nv d
  r27 : c₀.nreg 27 = 5 * nv d
  r28 : c₀.nreg 28 = 6 * nv d
  r29 : c₀.nreg 29 = 7 * nv d
  r30 : c₀.nreg 30 = 8 * nv d
  r31 : c₀.nreg 31 = cB.nreg 13
  r32 : c₀.nreg 32 = 0
  r33 : c₀.nreg 33 = 0
  r34 : c₀.nreg 34 = 0
  mem : c₀.nmem = cB.nmem
  out : c₀.output = cB.output

theorem dInitLoop (he : HEnc d W) {μ : ℕ → ℕ} {cB : Config} (hI : IBL d W μ cB)
    (h13 : cB.nreg 13 ≠ 0) (c₀ : Config) (h₀ : DIn0 d W cB c₀) (K : ℕ) (hK : K ≤ 10) :
    ∃ c k, Exec (inp d) W (.whileLtN 24 2 initV) c₀ c k ∧
      IDf d W μ (lev d cB) (cB.nreg 13 - 1) c ∧
      potD d (lev d cB) c ≤ 220 * nv d + 80 * ns d + 40 ∧ K + k ≤ 11 * nv d + 12 ∧
      (∀ r, r ≤ 23 → r ≠ 9 → r ≠ 10 → c.nreg r = cB.nreg r) ∧
      (∀ a < 4 * nv d, c.nmem a = cB.nmem a) := by
  have hC := hI.consts
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  have hC₀ : Consts d c₀ := consts_of_frame hC fun r hr => h₀.regs r (by omega) (by omega)
  have hI₀ : IIn d W c₀ c₀ :=
    ⟨h₀.wb, fun _ _ _ _ => rfl, fun _ _ => rfl, by rw [h₀.r24]; omega,
      fun v hv => by rw [h₀.r24] at hv; omega, rfl⟩
  obtain ⟨c, k, e, hIc, hn, hk⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 24) (b := 2)
    (body := initV) (IIn d W c₀) (fun c => (nv d - c.nreg 24) * 11) (fun c h => h.wb)
    (fun c hc hlt => initV_exec he hC₀ h₀.r26 h₀.r27 h₀.r28 c hc (by
      rw [hc.regs 2 (by omega) (by omega) (by omega), hC₀.2.2.1] at hlt; exact hlt)) hI₀
  have hreg : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 24 → c.nreg r = c₀.nreg r := hIc.regs
  have h24 : c.nreg 24 = nv d := by
    have := hIc.r24; rw [hreg 2 (by omega) (by omega) (by omega), hC₀.2.2.1] at hn; omega
  have hmem : ∀ a, (a < 4 * nv d ∨ 7 * nv d ≤ a) → c.nmem a = cB.nmem a := fun a ha => by
    rw [hIc.mem a ha, h₀.mem]
  have hptr : ∀ v < nv d, ptr d c v = off d v := fun v hv => (hIc.ini v (by omega)).1
  have hbf : ∀ v < nv d, bfl d c v = 0 := fun v hv => (hIc.ini v (by omega)).2.1
  have hnm : ∀ x, nmf d c x = 0 := fun x => by
    unfold nmf; split_ifs with hx
    · exact (hIc.ini x (by omega)).2.2
    · rfl
  have hlev : ∀ x, lev d c x = lev d cB x := fun x => by
    unfold lev; split_ifs with hx
    · exact hmem _ (by omega)
    · rfl
  have hrB : ∀ r, r ≤ 23 → r ≠ 9 → r ≠ 10 → c.nreg r = cB.nreg r := fun r a b e => by
    rw [hreg r b e (by omega), h₀.regs r (by omega) (by omega)]
  have hCc : Consts d c := consts_of_frame hC fun r hr => hrB r (by omega) (by omega) (by omega)
  obtain ⟨h17, h18, h19, h20, h21⟩ := hI.consts2
  have hC2c : Consts2 d c := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hrB _ (by omega) (by omega) (by omega)] <;> assumption
  have hC3c : Consts3 d (cB.nreg 13 - 1) c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hreg _ (by omega) (by omega) (by omega)]
    · exact h₀.r26
    · exact h₀.r27
    · exact h₀.r28
    · exact h₀.r29
    · exact h₀.r30
    · rw [h₀.r31]; omega
  have e32 : c.nreg 32 = 0 := by rw [hreg 32 (by omega) (by omega) (by omega), h₀.r32]
  have e33 : c.nreg 33 = 0 := by rw [hreg 33 (by omega) (by omega) (by omega), h₀.r33]
  have e34 : c.nreg 34 = 0 := by rw [hreg 34 (by omega) (by omega) (by omega), h₀.r34]
  have hIDf : IDf d W μ (lev d cB) (cB.nreg 13 - 1) c := by
    refine ⟨hIc.wb, hCc, hC2c, hC3c, fun v hv => by rw [hmem v (by omega)]; exact hI.mate v hv,
      hlev, ⟨fun x h => absurd (hnm x) h, fun y _ h => absurd (hnm y) h,
        fun y _ h => absurd (hnm y) h, fun x _ h => absurd (hnm x) h⟩,
      fun b hb => by rw [hbf b hb, hnm]; simp, fun b hb => by rw [hbf b hb]; omega,
      fun b hb h => absurd (hbf b hb) h, by omega, fun k hk => by omega, fun k hk => by omega,
      fun b hb h => by rw [hbf b hb] at h; omega, fun b hb => by rw [hptr b hb],
      fun b hb => by rw [hptr b hb]; exact he.menc.off_mono b hb,
      fun b hb _ i h1 h2 => by rw [hptr b hb] at h2; omega, fun r hr => by omega,
      fun h => by omega, fun _ _ _ => Or.inr e34, by rw [hIc.out, h₀.out]; exact hI.out,
      fun x => hI.lev_le x⟩
  refine ⟨c, k, e, hIDf, ?_, ?_, hrB, fun a ha => hmem a (by omega)⟩
  · have hsl : slack d c = ns d := by
      unfold slack
      rw [← slack_off he.menc]
      exact sum_congr rfl fun b hb => by rw [hptr b (mem_range.1 hb)]
    have hlv : liveL d (lev d cB) c ≤ nv d := by
      unfold liveL
      have := card_filter_le (range (nv d)) fun b => bfl d c b = 0 ∧ lev d cB b ≠ 0
      simpa using this
    unfold potD
    rw [e33, e34, hsl]
    simp only [↓reduceIte]
    omega
  · have := Nat.sub_le (nv d) (c₀.nreg 24); omega

/-- **Setting up the search.** -/
theorem dInit_exec (he : HEnc d W) {μ : ℕ → ℕ} {cB : Config} (hI : IBL d W μ cB)
    (h13 : cB.nreg 13 ≠ 0) :
    ∃ c k, Exec (inp d) W dInit cB c k ∧ IDf d W μ (lev d cB) (cB.nreg 13 - 1) c ∧
      potD d (lev d cB) c ≤ 220 * nv d + 80 * ns d + 40 ∧ k ≤ 11 * nv d + 12 ∧
      (∀ r, r ≤ 23 → r ≠ 9 → r ≠ 10 → c.nreg r = cB.nreg r) ∧
      (∀ a < 4 * nv d, c.nmem a = cB.nmem a) := by
  have hs := he.menc.size; have hW := he.size9
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  obtain ⟨h17, h18, h19, h20, h21⟩ := hI.consts2
  have h13W := hc.1 13
  unfold dInit dRegs
  refine spec_seq ?_
  exec_block
  · rw [h19]; omega
  · config_simp; rw [h19, h2]; omega
  · config_simp; rw [h19, h2]; omega
  · config_simp; rw [h19, h2]; omega
  · config_simp; rw [h19, h2]; omega
  · config_simp; rw [h0]; omega
  refine dInitLoop he hI h13 _ ⟨‹_›, fun r hr h24 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ _ (by omega)
  · config_simp
    rw [upd_other _ _ _ (by omega), upd_other _ _ _ (by omega), upd_other _ _ _ (by omega),
      upd_other _ _ _ (by omega), upd_other _ _ _ (by omega), upd_other _ _ _ (by omega),
      upd_other _ _ _ (by omega), upd_other _ _ _ (by omega), upd_other _ _ _ (by omega),
      upd_other _ _ _ (by omega)]
  · config_simp; exact h0
  · config_simp; rw [h19]; omega
  · config_simp; rw [h19, h2]; omega
  · config_simp; rw [h19, h2]; omega
  · config_simp; rw [h19, h2]; omega
  · config_simp; rw [h19, h2]; omega
  · config_simp; rw [h0, Nat.add_zero]
  · config_simp; exact h0
  · config_simp; exact h0
  · config_simp; exact h0
  · config_simp
  · config_simp

end init

/-! ### Applying the new partners -/

/-- One vertex `r24`: if it has a new partner, it becomes its mate. -/
def flipV : Stmt :=
  .seq (block [.addN 10 28 24, .loadN 9 10])
    (.seq (.ifLtN 0 9 (.instr (.storeN 24 9)) .skip) (.instr (.addN 24 24 1)))

/-- Applying the new partners. -/
def flipAll : Stmt := .seq (.instr (.copyN 24 0)) (.whileLtN 24 2 flipV)

/-- The state of the flip pass, from the end `cD` of the search. -/
structure IFl (d : List ℕ) (W : ℕ) (cD c : Config) : Prop where
  wb : WordsBounded W c
  regs : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 24 → c.nreg r = cD.nreg r
  r24 : c.nreg 24 ≤ nv d
  mem : ∀ a, nv d ≤ a → c.nmem a = cD.nmem a
  lo : ∀ v < c.nreg 24, c.nmem v = flipNm cD.nmem (nmf d cD) v
  hi : ∀ v, c.nreg 24 ≤ v → c.nmem v = cD.nmem v
  out : c.output = cD.output

section flipm
variable {d : List ℕ} {W : ℕ}

theorem flipV_exec (he : HEnc d W) {cD : Config} (hC : Consts d cD)
    (h28 : cD.nreg 28 = 6 * nv d) (c : Config) (hI : IFl d W cD c) (hv : c.nreg 24 < nv d) :
    ∃ c' k, Exec (inp d) W flipV c c' k ∧ IFl d W cD c' ∧
      (nv d - c'.nreg 24) * 7 + k + 2 ≤ (nv d - c.nreg 24) * 7 := by
  have hW := he.size9
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  have e0 := hI.regs 0 (by omega) (by omega) (by omega)
  have e1 := hI.regs 1 (by omega) (by omega) (by omega)
  have e28 := hI.regs 28 (by omega) (by omega) (by omega)
  have hnm : c.nmem (c.nreg 28 + c.nreg 24) = nmf d cD (c.nreg 24) := by
    rw [e28, h28, hI.mem _ (by omega)]; simp [nmf, hv]
  unfold flipV
  refine spec_seq ?_
  exec_block
  · config_simp; omega
  config_simp
  simp only [hnm] at *
  refine spec_seq ?_
  by_cases hz : nmf d cD (c.nreg 24) = 0
  · refine spec_ifLtN_false (by config_simp; rw [e0, h0]; omega) ?_
    refine spec_skip ‹_› ?_
    refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; rw [e1, h1]; omega)) fun hw => ?_
    refine ⟨⟨hw, fun r h9 h10 h24 => ?_, by config_simp; rw [e1, h1]; omega, fun a ha => ?_,
      fun v hv' => ?_, fun v hv' => ?_, by config_simp; exact hI.out⟩, ?_⟩
    · config_simp; simp only [upd_apply, h9, h10, h24, ↓reduceIte]; exact hI.regs r h9 h10 h24
    · config_simp; exact hI.mem a ha
    · config_simp at hv'; config_simp; rw [e1, h1] at hv'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hv' | rfl
      · exact hI.lo v hv'
      · rw [hI.hi _ le_rfl]; simp [flipNm, hz]
    · config_simp at hv'; config_simp; rw [e1, h1] at hv'; exact hI.hi v (by omega)
    · config_simp; rw [e1, h1]; omega
  · refine spec_ifLtN_true (by config_simp; rw [e0, h0]; omega) ?_
    refine spec_instr (Exec.storeN ‹_› _ _) fun hw' => ?_
    refine spec_instr (Exec.addN hw' _ _ _ (by config_simp; rw [e1, h1]; omega)) fun hw => ?_
    refine ⟨⟨hw, fun r h9 h10 h24 => ?_, by config_simp; rw [e1, h1]; omega, fun a ha => ?_,
      fun v hv' => ?_, fun v hv' => ?_, by config_simp; exact hI.out⟩, ?_⟩
    · config_simp; simp only [upd_apply, h9, h10, h24, ↓reduceIte]; exact hI.regs r h9 h10 h24
    · config_simp; rw [upd_other _ _ _ (by omega)]; exact hI.mem a ha
    · config_simp at hv'; config_simp; rw [e1, h1] at hv'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hv' | rfl
      · rw [upd_other _ _ _ (by omega)]; exact hI.lo v hv'
      · simp [flipNm, hz]
    · config_simp at hv'; config_simp; rw [e1, h1] at hv'
      rw [upd_other _ _ _ (by omega)]; exact hI.hi v (by omega)
    · config_simp; rw [e1, h1]; omega

/-- **Applying the new partners.** -/
theorem flipAll_exec (he : HEnc d W) {cD : Config} (hC : Consts d cD)
    (h28 : cD.nreg 28 = 6 * nv d) (hw : WordsBounded W cD) :
    ∃ c k, Exec (inp d) W flipAll cD c k ∧ (∀ r, r ≠ 9 → r ≠ 10 → r ≠ 24 → c.nreg r = cD.nreg r) ∧
      (∀ v < nv d, c.nmem v = flipNm cD.nmem (nmf d cD) v) ∧ c.output = cD.output ∧
      WordsBounded W c ∧ k ≤ 7 * nv d + 3 := by
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  have e₀ := Exec.copyN (P := inp d) hw 24 0
  have hI₀ : IFl d W cD { cD with nreg := upd cD.nreg 24 (cD.nreg 0) } :=
    ⟨e₀.wb_right, fun r _ _ h24 => by config_simp; simp [upd_apply, h24],
      by config_simp; omega, fun _ _ => rfl, fun v hv => by config_simp at hv; omega,
      fun _ _ => rfl, rfl⟩
  obtain ⟨c, k, e, hI, hn, hk⟩ := Exec.whileLtN_potential (P := inp d) (W := W) (a := 24) (b := 2)
    (body := flipV) (IFl d W cD) (fun c => (nv d - c.nreg 24) * 7) (fun c h => h.wb)
    (fun c hc hlt => flipV_exec he ⟨h0, h1, h2, h3, h4, h14, h16⟩ h28 c hc (by
      rw [hc.regs 2 (by omega) (by omega) (by omega), h2] at hlt; exact hlt)) hI₀
  have h24 : c.nreg 24 = nv d := by
    have := hI.r24; rw [hI.regs 2 (by omega) (by omega) (by omega), h2] at hn; omega
  refine ⟨c, 1 + k, .seq e₀ e, hI.regs, fun v hv => hI.lo v (by omega), hI.out, hI.wb, ?_⟩
  have := Nat.sub_le (nv d) (({ cD with nreg := upd cD.nreg 24 (cD.nreg 0) } : Config).nreg 24)
  omega

end flipm

end HK

end ClarFries
