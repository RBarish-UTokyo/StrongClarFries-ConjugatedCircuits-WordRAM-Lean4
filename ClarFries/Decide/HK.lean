module

public import ClarFries.Decide.Match
public import ClarFries.Decide.HKSpec

/-!
# Hopcroft–Karp on the random-access machine: the search with levels

The breadth-first search of a phase labels the black atoms with their levels
(`nmem (2n + b) = L b`, `L b = k + 1` at level `k`) and stops after the first level at which a
free white is met, establishing `Code.Levels` (`IBL.levels`, `bfsL_exec`).

Memory and registers as in `ClarFries/Decide/Match.lean`, with the levels at `nmem (2n + b)`, `r8`
the white, `r13` the free white found plus one, and `r25` bounding the search loop (`r25 = r11`
while no free white is found, `0` after).
-/

@[expose] public section

namespace ClarFries

namespace HK

open WordRAM WordRAM.Machine WordRAM.Machine.Stmt WordRAM.Programs Finset Code Matching

/-! ### The search with levels -/

/-- The level of a black atom. -/
def lev (d : List ℕ) (c : Config) (b : ℕ) : ℕ := if b < nv d then c.nmem (2 * nv d + b) else 0

/-- One slot of the dequeued black atom `r5`. -/
def slotL : Stmt :=
  .seq readSlot (.seq (block [.addN 10 2 8, .loadN 9 10]) (.seq (.ifLtN 0 9 .skip
    (.seq (block [.storeN 10 1, .loadN 9 8])
      (.ifLtN 0 9 (block [.subN 9 9 1, .addN 10 19 5, .loadN 23 10, .addN 23 23 1, .addN 10 19 9,
          .storeN 10 23, .addN 10 20 11, .storeN 10 9, .addN 11 11 1, .addN 25 25 1])
        (block [.addN 10 19 5, .loadN 13 10, .subN 6 7 1, .copyN 25 0]))))
    (.instr (.addN 6 6 1))))

/-- The state of the search with levels, `μ` the matching of the phase. -/
structure CoreL (d : List ℕ) (W : ℕ) (μ : ℕ → ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  consts2 : Consts2 d c
  mate : ∀ v < nv d, c.nmem v = μ v
  ismat : IsMat d μ
  vs01 : ∀ w < nv d, vs d c w = 0 ∨ vs d c w = 1
  vsW : ∀ w < nv d, vs d c w = 1 → IsWhite d w
  head_le : c.nreg 12 ≤ c.nreg 11
  r25 : c.nreg 25 = if c.nreg 13 = 0 then c.nreg 11 else 0
  q_black : ∀ k < c.nreg 11, IsBlack d (qu d c k)
  q_inj : ∀ k < c.nreg 11, ∀ l < c.nreg 11, qu d c k = qu d c l → k = l
  lv_q : ∀ k < c.nreg 11, lev d c (qu d c k) ≠ 0 ∧ lev d c (qu d c k) ≤ k + 1
  lv_set : ∀ b, lev d c b ≠ 0 → ∃ k < c.nreg 11, qu d c k = b
  lv_free : ∀ b, IsBlack d b → μ b = 0 → lev d c b = 1
  lv_root : ∀ b, lev d c b = 1 → μ b = 0
  lv_mate : ∀ b, lev d c b ≠ 0 → μ b ≠ 0 → vs d c (μ b - 1) = 1
  sorted : ∀ k l, k ≤ l → l < c.nreg 11 → lev d c (qu d c k) ≤ lev d c (qu d c l)
  span : 0 < c.nreg 12 → ∀ k < c.nreg 11, lev d c (qu d c k) ≤ lev d c (qu d c (c.nreg 12 - 1)) + 1
  span0 : c.nreg 12 = 0 → ∀ k < c.nreg 11, lev d c (qu d c k) = 1
  v_lev : ∀ w < nv d, vs d c w = 1 → μ w ≠ 0 → lev d c (μ w - 1) ≠ 0
  found : c.nreg 13 ≠ 0 → 0 < c.nreg 12 ∧ c.nreg 13 = lev d c (qu d c (c.nreg 12 - 1)) ∧
    ∃ w, GAdj d (qu d c (c.nreg 12 - 1)) w ∧ μ w = 0
  nofreeV : c.nreg 13 = 0 → ∀ w < nv d, vs d c w = 1 → μ w ≠ 0
  out : c.output = []
  pred : ∀ b, 1 < lev d c b → ∃ u w, lev d c u + 1 = lev d c b ∧ GAdj d u w ∧ μ w = b + 1

/-- The neighbours of a fully scanned black atom. -/
def Scanned (d : List ℕ) (μ : ℕ → ℕ) (c : Config) (u : ℕ) : Prop :=
  ∀ w, GAdj d u w → vs d c w = 1 ∧ μ w ≠ 0 ∧ lev d c (μ w - 1) ≤ lev d c u + 1

/-- Between dequeues. -/
structure IBL (d : List ℕ) (W : ℕ) (μ : ℕ → ℕ) (c : Config) : Prop extends CoreL d W μ c where
  closed : ∀ k, k + 1 < c.nreg 12 → Scanned d μ c (qu d c k)
  closedLast : c.nreg 13 = 0 → 0 < c.nreg 12 → Scanned d μ c (qu d c (c.nreg 12 - 1))

/-- While scanning the slots of the dequeued black atom `r5`. -/
structure JBL (d : List ℕ) (W : ℕ) (μ : ℕ → ℕ) (c : Config) : Prop extends CoreL d W μ c where
  head_pos : 0 < c.nreg 12
  cur : c.nreg 5 = qu d c (c.nreg 12 - 1)
  r7 : c.nreg 7 = off d (c.nreg 5 + 1)
  r6_ge : off d (c.nreg 5) ≤ c.nreg 6
  r6_le : c.nreg 6 ≤ c.nreg 7
  closed : ∀ k, k + 1 < c.nreg 12 → Scanned d μ c (qu d c k)
  closed_cur : c.nreg 13 = 0 → ∀ i, off d (c.nreg 5) ≤ i → i < c.nreg 6 →
    vs d c (tgt d i) = 1 ∧ μ (tgt d i) ≠ 0 ∧ lev d c (μ (tgt d i) - 1) ≤ lev d c (c.nreg 5) + 1
  stop : c.nreg 13 ≠ 0 → c.nreg 6 = c.nreg 7

/-- Initialization of the levels, step 1, one vertex: clear its level. -/
def levClr : Stmt := block [.addN 10 19 24, .storeN 10 0, .addN 24 24 1]

/-- Initialization of the levels, step 2, one queue entry (a free black atom): level `1`. -/
def levSeed : Stmt := block [.addN 10 20 24, .loadN 9 10, .addN 10 19 9, .storeN 10 1,
  .addN 24 24 1]

section levels
variable {d : List ℕ} {W : ℕ} {μ : ℕ → ℕ}

/-- **At the end of a successful search the levels are those of a breadth-first search.** -/
theorem IBL.levels (he : MEnc d W) {c : Config} (hI : IBL d W μ c) (h13 : c.nreg 13 ≠ 0) :
    Levels d μ (lev d c) (c.nreg 13 - 1) := by
  obtain ⟨hhp, hr13, -⟩ := hI.found h13
  -- black atoms below the found level are fully scanned
  have hsc : ∀ b, lev d c b ≠ 0 → lev d c b ≤ c.nreg 13 - 1 → Scanned d μ c b := by
    intro b hb hle
    obtain ⟨k, hk, rfl⟩ := hI.lv_set b hb
    have hkh : k + 1 < c.nreg 12 := by
      by_contra hge
      have := hI.sorted (c.nreg 12 - 1) k (by omega) hk
      omega
    exact hI.closed k hkh
  refine ⟨fun b hb => ?_, fun b hb hb0 => hI.lv_free b hb hb0, fun u w hu hle hadj _ => ?_,
    fun u w hu hle hadj => (hsc u hu hle w hadj).2.1⟩
  · obtain ⟨k, hk, rfl⟩ := hI.lv_set b hb; exact hI.q_black k hk
  · obtain ⟨hv, hm, hl⟩ := hsc u hu hle w hadj
    exact ⟨hI.v_lev w (gadj_lt he hadj) hv hm, hl⟩

theorem CoreL.tail_le {c : Config} (hI : CoreL d W μ c) : c.nreg 11 ≤ nv d := by
  have := sp_le_card (f := qu d c) (sp := c.nreg 11) (S := range (nv d))
    (fun k hk => mem_range.2 (hI.q_black k hk).1) hI.q_inj
  simpa using this

theorem CoreL.tail_lt {c : Config} (hI : CoreL d W μ c) {b : ℕ} (hb : IsBlack d b)
    (hnot : ∀ k < c.nreg 11, qu d c k ≠ b) : c.nreg 11 < nv d := by
  have := sp_le_card (f := qu d c) (sp := c.nreg 11) (S := (range (nv d)).erase b) (fun k hk => by
    simp only [mem_erase, mem_range]; exact ⟨hnot k hk, (hI.q_black k hk).1⟩) hI.q_inj
  rw [card_erase_of_mem (mem_range.2 hb.1), card_range] at this
  have := hb.1
  omega

/-- A visited white's mate is at most one level above the current black atom. -/
theorem JBL.mate_le {c : Config} (hJ : JBL d W μ c) {w : ℕ} (hw : w < nv d)
    (hv : vs d c w = 1) (hm : μ w ≠ 0) :
    lev d c (μ w - 1) ≤ lev d c (c.nreg 5) + 1 := by
  obtain ⟨k, hk, he⟩ := hJ.lv_set _ (hJ.v_lev w hw hv hm)
  rw [← he, hJ.cur]
  exact hJ.span hJ.head_pos k hk

/-- A slot to a visited white. -/
theorem JBL.next_skip {c c' : Config} (hJ : JBL d W μ c) (hi : c.nreg 6 < c.nreg 7)
    (hw : tgt d (c.nreg 6) < nv d)
    (hv : vs d c (tgt d (c.nreg 6)) = 1) (hwb : WordsBounded W c') (hK : Keeps c c')
    (h6 : c'.nreg 6 = c.nreg 6 + 1)
    (hr : ∀ r, r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 25 → c'.nreg r = c.nreg r)
    (hout : c'.output = c.output) (hmem : c'.nmem = c.nmem) : JBL d W μ c' := by
  obtain ⟨hC, hC2⟩ := consts_of_keeps hJ.consts hJ.consts2 hK
  have e5 := hr 5 (by omega); have e7 := hr 7 (by omega); have e11 := hr 11 (by omega)
  have e12 := hr 12 (by omega); have e13 := hr 13 (by omega); have e25 := hr 25 (by omega)
  have h13 : c.nreg 13 = 0 := by by_contra h; have := hJ.stop h; omega
  have hvs : vs d c' = vs d c := by funext w; simp [vs, hmem]
  have hlev : lev d c' = lev d c := by funext w; simp [lev, hmem]
  have hqu : qu d c' = qu d c := by funext w; simp [qu, hmem]
  refine ⟨⟨hwb, hC, hC2, fun v hv => hmem ▸ hJ.mate v hv, hJ.ismat, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hout.trans hJ.out, hlev ▸ hJ.pred⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  all_goals simp only [hvs, hlev, hqu, e5, e7, e11, e12, e13, e25, h6]
  · exact hJ.vs01
  · exact hJ.vsW
  · exact hJ.head_le
  · exact hJ.r25
  · exact hJ.q_black
  · exact hJ.q_inj
  · exact hJ.lv_q
  · exact hJ.lv_set
  · exact hJ.lv_free
  · exact hJ.lv_root
  · exact hJ.lv_mate
  · exact hJ.sorted
  · exact hJ.span
  · exact hJ.span0
  · exact hJ.v_lev
  · exact hJ.found
  · exact hJ.nofreeV
  · exact hJ.head_pos
  · exact hJ.cur
  · exact hJ.r7
  · have := hJ.r6_ge; omega
  · omega
  · intro k hk; unfold Scanned; rw [hvs, hlev]; exact hJ.closed k hk
  · intro h0 i h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · exact hJ.closed_cur h0 i h1 h2
    · have hm := hJ.nofreeV h0 _ hw hv
      exact ⟨hv, hm, hJ.mate_le hw hv hm⟩
  · intro h; omega

/-- A slot to an unvisited matched white: visit it, label its mate one level up and enqueue it. -/
theorem JBL.next_enq (he : MEnc d W) {c c' : Config} (hJ : JBL d W μ c)
    (hi : c.nreg 6 < c.nreg 7) (hw : tgt d (c.nreg 6) < nv d)
    (hadj : GAdj d (c.nreg 5) (tgt d (c.nreg 6))) (hv0 : vs d c (tgt d (c.nreg 6)) = 0)
    (hm : μ (tgt d (c.nreg 6)) ≠ 0) (hwb : WordsBounded W c') (hK : Keeps c c')
    (h6 : c'.nreg 6 = c.nreg 6 + 1) (h11 : c'.nreg 11 = c.nreg 11 + 1)
    (h25 : c'.nreg 25 = c.nreg 25 + 1)
    (hr : ∀ r, r = 5 ∨ r = 7 ∨ r = 12 ∨ r = 13 → c'.nreg r = c.nreg r)
    (hout : c'.output = c.output)
    (hmem : c'.nmem = upd (upd (upd c.nmem (nv d + tgt d (c.nreg 6)) 1)
      (2 * nv d + (μ (tgt d (c.nreg 6)) - 1)) (lev d c (c.nreg 5) + 1)) (3 * nv d + c.nreg 11)
      (μ (tgt d (c.nreg 6)) - 1)) : JBL d W μ c' := by
  obtain ⟨hC, hC2⟩ := consts_of_keeps hJ.consts hJ.consts2 hK
  have e5 := hr 5 (by omega); have e7 := hr 7 (by omega)
  have e12 := hr 12 (by omega); have e13 := hr 13 (by omega)
  have h13 : c.nreg 13 = 0 := by by_contra h; have := hJ.stop h; omega
  have hhp := hJ.head_pos; have hhl := hJ.head_le
  have hu := hJ.q_black _ (show c.nreg 12 - 1 < c.nreg 11 by omega)
  rw [← hJ.cur] at hu
  have hlu : lev d c (c.nreg 5) ≠ 0 ∧ lev d c (c.nreg 5) ≤ c.nreg 12 := by
    have := hJ.lv_q _ (show c.nreg 12 - 1 < c.nreg 11 by omega)
    rw [← hJ.cur] at this; exact ⟨this.1, by omega⟩
  generalize hg : tgt d (c.nreg 6) = w at hw hadj hv0 hm hmem
  have hwW : IsWhite d w := he.graph.bip _ _ hadj hu
  set b := μ w - 1 with hb
  have hbB : IsBlack d b := mate_black he hJ.ismat hwW hm
  have hbw : μ b = w + 1 := (hJ.ismat.2 w hm).2
  have hlb : lev d c b = 0 := by
    by_contra h
    have := hJ.lv_mate b h (by rw [hbw]; omega)
    rw [hbw, Nat.add_sub_cancel, hv0] at this; omega
  have hnot : ∀ k < c.nreg 11, qu d c k ≠ b := fun k hk h => by
    have := (hJ.lv_q k hk).1; rw [h, hlb] at this; exact this rfl
  have htl := hJ.tail_lt hbB hnot
  have hbn := hbB.1
  have hun := hu.1
  -- the new marks, levels and queue
  have hvs : ∀ x < nv d, vs d c' x = if x = w then 1 else vs d c x := fun x hx => by
    simp only [vs, hmem, upd_apply]
    split_ifs <;> first | omega | rfl
  have hlv : ∀ x, lev d c' x = if x = b then lev d c (c.nreg 5) + 1 else lev d c x := fun x => by
    simp only [lev, hmem, upd_apply]
    split_ifs <;> first | omega | rfl
  have hqu : ∀ k, qu d c' k = if k = c.nreg 11 then b else qu d c k := fun k => by
    simp only [qu, hmem, upd_apply]
    split_ifs <;> first | omega | rfl
  have hmt : ∀ v < nv d, c'.nmem v = c.nmem v := fun v hv => by
    simp only [hmem, upd_apply]; split_ifs <;> first | omega | rfl
  have hvs_ge : ∀ x < nv d, vs d c x = 1 → vs d c' x = 1 := fun x hx h => by
    rw [hvs x hx]; split_ifs <;> simp [h]
  have hqb : ∀ k < c.nreg 11, qu d c k ≠ b := hnot
  have hlv_q : ∀ k < c.nreg 11, lev d c' (qu d c' k) = lev d c (qu d c k) := fun k hk => by
    rw [hqu]; simp only [show k ≠ c.nreg 11 by omega, ↓reduceIte]
    rw [hlv]; simp only [hqb k hk, ↓reduceIte]
  have hlast : lev d c' (qu d c' (c.nreg 11)) = lev d c (c.nreg 5) + 1 := by
    rw [hqu]; simp only [↓reduceIte]; rw [hlv]; simp
  have hspan := hJ.span hhp
  rw [← hJ.cur] at hspan
  have hcur' : qu d c' (c.nreg 12 - 1) = c.nreg 5 := by
    rw [hqu]; simp only [show c.nreg 12 - 1 ≠ c.nreg 11 by omega, ↓reduceIte, hJ.cur]
  have hlu' : lev d c' (c.nreg 5) = lev d c (c.nreg 5) := by
    rw [hlv]; simp only [show c.nreg 5 ≠ b from fun e => by rw [e] at hlu; omega, ↓reduceIte]
  refine ⟨⟨hwb, hC, hC2, fun v hv => (hmt v hv).trans (hJ.mate v hv), hJ.ismat, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hout.trans hJ.out, fun b' hb' => by
      rw [hlv] at hb'
      split_ifs at hb' with hbb
      · subst hbb
        refine ⟨c.nreg 5, w, by rw [hlu', hlv]; simp, hadj, by omega⟩
      · obtain ⟨u, x, h1, h2, h3⟩ := hJ.pred b' hb'
        refine ⟨u, x, ?_, h2, h3⟩
        rw [hlv, hlv]; simp only [hbb, ↓reduceIte]
        split_ifs with hub
        · rw [hub, hlb] at h1; omega
        · exact h1⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro x hx; rw [hvs x hx]; split_ifs
    · simp
    · exact hJ.vs01 x hx
  · intro x hx h; rw [hvs x hx] at h; split_ifs at h with hxw'
    · rw [hxw']; exact hwW
    · exact hJ.vsW x hx h
  · rw [h11, e12]; omega
  · rw [h25, e13, h11, hJ.r25, h13]; simp
  · intro k hk; rw [h11] at hk; rw [hqu]; split_ifs
    · exact hbB
    · exact hJ.q_black k (by omega)
  · intro k hk l hl; rw [h11] at hk hl; rw [hqu, hqu]
    split_ifs with h1 h2 h2
    · omega
    · intro h; exact absurd h.symm (hnot l (by omega))
    · intro h; exact absurd h (hnot k (by omega))
    · exact hJ.q_inj k (by omega) l (by omega)
  · intro k hk; rw [h11] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [hlv_q k hk]; exact hJ.lv_q k hk
    · rw [hlast]; omega
  · intro x hx; rw [hlv] at hx; split_ifs at hx with hxb
    · exact ⟨c.nreg 11, by omega, by rw [hqu]; simp [hxb]⟩
    · obtain ⟨k, hk, he'⟩ := hJ.lv_set x hx
      exact ⟨k, by omega, by rw [hqu]; simp only [show k ≠ c.nreg 11 by omega, ↓reduceIte, he']⟩
  · intro x hx hx0
    have hxb : x ≠ b := fun e => by rw [e, hbw] at hx0; omega
    rw [hlv]; simp only [hxb, ↓reduceIte]; exact hJ.lv_free x hx hx0
  · intro x hx; rw [hlv] at hx; split_ifs at hx with hxb
    · omega
    · exact hJ.lv_root x hx
  · intro x hx hmx; rw [hlv] at hx
    split_ifs at hx with hxb
    · rw [hxb, hbw, Nat.add_sub_cancel, hvs w hw]; simp
    · have := hJ.lv_mate x hx hmx
      have hlt : μ x - 1 < nv d := (gadj_lt he (hJ.ismat.2 x hmx).1)
      exact hvs_ge _ hlt this
  · intro k l hkl hl; rw [h11] at hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · rw [hlv_q k (by omega), hlv_q l hl]; exact hJ.sorted k l hkl hl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (show k < c.nreg 11 + 1 by omega) with hk | rfl
      · rw [hlv_q k hk, hlast]; exact hspan k hk
      · exact le_rfl
  · intro hp k hk; rw [h11] at hk; rw [e12, hcur', hlu']
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [hlv_q k hk]; exact hspan k hk
    · rw [hlast]
  · intro h0; rw [e12] at h0; omega
  · intro x hx h hmx; rw [hvs x hx] at h
    rw [hlv]
    split_ifs with hxb
    · omega
    · by_cases hxw : x = w
      · subst hxw; exact absurd hb.symm hxb
      · simp only [hxw, ↓reduceIte] at h; exact hJ.v_lev x hx h hmx
  · intro h; rw [e13] at h; exact absurd h13 h
  · intro _ x hx h; rw [hvs x hx] at h
    by_cases hxw : x = w
    · subst hxw; exact hm
    · simp only [hxw, ↓reduceIte] at h; exact hJ.nofreeV h13 x hx h
  · rw [e12]; exact hhp
  · rw [e5, e12, hcur']
  · rw [e7, e5]; exact hJ.r7
  · rw [h6, e5]; have := hJ.r6_ge; omega
  · rw [h6, e7]; omega
  · intro k hk; rw [e12] at hk
    have hS := hJ.closed k hk
    unfold Scanned at hS ⊢
    intro x hx; rw [hqu] at hx ⊢
    simp only [show k ≠ c.nreg 11 by omega, ↓reduceIte] at hx ⊢
    obtain ⟨a1, a2, a3⟩ := hS x hx
    have hxn := gadj_lt he hx
    refine ⟨hvs_ge x hxn a1, a2, ?_⟩
    rw [hlv, hlv]
    have hqk : qu d c k ≠ b := hnot k (by omega)
    simp only [hqk, ↓reduceIte]
    split_ifs with h'
    · -- the mate of `x` is `b`, so `x = w`, unvisited before: impossible
      have : x = w := by
        have e := (hJ.ismat.2 x a2).2; rw [h', hbw] at e; omega
      rw [this, hv0] at a1; omega
    · exact a3
  · intro h0 i h1 h2; rw [e13] at h0; rw [e5] at h1 ⊢; rw [h6] at h2
    rw [hlu']
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · obtain ⟨a1, a2, a3⟩ := hJ.closed_cur h0 i h1 h2
      have hin : tgt d i < nv d := by
        have := off_le_off_of_mono he.off_mono (u := c.nreg 5 + 1) (v := nv d) hun le_rfl
        rw [he.off_last, ← hJ.r7] at this
        exact he.tgt_lt i (by omega)
      refine ⟨hvs_ge _ hin a1, a2, ?_⟩
      rw [hlv]; split_ifs with h'
      · have : tgt d i = w := by
          have e := (hJ.ismat.2 _ a2).2; rw [h', hbw] at e; omega
        rw [this, hv0] at a1
      · exact a3
    · rw [hg]; refine ⟨by rw [hvs w hw]; simp, hm, ?_⟩
      rw [hlv]; simp only [← hb, ↓reduceIte, le_refl]
  · intro h; rw [e13] at h; exact absurd h13 h

/-- A slot to an unvisited free white: visit it, record the level, and stop the search. -/
theorem JBL.next_found (he : MEnc d W) {c c' : Config} (hJ : JBL d W μ c)
    (hi : c.nreg 6 < c.nreg 7) (hw : tgt d (c.nreg 6) < nv d)
    (hadj : GAdj d (c.nreg 5) (tgt d (c.nreg 6)))
    (hm : μ (tgt d (c.nreg 6)) = 0) (hwb : WordsBounded W c') (hK : Keeps c c')
    (h6 : c'.nreg 6 = c.nreg 7) (h13 : c'.nreg 13 = lev d c (c.nreg 5)) (h25 : c'.nreg 25 = 0)
    (hr : ∀ r, r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 12 → c'.nreg r = c.nreg r)
    (hout : c'.output = c.output)
    (hmem : c'.nmem = upd c.nmem (nv d + tgt d (c.nreg 6)) 1) : JBL d W μ c' := by
  obtain ⟨hC, hC2⟩ := consts_of_keeps hJ.consts hJ.consts2 hK
  have e5 := hr 5 (by omega); have e7 := hr 7 (by omega); have e11 := hr 11 (by omega)
  have e12 := hr 12 (by omega)
  have h13' : c.nreg 13 = 0 := by by_contra h; have := hJ.stop h; omega
  have hhp := hJ.head_pos; have hhl := hJ.head_le
  have hlu : lev d c (c.nreg 5) ≠ 0 := by
    have := (hJ.lv_q _ (show c.nreg 12 - 1 < c.nreg 11 by omega)).1
    rwa [← hJ.cur] at this
  generalize hg : tgt d (c.nreg 6) = w at hw hadj hm hmem
  have hu := hJ.q_black _ (show c.nreg 12 - 1 < c.nreg 11 by omega)
  rw [← hJ.cur] at hu
  have hwW : IsWhite d w := he.graph.bip _ _ hadj hu
  have hvs : ∀ x < nv d, vs d c' x = if x = w then 1 else vs d c x := fun x hx => by
    simp only [vs, hmem, upd_apply]
    split_ifs <;> first | omega | rfl
  have hlv : lev d c' = lev d c := by
    funext x; simp only [lev, hmem, upd_apply]; split_ifs <;> first | omega | rfl
  have hqu : qu d c' = qu d c := by
    funext k; simp only [qu, hmem, upd_apply]; split_ifs <;> first | omega | rfl
  have hmt : ∀ v < nv d, c'.nmem v = c.nmem v := fun v hv => by
    simp only [hmem, upd_apply]; split_ifs <;> first | omega | rfl
  have hvs_ge : ∀ x < nv d, vs d c x = 1 → vs d c' x = 1 := fun x hx h => by
    rw [hvs x hx]; split_ifs <;> simp [h]
  have h13ne : c'.nreg 13 ≠ 0 := by rw [h13]; exact hlu
  refine ⟨⟨hwb, hC, hC2, fun v hv => (hmt v hv).trans (hJ.mate v hv), hJ.ismat, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hout.trans hJ.out, hlv ▸ hJ.pred⟩, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [hlv, hqu, e5, e7, e11, e12]
  · intro x hx; rw [hvs x hx]; split_ifs
    · simp
    · exact hJ.vs01 x hx
  · intro x hx h; rw [hvs x hx] at h; split_ifs at h with hxw'
    · rw [hxw']; exact hwW
    · exact hJ.vsW x hx h
  · exact hhl
  · rw [h25]; simp [h13ne]
  · exact hJ.q_black
  · exact hJ.q_inj
  · exact hJ.lv_q
  · exact hJ.lv_set
  · exact hJ.lv_free
  · exact hJ.lv_root
  · intro x hx hmx
    exact hvs_ge _ (gadj_lt he (hJ.ismat.2 x hmx).1) (hJ.lv_mate x hx hmx)
  · exact hJ.sorted
  · exact hJ.span
  · exact hJ.span0
  · intro x hx h hmx; rw [hvs x hx] at h
    by_cases hxw : x = w
    · subst hxw; exact absurd hm hmx
    · simp only [hxw, ↓reduceIte] at h; exact hJ.v_lev x hx h hmx
  · intro _
    refine ⟨hhp, by rw [h13, hJ.cur], w, by rw [← hJ.cur]; exact hadj, hm⟩
  · intro h; exact absurd h h13ne
  · exact hhp
  · exact hJ.cur
  · exact hJ.r7
  · rw [h6]; have := hJ.r6_ge; omega
  · rw [h6]
  · intro k hk
    have hS := hJ.closed k hk
    unfold Scanned at hS ⊢
    intro x hx
    obtain ⟨a1, a2, a3⟩ := hS x hx
    exact ⟨hvs_ge x (gadj_lt he hx) a1, a2, by rw [hlv]; exact a3⟩
  · intro h; exact absurd h h13ne
  · intro _; rw [h6]

theorem slotL_exec (he : MEnc d W) (c : Config) (hJ : JBL d W μ c) (hi : c.nreg 6 < c.nreg 7) :
    ∃ c' k, Exec (inp d) W slotL c c' k ∧ (JBL d W μ c' ∧ c'.nreg 12 = c.nreg 12 ∧
      ∀ k < c.nreg 12, qu d c' k = qu d c k) ∧
      (c'.nreg 7 - c'.nreg 6) * 25 + k + 2 ≤ (c.nreg 7 - c.nreg 6) * 25 := by
  have hs := he.size
  have hc := hJ.wb
  have hC := hJ.consts
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hJ.consts
  obtain ⟨h17, h18, h19, h20, h21⟩ := hJ.consts2
  have hhp := hJ.head_pos; have hhl := hJ.head_le
  have h13 : c.nreg 13 = 0 := by by_contra h; have := hJ.stop h; omega
  have h25 : c.nreg 25 = c.nreg 11 := by rw [hJ.r25, h13]; simp
  have hu := hJ.q_black _ (show c.nreg 12 - 1 < c.nreg 11 by omega)
  rw [← hJ.cur] at hu
  have hm : c.nreg 6 < ns d := by
    have := off_le_off_of_mono he.off_mono (u := c.nreg 5 + 1) (v := nv d) hu.1 le_rfl
    rw [he.off_last] at this; have := hJ.r7; omega
  have hwn : tgt d (c.nreg 6) < nv d := he.tgt_lt _ hm
  have hr7W : c.nreg 7 ≤ W := hc.1 7
  have hadj : GAdj d (c.nreg 5) (tgt d (c.nreg 6)) :=
    ⟨black_atom hu, c.nreg 6, hJ.r6_ge, hJ.r7 ▸ hi, rfl⟩
  have hlu : lev d c (c.nreg 5) ≤ c.nreg 12 := by
    have := (hJ.lv_q _ (show c.nreg 12 - 1 < c.nreg 11 by omega)).2
    rw [← hJ.cur] at this; omega
  have hlev5 : c.nmem (2 * nv d + c.nreg 5) = lev d c (c.nreg 5) := by simp [lev, hu.1]
  have hun := hu.1
  have hread : c.nmem (c.nreg 19 + c.nreg 5) = lev d c (c.nreg 5) := by rw [h19]; exact hlev5
  have e₁ := readSlot_exec' (by intro i; exact he.word_le i) (by omega) c hc hC hm
  have hw₁ := e₁.wb_right
  have htl := hJ.tail_le
  unfold slotL
  refine spec_seq ⟨_, 5, e₁, ?_⟩
  unfold afterRead at hw₁ ⊢
  refine spec_seq ?_
  exec_block
  · config_simp; omega
  refine spec_seq ?_
  config_simp
  have hK : ∀ c' : Config, (∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 14 ∨ r = 16 ∨
      r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 → c'.nreg r = c.nreg r) → Keeps c c' :=
    fun _ h => h
  have hvsr : c.nmem (c.nreg 2 + tgt d (c.nreg 6)) = vs d c (tgt d (c.nreg 6)) := by
    rw [h2]; rfl
  have hmw : c.nmem (tgt d (c.nreg 6)) = μ (tgt d (c.nreg 6)) := hJ.mate _ hwn
  rcases hJ.vs01 _ hwn with hv | hv
  · -- not visited yet
    refine spec_ifLtN_false (by config_simp; rw [hvsr]; omega) ?_
    refine spec_seq ?_
    exec_block
    config_simp
    have hld : upd c.nmem (c.nreg 2 + tgt d (c.nreg 6)) (c.nreg 1) (tgt d (c.nreg 6)) =
        μ (tgt d (c.nreg 6)) := by rw [upd_other _ _ _ (by rw [h2]; omega), hmw]
    simp only [hld] at *
    by_cases hmz : μ (tgt d (c.nreg 6)) = 0
    · refine spec_ifLtN_false (by config_simp; omega) ?_
      exec_block
      · config_simp; omega
      refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
      refine ⟨⟨hJ.next_found he hi hwn hadj hmz hw (hK _ fun r hr => ?_) ?_ ?_ ?_
        (fun r hr => ?_) rfl ?_, by config_simp, fun k hk => by
          simp only [qu]; config_simp
          simp only [upd_apply, h2]; split_ifs <;> first | rfl | omega⟩, ?_⟩
      · config_simp
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp
      all_goals config_simp
      · rw [h1]; omega
      · first | exact hread | (rw [upd_other _ _ _ (by rw [h2, h19]; omega)]; exact hread)
      · rw [h0]
      · rcases hr with rfl | rfl | rfl | rfl <;> simp
      · rw [h1, h2]
      · omega
    · have hb := mate_black he hJ.ismat (he.graph.bip _ _ hadj hu) hmz
      have htl' := hJ.tail_lt (b := μ (tgt d (c.nreg 6)) - 1) hb (fun k hk h => by
        have hlb : lev d c (μ (tgt d (c.nreg 6)) - 1) = 0 := by
          by_contra h'
          have := hJ.lv_mate _ h' (by rw [(hJ.ismat.2 _ hmz).2]; omega)
          rw [(hJ.ismat.2 _ hmz).2, Nat.add_sub_cancel, hv] at this; omega
        have := (hJ.lv_q k hk).1; rw [h, hlb] at this; exact this rfl)
      have hbn := hb.1
      refine spec_ifLtN_true (by config_simp; omega) ?_
      exec_block
      any_goals first
        | (config_simp; omega)
        | (config_simp; rw [hread]; omega)
        | (config_simp; rw [upd_other _ _ _ (by rw [h2, h19]; omega), hread]; omega)
      refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
      refine ⟨⟨hJ.next_enq he hi hwn hadj hv hmz hw (hK _ fun r hr => ?_) ?_ ?_ ?_
        (fun r hr => ?_) rfl ?_, by config_simp, fun k hk => by
          simp only [qu]; config_simp
          simp only [upd_apply, h2, h19, h20, h1]; split_ifs <;> first | rfl | omega⟩, ?_⟩
      · config_simp
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp
      all_goals config_simp
      · rw [h1]
      · rw [h1]
      · rw [h1]
      · rcases hr with rfl | rfl | rfl | rfl <;> simp
      · funext a
        simp only [upd_apply, h1, h2, h19, h20, h0, hlev5]
        split_ifs <;> first | rfl | omega
      · omega
  · -- visited
    refine spec_ifLtN_true (by config_simp; rw [hvsr]; omega) ?_
    refine spec_skip ‹_› ?_
    refine spec_instr (Exec.addN ‹_› _ _ _ (by config_simp; omega)) fun hw => ?_
    refine ⟨⟨hJ.next_skip hi hwn hv hw (hK _ fun r hr => ?_) ?_ (fun r hr => ?_) rfl rfl,
      by config_simp, fun k hk => by simp only [qu]⟩, ?_⟩
    · config_simp
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals config_simp
    · rw [h1]
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · omega

/-- Dequeuing. -/
theorem IBL.toJBL {c c' : Config} (he : MEnc d W) (hI : IBL d W μ c)
    (hlt : c.nreg 12 < c.nreg 25) (hwb : WordsBounded W c') (hK : Keeps c c')
    (h12 : c'.nreg 12 = c.nreg 12 + 1) (h5 : c'.nreg 5 = qu d c (c.nreg 12))
    (h6 : c'.nreg 6 = off d (qu d c (c.nreg 12)))
    (h7 : c'.nreg 7 = off d (qu d c (c.nreg 12) + 1))
    (hr : ∀ r, r = 11 ∨ r = 13 ∨ r = 25 → c'.nreg r = c.nreg r)
    (hout : c'.output = c.output) (hmem : c'.nmem = c.nmem) : JBL d W μ c' := by
  obtain ⟨hC, hC2⟩ := consts_of_keeps hI.consts hI.consts2 hK
  have e11 := hr 11 (by omega); have e13 := hr 13 (by omega); have e25 := hr 25 (by omega)
  have h13 : c.nreg 13 = 0 := by
    by_contra h; have := hI.r25; simp [h] at this; omega
  have hlt' : c.nreg 12 < c.nreg 11 := by have := hI.r25; simp [h13] at this; omega
  have hvs : vs d c' = vs d c := by funext w; simp [vs, hmem]
  have hlev : lev d c' = lev d c := by funext w; simp [lev, hmem]
  have hqu : qu d c' = qu d c := by funext w; simp [qu, hmem]
  have hu := hI.q_black _ hlt'
  refine ⟨⟨hwb, hC, hC2, fun v hv => hmem ▸ hI.mate v hv, hI.ismat, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hout.trans hI.out, hlev ▸ hI.pred⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  all_goals try simp only [hvs, hlev, hqu, e11, e13, e25, h12, h5, h6, h7]
  · exact hI.vs01
  · exact hI.vsW
  · omega
  · exact hI.r25
  · exact hI.q_black
  · exact hI.q_inj
  · exact hI.lv_q
  · exact hI.lv_set
  · exact hI.lv_free
  · exact hI.lv_root
  · exact hI.lv_mate
  · exact hI.sorted
  · intro _ k hk
    simp only [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos (c.nreg 12) with h0 | hp
    · rw [hI.span0 h0 k hk]; omega
    · exact (hI.span hp k hk).trans (by
        have := hI.sorted (c.nreg 12 - 1) (c.nreg 12) (by omega) hlt'; omega)
  · intro h; omega
  · exact hI.v_lev
  · intro h; exact absurd h13 h
  · exact hI.nofreeV
  · omega
  · simp
  · exact le_rfl
  · exact he.off_mono _ hu.1
  · intro k hk
    unfold Scanned; rw [hvs, hlev]
    rcases Nat.lt_or_ge (k + 1) (c.nreg 12) with h' | h'
    · exact hI.closed k h'
    · have : k = c.nreg 12 - 1 := by omega
      subst this
      exact hI.closedLast h13 (by omega)
  · intro _ i h1 h2; omega
  · intro h; exact absurd h13 h

/-- The end of the slots of the dequeued black atom. -/
theorem JBL.toIBL {c : Config} (hJ : JBL d W μ c) (hend : ¬ c.nreg 6 < c.nreg 7) :
    IBL d W μ c := by
  refine ⟨hJ.toCoreL, hJ.closed, fun h0 _ => ?_⟩
  have h67 : c.nreg 6 = c.nreg 7 := le_antisymm hJ.r6_le (not_lt.1 hend)
  intro x hx
  rw [← hJ.cur] at hx ⊢
  obtain ⟨-, i, h1, h2, rfl⟩ := hx
  exact hJ.closed_cur h0 i h1 (by rw [h67, hJ.r7]; exact h2)

theorem sum_nslotsL_le (he : MEnc d W) {c : Config} (hI : CoreL d W μ c) :
    ∑ k ∈ range (c.nreg 11), nslots d (qu d c k) ≤ ns d := by
  rw [← Finset.sum_image (f := nslots d) (fun k hk l hl h => hI.q_inj k (mem_range.1 hk) l
    (mem_range.1 hl) h)]
  have hsub : (range (c.nreg 11)).image (qu d c) ⊆ range (nv d) := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx; exact mem_range.2 (hI.q_black k (mem_range.1 hk)).1
  refine (sum_le_sum_of_subset hsub).trans ?_
  have : ∀ k ≤ nv d, ∑ u ∈ range k, nslots d u = off d k - off d 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih (by omega), nslots]
      have := he.off_mono k (by omega)
      have := off_le_off_of_mono he.off_mono (Nat.zero_le k) (by omega : k ≤ nv d)
      omega
  rw [this _ le_rfl, he.off_last]; omega

theorem scannedL_le (he : MEnc d W) {c : Config} (hI : CoreL d W μ c) : scanned d c ≤ ns d :=
  (sum_le_sum_of_subset (range_subset_range.2 hI.head_le)).trans (sum_nslotsL_le he hI)

theorem deqL_exec (he : MEnc d W) (c : Config) (hI : IBL d W μ c) (hlt : c.nreg 12 < c.nreg 25) :
    ∃ c' k, Exec (inp d) W deq c c' k ∧ JBL d W μ c' ∧ k = 7 ∧ c'.nreg 12 = c.nreg 12 + 1 ∧
      c'.nmem = c.nmem ∧ c'.nreg 7 - c'.nreg 6 = nslots d (qu d c (c.nreg 12)) := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hI.consts
  obtain ⟨h17, h18, h19, h20, h21⟩ := hI.consts2
  have htl := hI.tail_le
  have h13 : c.nreg 13 = 0 := by
    by_contra h; have := hI.r25; simp [h] at this; omega
  have hlt' : c.nreg 12 < c.nreg 11 := by have := hI.r25; simp [h13] at this; omega
  have hu := hI.q_black _ hlt'
  have hq : c.nmem (c.nreg 20 + c.nreg 12) = qu d c (c.nreg 12) := by rw [h20]; rfl
  unfold deq
  exec_block
  · config_simp; omega
  · config_simp; omega
  · config_simp; rw [hq]; have := hu.1; omega
  · exact he.word_le _
  · config_simp; rw [hq]; have := hu.1; omega
  · exact he.word_le _
  have hoff : ∀ v, (inp d).data.getD (v + c.nreg 3) 0 = off d v := fun v => by
    simp only [inp, off, word, h3]; congr 1; omega
  have hoff1 : ∀ v, (inp d).data.getD (v + c.nreg 3 + c.nreg 1) 0 = off d (v + 1) := fun v => by
    simp only [inp, off, word, h3, h1]; congr 1; omega
  refine ⟨hI.toJBL he hlt ‹_› (fun r hr => ?_) ?_ ?_ ?_ ?_ (fun r hr => ?_) rfl rfl, rfl, ?_, rfl,
    ?_⟩
  · config_simp
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  all_goals config_simp
  · rw [h1]
  · rw [hq]
  · rw [hq, hoff]
  · rw [hq, hoff1]
  · rcases hr with rfl | rfl | rfl <;> simp
  · rw [h1]
  · rw [hq, hoff, hoff1]; rfl

/-- **The search with levels.** -/
theorem bfsL_exec (he : MEnc d W) (c : Config) (hI : IBL d W μ c) :
    ∃ c' k, Exec (inp d) W (.whileLtN 12 25 (.seq deq (.whileLtN 6 7 slotL))) c c' k ∧
      IBL d W μ c' ∧ ¬ c'.nreg 12 < c'.nreg 25 ∧ k ≤ 34 * nv d + 25 * ns d + 2 := by
  obtain ⟨c', k, e, hI', hn, hk⟩ := Exec.whileLtN_potential (a := 12) (b := 25) (IBL d W μ)
    (fun c => 34 * (nv d - c.nreg 12) + 25 * (ns d - scanned d c)) (fun c h => h.wb)
    (fun c hc hlt => by
      obtain ⟨c₁, k₁, e₁, hJ, rfl, h12, hm1, hsl⟩ := deqL_exec he c hc hlt
      obtain ⟨c₂, k₂, e₂, ⟨hJ₂, h12', hpre⟩, hend, hk₂⟩ := Exec.whileLtN_potential (a := 6)
        (b := 7) (fun c' => JBL d W μ c' ∧ c'.nreg 12 = c₁.nreg 12 ∧
          ∀ k < c₁.nreg 12, qu d c' k = qu d c₁ k)
        (fun c => (c.nreg 7 - c.nreg 6) * 25) (fun c h => h.1.wb)
        (fun c' hc' hlt => by
          obtain ⟨c'', k', e', ⟨hJ', h12'', hpre'⟩, hk'⟩ := slotL_exec he c' hc'.1 hlt
          exact ⟨c'', k', e', ⟨hJ', h12''.trans hc'.2.1, fun k hk =>
            (hpre' k (hc'.2.1 ▸ hk)).trans (hc'.2.2 k hk)⟩, hk'⟩)
        ⟨hJ, rfl, fun _ _ => rfl⟩
      refine ⟨c₂, 7 + k₂, .seq e₁ e₂, hJ₂.toIBL hend, ?_⟩
      have hsc : scanned d c₂ = scanned d c + nslots d (qu d c (c.nreg 12)) := by
        unfold scanned
        rw [h12', h12, sum_range_succ]
        congr 1
        · refine sum_congr rfl fun k hk => ?_
          rw [hpre k (by rw [h12]; exact Nat.lt_succ_of_lt (mem_range.1 hk))]
          simp [qu, hm1]
        · rw [hpre _ (by omega)]; simp [qu, hm1]
      have hsle := scannedL_le he hJ₂.toCoreL
      rw [hsc] at hsle ⊢
      rw [h12', h12]
      have := hc.head_le; have := hc.tail_le
      have : c.nreg 12 < c.nreg 11 := by
        have h13 : c.nreg 13 = 0 := by
          by_contra h; have := hc.r25; simp [h] at this; omega
        have := hc.r25; simp [h13] at this; omega
      omega) hI
  refine ⟨c', k, e, hI', hn, ?_⟩
  have := Nat.sub_le (nv d) (c.nreg 12); have := Nat.sub_le (ns d) (scanned d c); omega

/-- Clearing the levels, from the state `c₀`. -/
structure IL1 (d : List ℕ) (W : ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  regs : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 24 → c.nreg r = c₀.nreg r
  mem : ∀ a, (a < 2 * nv d ∨ 3 * nv d ≤ a) → c.nmem a = c₀.nmem a
  r24 : c.nreg 24 ≤ nv d
  lv : ∀ x < c.nreg 24, c.nmem (2 * nv d + x) = 0
  out : c.output = c₀.output

theorem levClr_exec (he : MEnc d W) {c₀ : Config} (hC : Consts d c₀) (hC2 : Consts2 d c₀)
    (c : Config) (hI : IL1 d W c₀ c) (hv : c.nreg 24 < nv d) :
    ∃ c' k, Exec (inp d) W levClr c c' k ∧ IL1 d W c₀ c' ∧
      (nv d - c'.nreg 24) * 5 + k + 2 ≤ (nv d - c.nreg 24) * 5 := by
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  obtain ⟨h17, h18, h19, h20, h21⟩ := hC2
  have e19 := hI.regs 19 (by omega) (by omega) (by omega)
  have e0 := hI.regs 0 (by omega) (by omega) (by omega)
  have e1 := hI.regs 1 (by omega) (by omega) (by omega)
  unfold levClr
  exec_block
  · config_simp; omega
  · config_simp; omega
  refine ⟨⟨‹_›, fun r h9 h10 h24 => ?_, fun a ha => ?_, ?_, fun x hx => ?_,
    (by config_simp; exact hI.out)⟩, ?_⟩
  · config_simp; simp only [upd_apply, h9, h10, h24, ↓reduceIte]; exact hI.regs r h9 h10 h24
  · config_simp; rw [upd_other _ _ _ (by rw [e19, h19]; omega)]; exact hI.mem a ha
  · config_simp; omega
  · config_simp at hx; config_simp; rw [e1, h1] at hx
    simp only [upd_apply, e19, h19, e0, h0]
    split_ifs with h
    · rfl
    · exact hI.lv x (by omega)
  · config_simp; omega

/-- Setting the levels of the queue entries, from the state `c₀`. -/
structure IL2 (d : List ℕ) (W : ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  regs : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 24 → c.nreg r = c₀.nreg r
  mem : ∀ a, (a < 2 * nv d ∨ 3 * nv d ≤ a) → c.nmem a = c₀.nmem a
  r24 : c.nreg 24 ≤ c₀.nreg 11
  lv : ∀ x < nv d, c.nmem (2 * nv d + x) = if ∃ k < c.nreg 24, qu d c₀ k = x then 1 else 0
  out : c.output = c₀.output

theorem levSeed_exec (he : MEnc d W) {c₀ : Config} (hC : Consts d c₀) (hC2 : Consts2 d c₀)
    (hq : ∀ k < c₀.nreg 11, qu d c₀ k < nv d) (htl : c₀.nreg 11 ≤ nv d)
    (c : Config) (hI : IL2 d W c₀ c) (hv : c.nreg 24 < c₀.nreg 11) :
    ∃ c' k, Exec (inp d) W levSeed c c' k ∧ IL2 d W c₀ c' ∧
      (c₀.nreg 11 - c'.nreg 24) * 7 + k + 2 ≤ (c₀.nreg 11 - c.nreg 24) * 7 := by
  classical
  have hs := he.size
  have hc := hI.wb
  obtain ⟨h0, h1, h2, h3, h4, h14, h16⟩ := hC
  obtain ⟨h17, h18, h19, h20, h21⟩ := hC2
  have e19 := hI.regs 19 (by omega) (by omega) (by omega)
  have e20 := hI.regs 20 (by omega) (by omega) (by omega)
  have e1 := hI.regs 1 (by omega) (by omega) (by omega)
  have hqk : c.nmem (c.nreg 20 + c.nreg 24) = qu d c₀ (c.nreg 24) := by
    rw [e20, h20, hI.mem _ (by omega)]; rfl
  have hqn := hq _ hv
  unfold levSeed
  exec_block
  · config_simp; omega
  · config_simp; rw [hqk]; omega
  · config_simp; omega
  refine ⟨⟨‹_›, fun r h9 h10 h24 => ?_, fun a ha => ?_, ?_, fun x hx => ?_,
    (by config_simp; exact hI.out)⟩, ?_⟩
  · config_simp; simp only [upd_apply, h9, h10, h24, ↓reduceIte]; exact hI.regs r h9 h10 h24
  · config_simp; rw [hqk, upd_other _ _ _ (by rw [e19, h19]; omega)]; exact hI.mem a ha
  · config_simp; omega
  · config_simp
    simp only [hqk, e1, h1, e19, h19, upd_apply]
    by_cases hx' : x = qu d c₀ (c.nreg 24)
    · subst hx'
      have : ∃ k < c.nreg 24 + 1, qu d c₀ k = qu d c₀ (c.nreg 24) := ⟨c.nreg 24, by omega, rfl⟩
      simp [this]
    · have hne : 2 * nv d + x ≠ 2 * nv d + qu d c₀ (c.nreg 24) := by omega
      simp only [hne, ↓reduceIte]
      rw [hI.lv x hx]
      have : (∃ k < c.nreg 24 + 1, qu d c₀ k = x) ↔ ∃ k < c.nreg 24, qu d c₀ k = x := by
        constructor
        · rintro ⟨k, hk, he'⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · exact ⟨k, hk, he'⟩
          · exact absurd he'.symm hx'
        · rintro ⟨k, hk, he'⟩; exact ⟨k, by omega, he'⟩
      simp only [this]
  · config_simp; omega

/-- **The start of the search with levels.** -/
theorem IL2.toIBL {c₀ c c' : Config} (hS : ISd d W μ c₀) (h5 : c₀.nreg 5 = nv d)
    (hI : IL2 d W c₀ c) (hend : c.nreg 24 = c₀.nreg 11) (hwb : WordsBounded W c')
    (hr : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 12 → r ≠ 13 → r ≠ 24 → r ≠ 25 → c'.nreg r = c.nreg r)
    (h12 : c'.nreg 12 = 0) (h13 : c'.nreg 13 = 0) (h25 : c'.nreg 25 = c.nreg 11)
    (hmem : c'.nmem = c.nmem) (hout : c'.output = c.output) : IBL d W μ c' := by
  classical
  have hreg : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 12 → r ≠ 13 → r ≠ 24 → r ≠ 25 →
      c'.nreg r = c₀.nreg r := fun r a b e f g h => (hr r a b e f g h).trans (hI.regs r a b g)
  have hK : Keeps c₀ c' := fun r hr => hreg r (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨hC, hC2⟩ := consts_of_keeps hS.consts hS.consts2 hK
  have hm0 : ∀ a, (a < 2 * nv d ∨ 3 * nv d ≤ a) → c'.nmem a = c₀.nmem a := fun a ha => by
    rw [hmem]; exact hI.mem a ha
  have h11 : c'.nreg 11 = c₀.nreg 11 := hreg 11 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hvs : ∀ w < nv d, vs d c' w = 0 := fun w hw => by
    simp only [vs]; rw [hm0 _ (by omega)]; exact hS.clear w hw
  have hqu : ∀ k, qu d c' k = qu d c₀ k := fun k => by simp only [qu]; rw [hm0 _ (by omega)]
  have hlev : ∀ x, lev d c' x = if x < nv d ∧ ∃ k < c₀.nreg 11, qu d c₀ k = x then 1 else 0 := by
    intro x
    unfold lev
    by_cases hx : x < nv d
    · simp only [hx, true_and, ↓reduceIte, hmem]; rw [hI.lv x hx, hend]
    · simp [hx]
  have hqn : ∀ k < c₀.nreg 11, qu d c₀ k < nv d := fun k hk => (hS.q_mem k hk).1.1
  have hlq : ∀ k < c₀.nreg 11, lev d c' (qu d c' k) = 1 := fun k hk => by
    rw [hqu, hlev]; simp [hqn k hk, show ∃ k' < c₀.nreg 11, qu d c₀ k' = qu d c₀ k from ⟨k, hk, rfl⟩]
  refine ⟨⟨hwb, hC, hC2, fun v hv => (hm0 v (by omega)).trans (hS.mate v hv), hS.ismat,
    fun w hw => Or.inl (hvs w hw), fun w hw h => by rw [hvs w hw] at h; omega, by omega,
    by simp [h25, h13, h11, hI.regs 11 (by omega) (by omega) (by omega)], fun k hk => ?_, fun k hk l hl => ?_, fun k hk => ?_,
    fun b hb => ?_, fun b hb hb0 => ?_, fun b hb => ?_, fun b hb hmb => ?_,
    fun k l _ hl => ?_, fun h => by omega, fun _ k hk => ?_, fun w hw h => by
      rw [hvs w hw] at h; omega, fun h => by omega, fun _ w hw h => by rw [hvs w hw] at h; omega,
    by rw [hout]; exact hI.out.trans hS.out, fun b hb => ?_⟩, fun k hk => by omega,
    fun h => by omega⟩
  · rw [h11] at hk; rw [hqu]; exact (hS.q_mem k hk).1
  · rw [h11] at hk hl; rw [hqu, hqu]; exact hS.q_inj k hk l hl
  · rw [h11] at hk; rw [hlq k hk]; omega
  · rw [hlev] at hb; split_ifs at hb with h
    · obtain ⟨-, k, hk, he'⟩ := h; exact ⟨k, by rw [h11]; exact hk, by rw [hqu, he']⟩
    · omega
  · obtain ⟨k, hk, he'⟩ := hS.seed b (by rw [h5]; exact hb.1) hb hb0
    rw [hlev]; simp [hb.1, show ∃ k < c₀.nreg 11, qu d c₀ k = b from ⟨k, hk, he'⟩]
  · rw [hlev] at hb; split_ifs at hb with h
    obtain ⟨-, k, hk, rfl⟩ := h; exact (hS.q_mem k hk).2.1
  · exfalso
    rw [hlev] at hb; split_ifs at hb with h
    · obtain ⟨-, k, hk, rfl⟩ := h; exact hmb (hS.q_mem k hk).2.1
    · exact hb rfl
  · rw [h11] at hl; rw [hlq k (by omega), hlq l hl]
  · rw [h11] at hk; exact hlq k hk
  · exfalso; rw [hlev] at hb; split_ifs at hb <;> omega

end levels

/-! ### The depth-first search for a maximal set of level paths -/

/-- Edge pointers, black flags (`0` live, `1` dead, `2` used), recorded new partners, the stack of
black atoms and the whites between them. -/
def ptr (d : List ℕ) (c : Config) (b : ℕ) : ℕ := c.nmem (4 * nv d + b)
def bfl (d : List ℕ) (c : Config) (b : ℕ) : ℕ := c.nmem (5 * nv d + b)
def nmf (d : List ℕ) (c : Config) (x : ℕ) : ℕ := if x < nv d then c.nmem (6 * nv d + x) else 0
def stb (d : List ℕ) (c : Config) (k : ℕ) : ℕ := c.nmem (7 * nv d + k)
def stw (d : List ℕ) (c : Config) (k : ℕ) : ℕ := c.nmem (8 * nv d + k)

/-- The third set of constant registers: bases of the search arrays and the level `s + 1`. -/
def Consts3 (d : List ℕ) (s : ℕ) (c : Config) : Prop :=
  c.nreg 26 = 4 * nv d ∧ c.nreg 27 = 5 * nv d ∧ c.nreg 28 = 6 * nv d ∧ c.nreg 29 = 7 * nv d ∧
    c.nreg 30 = 8 * nv d ∧ c.nreg 31 = s + 1

/-- A slot of the live black atom `b` to the white `w` that the search has dealt with. -/
def Handled (d : List ℕ) (μ L : ℕ → ℕ) (s : ℕ) (c : Config) (b w : ℕ) : Prop :=
  nmf d c w ≠ 0 ∨ (μ w ≠ 0 ∧ (L (μ w - 1) ≠ L b + 1 ∨ s + 1 ≤ L b ∨ bfl d c (μ w - 1) ≠ 0 ∨
    ∃ k, k + 1 < c.nreg 32 ∧ stb d c k = b ∧ stb d c (k + 1) = μ w - 1))

/-- The state of the depth-first search, `μ` the matching and `L` the levels of the phase. -/
structure IDf (d : List ℕ) (W : ℕ) (μ L : ℕ → ℕ) (s : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  consts : Consts d c
  consts2 : Consts2 d c
  consts3 : Consts3 d s c
  mate : ∀ v < nv d, c.nmem v = μ v
  levm : ∀ x, lev d c x = L x
  np : NewPartners d μ L s (nmf d c)
  bf_used : ∀ b < nv d, (bfl d c b = 2 ↔ IsBlack d b ∧ nmf d c b ≠ 0)
  bf_le : ∀ b < nv d, bfl d c b ≤ 2
  bf_black : ∀ b < nv d, bfl d c b ≠ 0 → IsBlack d b
  sp_le : c.nreg 32 ≤ s + 1
  stk : ∀ k < c.nreg 32, stb d c k < nv d ∧ bfl d c (stb d c k) = 0 ∧ L (stb d c k) = k + 1
  stkw : ∀ k, k + 1 < c.nreg 32 → GAdj d (stb d c k) (stw d c k) ∧
    μ (stw d c k) = stb d c (k + 1) + 1 ∧ nmf d c (stw d c k) = 0
  dead : ∀ b < nv d, bfl d c b = 1 → ¬ ReachFree d μ L s (fun x => nmf d c x ≠ 0) b
  ptr_ge : ∀ b < nv d, off d b ≤ ptr d c b
  ptr_le : ∀ b < nv d, ptr d c b ≤ off d (b + 1)
  handled : ∀ b < nv d, bfl d c b = 0 → ∀ i, off d b ≤ i → i < ptr d c b →
    Handled d μ L s c b (tgt d i)
  roots : ∀ r < c.nreg 33, L r = 1 → bfl d c r ≠ 0
  cur : 0 < c.nreg 32 → stb d c 0 = c.nreg 33 ∧ c.nreg 33 < nv d
  rootdone : c.nreg 32 = 0 → c.nreg 33 < nv d → L (c.nreg 33) = 1 → bfl d c (c.nreg 33) ≠ 0 ∨
    c.nreg 34 = 0
  out : c.output = []
  Lle : ∀ x, L x ≤ nv d

section dfs
variable {d : List ℕ} {W : ℕ} {μ L : ℕ → ℕ} {s : ℕ}

/-- The registers other than the scratch ones are unchanged. -/
def KeepsD (c c' : Config) : Prop :=
  ∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 14 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨
    r = 20 ∨ r = 21 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 ∨ r = 31 ∨ r = 33 ∨ r = 34 →
    c'.nreg r = c.nreg r

theorem consts_of_keepsD {c c' : Config} (hC : Consts d c) (hC2 : Consts2 d c)
    (hC3 : Consts3 d s c) (h : KeepsD c c') : Consts d c' ∧ Consts2 d c' ∧ Consts3 d s c' := by
  have hK : Keeps c c' := fun r hr => h r (by omega)
  obtain ⟨a, b⟩ := consts_of_keeps hC hC2 hK
  obtain ⟨h26, h27, h28, h29, h30, h31⟩ := hC3
  exact ⟨a, b, (h 26 (by omega)).trans h26, (h 27 (by omega)).trans h27,
    (h 28 (by omega)).trans h28, (h 29 (by omega)).trans h29, (h 30 (by omega)).trans h30,
    (h 31 (by omega)).trans h31⟩

/-- **A black atom whose slots are exhausted is dead.** -/
theorem IDf.next_dead (hμ : IsMat d μ) (hL : Levels d μ L s) {c : Config} (hI : IDf d W μ L s c) {c' : Config}
    (hsp : 0 < c.nreg 32)
    (hex : ptr d c (stb d c (c.nreg 32 - 1)) = off d (stb d c (c.nreg 32 - 1) + 1))
    (hwb : WordsBounded W c') (hK : KeepsD c c') (h32 : c'.nreg 32 = c.nreg 32 - 1)
    (hout : c'.output = c.output)
    (hmem : c'.nmem = upd c.nmem (5 * nv d + stb d c (c.nreg 32 - 1)) 1) : IDf d W μ L s c' := by
  obtain ⟨hC, hC2, hC3⟩ := consts_of_keepsD hI.consts hI.consts2 hI.consts3 hK
  obtain ⟨hun, hu0, hLu⟩ := hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)
  generalize hgu : stb d c (c.nreg 32 - 1) = u at hun hu0 hLu hex hmem
  have e32 := h32
  have hb : ∀ x < nv d, bfl d c' x = if x = u then 1 else bfl d c x := fun x hx => by
    simp only [bfl, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hnm : nmf d c' = nmf d c := by
    funext x; simp only [nmf, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hptr : ∀ x < nv d, ptr d c' x = ptr d c x := fun x hx => by
    simp only [ptr, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hstb : ∀ k, stb d c' k = stb d c k := fun k => by
    simp only [stb, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hstw : ∀ k, stw d c' k = stw d c k := fun k => by
    simp only [stw, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hlev : ∀ x, lev d c' x = lev d c x := fun x => by
    simp only [lev, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hmt : ∀ v < nv d, c'.nmem v = c.nmem v := fun v hv => by
    simp only [hmem, upd_apply]; split_ifs <;> first | rfl | omega
  -- stack entries below the top are not `u` (their levels differ)
  have hne : ∀ k, k + 1 < c.nreg 32 → stb d c k ≠ u := fun k hk h => by
    have := (hI.stk k (by omega)).2.2; rw [h, hLu] at this; omega
  have hub : IsBlack d u := hL.lblack u (by rw [hLu]; omega)
  have hunm : nmf d c u = 0 := by
    by_contra h; have := (hI.bf_used u hun).2 ⟨hub, h⟩; omega
  -- `u` has no level walk to a free white avoiding the used set
  have hdead : ¬ ReachFree d μ L s (fun x => nmf d c x ≠ 0) u := by
    intro hr
    cases hr with
    | here h1 h2 h3 h4 h5 =>
      obtain ⟨-, i, hi1, hi2, rfl⟩ := h2
      rcases hI.handled u hun hu0 i hi1 (by rw [hex]; exact hi2) with h | ⟨h, -⟩
      · exact h4 h
      · exact h h3
    | step h1 h2 h3 h4 h5 h6 h7 =>
      obtain ⟨-, i, hi1, hi2, rfl⟩ := h2
      rcases hI.handled u hun hu0 i hi1 (by rw [hex]; exact hi2) with h | ⟨-, h⟩
      · exact h4 h
      · rcases h with h | h | h | ⟨k, hk, hk1, -⟩
        · exact h h6
        · omega
        · have hmn : μ (tgt d i) - 1 < nv d := by
            have := hL.lblack _ (by rw [h6]; omega); exact this.1
          rcases Nat.lt_or_ge (bfl d c (μ (tgt d i) - 1)) 2 with h' | h'
          · have h1' : bfl d c (μ (tgt d i) - 1) = 1 := by omega
            exact hI.dead _ hmn h1' h7
          · have h2' : bfl d c (μ (tgt d i) - 1) = 2 := by
              have := hI.bf_le _ hmn; omega
            exact h7.not_mem ((hI.bf_used _ hmn).1 h2').2
        · exact hne k hk hk1
  refine ⟨hwb, hC, hC2, hC3, fun v hv => (hmt v hv).trans (hI.mate v hv),
    fun x => (hlev x).trans (hI.levm x), hnm ▸ hI.np, fun b hb' => ?_, fun b hb' => ?_,
    fun b hb' h => ?_, by have := hI.sp_le; omega, fun k hk => ?_, fun k hk => ?_,
    fun b hb' h => ?_, fun b hb' => (hptr b hb').symm ▸ hI.ptr_ge b hb',
    fun b hb' => (hptr b hb').symm ▸ hI.ptr_le b hb',
    fun b hb' h i h1 h2 => ?_, fun r hr hLr => ?_, fun h => ?_, fun h hr hLr => ?_,
    hout.trans hI.out, hI.Lle⟩
  · rw [hb b hb', hnm]; split_ifs with h
    · subst h; simp [hunm]
    · exact hI.bf_used b hb'
  · rw [hb b hb']; split_ifs
    · omega
    · exact hI.bf_le b hb'
  · rw [hb b hb'] at h; split_ifs at h with h'
    · rw [h']; exact hub
    · exact hI.bf_black b hb' h
  · rw [e32] at hk; rw [hstb]
    obtain ⟨a, b, e⟩ := hI.stk k (by omega)
    refine ⟨a, ?_, e⟩
    rw [hb _ a]; simp only [hne k (by omega), ↓reduceIte]; exact b
  · rw [e32] at hk; rw [hstb, hstb, hstw, hnm]; exact hI.stkw k (by omega)
  · rw [hnm]
    rw [hb b hb'] at h; split_ifs at h with h'
    · subst h'; exact hdead
    · exact hI.dead b hb' h
  · have hbu : b ≠ u := fun e => by rw [hb b hb'] at h; simp [e] at h
    rw [hb b hb'] at h; simp only [hbu, ↓reduceIte] at h
    rw [hptr b hb'] at h2
    rcases hI.handled b hb' h i h1 h2 with h' | ⟨hm, h'⟩
    · left; rw [hnm]; exact h'
    · right; refine ⟨hm, ?_⟩
      have hmn : μ (tgt d i) - 1 < nv d := (hμ.1 _ (by rw [(hμ.2 _ hm).2]; omega)).1
      rcases h' with h' | h' | h' | ⟨k, hk, hk1, hk2⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · right; right; left
        rw [hb _ hmn]; split_ifs
        · omega
        · exact h'
      · rcases Nat.lt_or_ge (k + 1) (c.nreg 32 - 1) with hk' | hk'
        · right; right; right
          exact ⟨k, by rw [e32]; exact hk', by rw [hstb]; exact hk1, by rw [hstb]; exact hk2⟩
        · right; right; left
          have : k + 1 = c.nreg 32 - 1 := by omega
          rw [this, hgu] at hk2
          rw [hb _ hmn, ← hk2]; simp
  · rw [hb r (by
      by_contra hge
      have := (hL.lblack r (by omega)).1
      omega)]
    split_ifs
    · omega
    · exact hI.roots r (by rw [hK 33 (by omega)] at hr; exact hr) hLr
  · rw [e32] at h
    obtain ⟨h0, h1⟩ := hI.cur (by omega)
    refine ⟨by rw [hstb, hK 33 (by omega)]; exact h0, by rw [hK 33 (by omega)]; exact h1⟩
  · left
    rw [e32] at h
    obtain ⟨h0, h1⟩ := hI.cur hsp
    have : c.nreg 32 - 1 = 0 := by omega
    rw [this, h0] at hgu
    rw [hK 33 (by omega)] at hr ⊢
    rw [hb _ hr, hgu]; simp

/-- **A handled slot: advance the pointer.** -/
theorem IDf.next_skip (hL : Levels d μ L s) {c : Config} (hI : IDf d W μ L s c) {c' : Config} (hsp : 0 < c.nreg 32)
    (hi : ptr d c (stb d c (c.nreg 32 - 1)) < off d (stb d c (c.nreg 32 - 1) + 1))
    (hH : Handled d μ L s c (stb d c (c.nreg 32 - 1)) (tgt d (ptr d c (stb d c (c.nreg 32 - 1)))))
    (hwb : WordsBounded W c') (hK : KeepsD c c') (h32 : c'.nreg 32 = c.nreg 32)
    (hout : c'.output = c.output)
    (hmem : c'.nmem = upd c.nmem (4 * nv d + stb d c (c.nreg 32 - 1))
      (ptr d c (stb d c (c.nreg 32 - 1)) + 1)) : IDf d W μ L s c' := by
  obtain ⟨hC, hC2, hC3⟩ := consts_of_keepsD hI.consts hI.consts2 hI.consts3 hK
  obtain ⟨hun, hu0, hLu⟩ := hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)
  generalize hgu : stb d c (c.nreg 32 - 1) = u at hun hu0 hLu hi hH hmem
  have hb : ∀ x < nv d, bfl d c' x = bfl d c x := fun x hx => by
    simp only [bfl, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hnm : nmf d c' = nmf d c := by
    funext x; simp only [nmf, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hptr : ∀ x < nv d, ptr d c' x = if x = u then ptr d c u + 1 else ptr d c x := fun x hx => by
    simp only [ptr, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hstb : ∀ k, stb d c' k = stb d c k := fun k => by
    simp only [stb, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hstw : ∀ k, stw d c' k = stw d c k := fun k => by
    simp only [stw, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hlev : ∀ x, lev d c' x = lev d c x := fun x => by
    simp only [lev, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hmt : ∀ v < nv d, c'.nmem v = c.nmem v := fun v hv => by
    simp only [hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hHc : ∀ b w, Handled d μ L s c b w → Handled d μ L s c' b w := by
    intro b w h
    unfold Handled at h ⊢
    rw [hnm, h32]
    rcases h with h | ⟨hm, h⟩
    · exact Or.inl h
    · right; refine ⟨hm, ?_⟩
      rcases h with h | h | h | ⟨k, hk, hk1, hk2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; left
        simp only [bfl, hmem, upd_apply] at h ⊢
        split_ifs with h'
        · omega
        · exact h
      · exact Or.inr (Or.inr (Or.inr ⟨k, hk, by rw [hstb]; exact hk1, by rw [hstb]; exact hk2⟩))
  refine ⟨hwb, hC, hC2, hC3, fun v hv => (hmt v hv).trans (hI.mate v hv),
    fun x => (hlev x).trans (hI.levm x), hnm ▸ hI.np, fun b hb' => ?_, fun b hb' => ?_,
    fun b hb' h => ?_, by rw [h32]; exact hI.sp_le, fun k hk => ?_, fun k hk => ?_,
    fun b hb' h => ?_, fun b hb' => ?_, fun b hb' => ?_, fun b hb' h i h1 h2 => ?_,
    fun r hr hLr => ?_, fun h => ?_, fun h hr hLr => ?_, hout.trans hI.out, hI.Lle⟩
  · rw [hb b hb', hnm]; exact hI.bf_used b hb'
  · rw [hb b hb']; exact hI.bf_le b hb'
  · rw [hb b hb'] at h; exact hI.bf_black b hb' h
  · rw [h32] at hk; rw [hstb, hb _ (hI.stk k hk).1]; exact hI.stk k hk
  · rw [h32] at hk; rw [hstb, hstb, hstw, hnm]; exact hI.stkw k hk
  · rw [hb b hb'] at h; rw [hnm]; exact hI.dead b hb' h
  · rw [hptr b hb']; split_ifs with h
    · subst h; have := hI.ptr_ge b hb'; omega
    · exact hI.ptr_ge b hb'
  · rw [hptr b hb']; split_ifs with h
    · subst h; omega
    · exact hI.ptr_le b hb'
  · rw [hb b hb'] at h
    rw [hptr b hb'] at h2
    split_ifs at h2 with hbu
    · subst hbu
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
      · exact hHc _ _ (hI.handled b hb' h i h1 h2)
      · exact hHc _ _ hH
    · exact hHc _ _ (hI.handled b hb' h i h1 h2)
  · rw [hK 33 (by omega)] at hr
    have hrn : r < nv d := (hL.lblack r (by omega)).1
    rw [hb r hrn]; exact hI.roots r hr hLr
  · rw [h32] at h; rw [hstb, hK 33 (by omega)]; exact hI.cur h
  · rw [h32] at h; rw [hK 33 (by omega)] at hr hLr
    rw [hK 33 (by omega), hK 34 (by omega), hb _ hr]; exact hI.rootdone h hr hLr

/-- **A level arc to a live black atom: push it.** -/
theorem IDf.next_push (hμ : IsMat d μ) (hL : Levels d μ L s) {c : Config} (hI : IDf d W μ L s c)
    {c' : Config} (hsp : 0 < c.nreg 32)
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
      (μ (tgt d (ptr d c (stb d c (c.nreg 32 - 1)))) - 1)) : IDf d W μ L s c' := by
  obtain ⟨hC, hC2, hC3⟩ := consts_of_keepsD hI.consts hI.consts2 hI.consts3 hK
  obtain ⟨hun, hu0, hLu⟩ := hI.stk _ (show c.nreg 32 - 1 < c.nreg 32 by omega)
  generalize hgu : stb d c (c.nreg 32 - 1) = u at hun hu0 hLu hi hnw hm hlv hls hbf hmem
  generalize hgi : ptr d c u = i at hi hnw hm hlv hbf hmem
  generalize hgw : tgt d i = w at hnw hm hlv hbf hmem
  set u' := μ w - 1 with hu'
  have hu'n : u' < nv d := (hμ.1 _ (by rw [(hμ.2 _ hm).2]; omega)).1
  have hspn : c.nreg 32 < nv d := by have := hI.Lle u'; omega
  have hb : ∀ x < nv d, bfl d c' x = bfl d c x := fun x hx => by
    simp only [bfl, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hnm : nmf d c' = nmf d c := by
    funext x; simp only [nmf, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hptr : ∀ x < nv d, ptr d c' x = if x = u then i + 1 else ptr d c x := fun x hx => by
    simp only [ptr, hmem, upd_apply]; split_ifs <;> first | (rw [← hgi]; rfl) | rfl | omega
  have hstb : ∀ k < nv d, stb d c' k = if k = c.nreg 32 then u' else stb d c k := fun k hk => by
    simp only [stb, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hstw : ∀ k < nv d, stw d c' k = if k = c.nreg 32 - 1 then w else stw d c k :=
    fun k hk => by simp only [stw, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hlev : ∀ x, lev d c' x = lev d c x := fun x => by
    simp only [lev, hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hmt : ∀ v < nv d, c'.nmem v = c.nmem v := fun v hv => by
    simp only [hmem, upd_apply]; split_ifs <;> first | rfl | omega
  have hstb_lt : ∀ k < c.nreg 32, stb d c' k = stb d c k := fun k hk => by
    rw [hstb k (by omega)]; simp only [show k ≠ c.nreg 32 by omega, ↓reduceIte]
  have hHc : ∀ b w, Handled d μ L s c b w → Handled d μ L s c' b w := by
    intro b w h
    unfold Handled at h ⊢
    rw [hnm, h32]
    rcases h with h | ⟨hm, h⟩
    · exact Or.inl h
    · right; refine ⟨hm, ?_⟩
      rcases h with h | h | h | ⟨k, hk, hk1, hk2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; left
        have hx : μ w - 1 < nv d := (hμ.1 _ (by rw [(hμ.2 _ hm).2]; omega)).1
        rw [hb _ hx]; exact h
      · exact Or.inr (Or.inr (Or.inr ⟨k, by omega, by rw [hstb_lt k (by omega)]; exact hk1,
          by rw [hstb_lt (k + 1) hk]; exact hk2⟩))
  have hadj : GAdj d u w := ⟨(hL.lblack u (by rw [hLu]; omega)) |> black_atom, i,
    by rw [← hgi]; exact hI.ptr_ge u hun, hi, hgw⟩
  refine ⟨hwb, hC, hC2, hC3, fun v hv => (hmt v hv).trans (hI.mate v hv),
    fun x => (hlev x).trans (hI.levm x), hnm ▸ hI.np, fun b hb' => ?_, fun b hb' => ?_,
    fun b hb' h => ?_, by rw [h32]; omega, fun k hk => ?_, fun k hk => ?_,
    fun b hb' h => ?_, fun b hb' => ?_, fun b hb' => ?_, fun b hb' h j h1 h2 => ?_,
    fun r hr hLr => ?_, fun h => ?_, fun h => by omega, hout.trans hI.out, hI.Lle⟩
  · rw [hb b hb', hnm]; exact hI.bf_used b hb'
  · rw [hb b hb']; exact hI.bf_le b hb'
  · rw [hb b hb'] at h; exact hI.bf_black b hb' h
  · rw [h32] at hk; rw [hstb k (by omega)]; split_ifs with h
    · exact ⟨hu'n, by rw [hb _ hu'n]; exact hbf, by rw [hlv, hLu]; omega⟩
    · obtain ⟨a, b, e⟩ := hI.stk k (by omega); exact ⟨a, by rw [hb _ a]; exact b, e⟩
  · rw [h32] at hk; rw [hstb k (by omega), hstb (k + 1) (by omega), hstw k (by omega), hnm]
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show k + 1 < c.nreg 32 + 1 from hk) with hk' | hk'
    · simp only [show k ≠ c.nreg 32 by omega, show k + 1 ≠ c.nreg 32 by omega,
        show k ≠ c.nreg 32 - 1 by omega, ↓reduceIte]
      exact hI.stkw k hk'
    · obtain rfl : k = c.nreg 32 - 1 := by omega
      simp only [show c.nreg 32 - 1 ≠ c.nreg 32 by omega, hk', ↓reduceIte, hgu]
      exact ⟨hadj, by rw [hu']; omega, hnw⟩
  · rw [hb b hb'] at h; rw [hnm]; exact hI.dead b hb' h
  · rw [hptr b hb']; split_ifs with h
    · subst h; rw [← hgi]; have := hI.ptr_ge b hb'; omega
    · exact hI.ptr_ge b hb'
  · rw [hptr b hb']; split_ifs with h
    · subst h; omega
    · exact hI.ptr_le b hb'
  · rw [hb b hb'] at h
    rw [hptr b hb'] at h2
    split_ifs at h2 with hbu
    · subst hbu
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
      · exact hHc _ _ (hI.handled b hb' h j h1 (by rw [hgi]; exact h2))
      · -- the slot just pushed: the next stack entry
        rw [hgw]
        right; refine ⟨hm, Or.inr (Or.inr (Or.inr ⟨c.nreg 32 - 1, by rw [h32]; omega, ?_, ?_⟩))⟩
        · rw [hstb_lt _ (by omega), hgu]
        · rw [show c.nreg 32 - 1 + 1 = c.nreg 32 by omega, hstb _ hspn]; simp [hu']
    · exact hHc _ _ (hI.handled b hb' h j h1 h2)
  · rw [hK 33 (by omega)] at hr
    have hrn : r < nv d := (hL.lblack r (by omega)).1
    rw [hb r hrn]; exact hI.roots r hr hLr
  · rw [hstb_lt 0 hsp, hK 33 (by omega)]; exact hI.cur hsp

/-- The white after the `k`-th black atom of the stack on the found path. -/
def ywh (d : List ℕ) (c : Config) (w k : ℕ) : ℕ := if k + 1 < c.nreg 32 then stw d c k else w

/-- **A free white: record the path.** The new partners of the stack and the white `w` are
recorded, its black atoms marked used, and the stack emptied. -/
theorem nmf_ge {c : Config} {x : ℕ} (hx : nv d ≤ x) : nmf d c x = 0 := by
  simp [nmf, show ¬ x < nv d by omega]

theorem he_symm (hG : GraphOK d) {u w : ℕ} (h : GAdj d u w) : GAdj d w u := hG.symm u w h

theorem IDf.next_found (hG : GraphOK d) (hμ : IsMat d μ) (hL : Levels d μ L s)
    (hroot1 : ∀ b, L b = 1 → μ b = 0) {c : Config} (hI : IDf d W μ L s c) {c' : Config}
    (hsp : 0 < c.nreg 32) {w : ℕ}
    (hadj : GAdj d (stb d c (c.nreg 32 - 1)) w) (hnw : nmf d c w = 0) (hm : μ w = 0)
    (hwb : WordsBounded W c') (hK : KeepsD c c') (h32 : c'.nreg 32 = 0)
    (hout : c'.output = c.output)
    (hfr : ∀ a, (a < 5 * nv d ∨ 7 * nv d ≤ a) → a ≠ 4 * nv d + stb d c (c.nreg 32 - 1) →
      c'.nmem a = c.nmem a)
    (hptr : ptr d c' (stb d c (c.nreg 32 - 1)) = ptr d c (stb d c (c.nreg 32 - 1)) ∨
      ptr d c' (stb d c (c.nreg 32 - 1)) = ptr d c (stb d c (c.nreg 32 - 1)) + 1)
    (hptr_le : ptr d c' (stb d c (c.nreg 32 - 1)) ≤ off d (stb d c (c.nreg 32 - 1) + 1))
    (hbf_b : ∀ k < c.nreg 32, bfl d c' (stb d c k) = 2)
    (hbf_o : ∀ x < nv d, (∀ k < c.nreg 32, stb d c k ≠ x) → bfl d c' x = bfl d c x)
    (hnm_b : ∀ k < c.nreg 32, nmf d c' (stb d c k) = ywh d c w k + 1)
    (hnm_w : ∀ k < c.nreg 32, nmf d c' (ywh d c w k) = stb d c k + 1)
    (hnm_o : ∀ x < nv d, (∀ k < c.nreg 32, stb d c k ≠ x ∧ ywh d c w k ≠ x) →
      nmf d c' x = nmf d c x) :
    IDf d W μ L s c' := by
  obtain ⟨hC, hC2, hC3⟩ := consts_of_keepsD hI.consts hI.consts2 hI.consts3 hK
  set sp := c.nreg 32 with hsp_def
  -- the stack
  have hsk : ∀ k < sp, stb d c k < nv d ∧ bfl d c (stb d c k) = 0 ∧ L (stb d c k) = k + 1 :=
    hI.stk
  have hsb_inj : ∀ k < sp, ∀ l < sp, stb d c k = stb d c l → k = l := fun k hk l hl h => by
    have a := (hsk k hk).2.2; have b := (hsk l hl).2.2; rw [h] at a; omega
  have hsB : ∀ k < sp, IsBlack d (stb d c k) := fun k hk =>
    hL.lblack _ (by rw [(hsk k hk).2.2]; omega)
  have hyadj : ∀ k < sp, GAdj d (stb d c k) (ywh d c w k) := fun k hk => by
    unfold ywh; split_ifs with h
    · exact (hI.stkw k h).1
    · have : k = sp - 1 := by omega
      rw [this]; exact hadj
  have hyW : ∀ k < sp, IsWhite d (ywh d c w k) := fun k hk => hG.bip _ _ (hyadj k hk) (hsB k hk)
  have hymu : ∀ k < sp, μ (ywh d c w k) = if k + 1 < sp then stb d c (k + 1) + 1 else 0 :=
    fun k hk => by
      unfold ywh; split_ifs with h
      · exact (hI.stkw k h).2.1
      · exact hm
  have hy_inj : ∀ k < sp, ∀ l < sp, ywh d c w k = ywh d c w l → k = l := fun k hk l hl h => by
    have a := hymu k hk; have b := hymu l hl; rw [h] at a
    rw [a] at b
    by_cases h1 : k + 1 < sp <;> by_cases h2 : l + 1 < sp <;>
      simp only [h1, h2, ↓reduceIte] at b
    · have := hsb_inj _ h1 _ h2 (by omega); omega
    · omega
    · omega
    · omega
  have hynm : ∀ k < sp, nmf d c (ywh d c w k) = 0 := fun k hk => by
    unfold ywh; split_ifs with h
    · exact (hI.stkw k h).2.2
    · exact hnw
  have hsnm : ∀ k < sp, nmf d c (stb d c k) = 0 := fun k hk => by
    by_contra h
    have := (hI.bf_used _ (hsk k hk).1).2 ⟨hsB k hk, h⟩
    rw [(hsk k hk).2.1] at this; omega
  have hsy : ∀ k < sp, ∀ l < sp, stb d c k ≠ ywh d c w l := fun k hk l hl h =>
    not_black_white (hsB k hk) (h ▸ hyW l hl)
  -- the top of the stack is at level `s + 1`
  have htop : L (stb d c (sp - 1)) = s + 1 := by
    have h1 := (hsk (sp - 1) (by omega)).2.2
    have := hI.sp_le
    by_contra hne
    exact hL.nofree _ _ (by rw [h1]; omega) (by rw [h1]; omega) hadj hm
  -- the frames
  have hnm_lt : ∀ x, nmf d c' x ≠ 0 → x < nv d := fun x h => by
    by_contra hx; simp [nmf, hx] at h
  have hU_ge : ∀ x, nmf d c x ≠ 0 → nmf d c' x ≠ 0 := fun x h => by
    have hx : x < nv d := by by_contra hx; simp [nmf, hx] at h
    by_cases hc : ∃ k < sp, stb d c k = x ∨ ywh d c w k = x
    · obtain ⟨k, hk, h' | h'⟩ := hc
      · rw [← h', hnm_b k hk]; omega
      · rw [← h', hnm_w k hk]; omega
    · push Not at hc
      rw [hnm_o x hx (fun k hk => ⟨(hc k hk).1, (hc k hk).2⟩)]; exact h
  -- classification of a vertex: stack black, stack white, or neither
  have hcls : ∀ x < nv d, (∃ k < sp, stb d c k = x) ∨ (∃ k < sp, ywh d c w k = x) ∨
      (∀ k < sp, stb d c k ≠ x ∧ ywh d c w k ≠ x) := by
    intro x hx
    by_cases h1 : ∃ k < sp, stb d c k = x
    · exact Or.inl h1
    · by_cases h2 : ∃ k < sp, ywh d c w k = x
      · exact Or.inr (Or.inl h2)
      · push Not at h1 h2; exact Or.inr (Or.inr fun k hk => ⟨h1 k hk, h2 k hk⟩)
  have hNP := hI.np
  have hnp : NewPartners d μ L s (nmf d c') := by
    refine ⟨fun x hx => ?_, fun y hy hny hmy => ?_, fun y hy hny hmy => ?_, fun x hx hnx => ?_⟩
    · rcases hcls x (hnm_lt x hx) with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ho
      · rw [hnm_b k hk, Nat.add_sub_cancel, hnm_w k hk]; exact ⟨rfl, hyadj k hk⟩
      · rw [hnm_w k hk, Nat.add_sub_cancel, hnm_b k hk]
        exact ⟨rfl, he_symm hG (hyadj k hk)⟩
      · have hxn := hnm_lt x hx
        rw [hnm_o x hxn ho] at hx ⊢
        obtain ⟨e, ha⟩ := hNP.pair x hx
        have hp : ∀ k < sp, stb d c k ≠ nmf d c x - 1 ∧ ywh d c w k ≠ nmf d c x - 1 := by
          intro k hk
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have := hsnm k hk; rw [h, e] at this; omega
          · have := hynm k hk; rw [h, e] at this; omega
        have hpn : nmf d c x - 1 < nv d := by
          by_contra hge
          rw [nmf_ge (by omega)] at e; omega
        rw [hnm_o _ hpn hp]; exact ⟨e, ha⟩
    · rcases hcls y (hnm_lt y hny) with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ho
      · exact absurd hy (fun hw => not_black_white (hsB k hk) hw)
      · rw [hnm_w k hk, Nat.add_sub_cancel]
        have := hymu k hk; rw [hmy] at this
        by_cases h : k + 1 < sp
        · simp only [h, ↓reduceIte] at this; omega
        · have : k = sp - 1 := by omega
          rw [this]; exact htop
      · have hyn := hnm_lt y hny
        rw [hnm_o y hyn ho] at hny ⊢
        exact hNP.white_free y hy hny hmy
    · rcases hcls y (hnm_lt y hny) with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ho
      · exact absurd hy (fun hw => not_black_white (hsB k hk) hw)
      · have := hymu k hk
        by_cases h : k + 1 < sp
        · simp only [h, ↓reduceIte] at this
          rw [this, Nat.add_sub_cancel, hnm_w k hk, Nat.add_sub_cancel, hnm_b (k + 1) h]
          refine ⟨by omega, by rw [(hsk k hk).2.2]; omega, ?_⟩
          rw [(hsk k hk).2.2, (hsk (k + 1) h).2.2]
        · simp only [h, ↓reduceIte] at this; exact absurd this hmy
      · have hyn := hnm_lt y hny
        rw [hnm_o y hyn ho] at hny ⊢
        obtain ⟨a, b, e⟩ := hNP.white_mated y hy hny hmy
        exact ⟨hU_ge _ a, b, e⟩
    · rcases hcls x (hnm_lt x hnx) with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ho
      · rcases Nat.eq_zero_or_pos k with rfl | hpos
        · left; exact hroot1 _ (hsk 0 hk).2.2
        · right
          have hw := (hI.stkw (k - 1) (by omega)).2.1
          rw [show k - 1 + 1 = k by omega] at hw
          have hmx : μ (stb d c k) = stw d c (k - 1) + 1 := by
            have := (hμ.2 _ (by rw [hw]; omega)).2; rwa [hw, Nat.add_sub_cancel] at this
          rw [hmx, Nat.add_sub_cancel]
          have : ywh d c w (k - 1) = stw d c (k - 1) := by
            unfold ywh; simp only [show k - 1 + 1 < c.nreg 32 by omega, ↓reduceIte]
          rw [← this, hnm_w (k - 1) (by omega)]; omega
      · exact absurd hx (fun hb => not_black_white hb (hyW k hk))
      · have hxn := hnm_lt x hnx
        rw [hnm_o x hxn ho] at hnx
        rcases hNP.black x hx hnx with h | h
        · exact Or.inl h
        · exact Or.inr (hU_ge _ h)
  have hu := (hsk (sp - 1) (by omega)).1
  have hbf_ge : ∀ x < nv d, bfl d c x ≠ 0 → bfl d c' x ≠ 0 := fun x hx h => by
    by_cases hc : ∃ k < sp, stb d c k = x
    · obtain ⟨k, hk, rfl⟩ := hc; rw [hbf_b k hk]; omega
    · push Not at hc; rw [hbf_o x hx hc]; exact h
  refine ⟨hwb, hC, hC2, hC3, fun v hv => (hfr v (by omega) (by omega)).trans (hI.mate v hv),
    fun x => ?_, hnp, fun b hb => ?_, fun b hb => ?_, fun b hb h => ?_, by omega,
    fun k hk => by omega, fun k hk => by omega, fun b hb h => ?_, fun b hb => ?_, fun b hb => ?_,
    fun b hb h i h1 h2 => ?_, fun r hr hLr => ?_, fun h => by omega, fun _ hr hLr => ?_,
    hout.trans hI.out, hI.Lle⟩
  · rw [← hI.levm x]; unfold lev
    split_ifs with h
    · exact hfr _ (by omega) (by omega)
    · rfl
  · by_cases hc : ∃ k < sp, stb d c k = b
    · obtain ⟨k, hk, rfl⟩ := hc
      rw [hbf_b k hk, hnm_b k hk]; simp [hsB k hk]
    · push Not at hc
      rw [hbf_o b hb hc]
      rcases hcls b hb with ⟨k, hk, h⟩ | ⟨k, hk, rfl⟩ | ho
      · exact absurd h (hc k hk)
      · rw [hnm_w k hk]
        have h0 : bfl d c (ywh d c w k) = 0 := by
          by_contra h0; exact not_black_white (hI.bf_black _ hb h0) (hyW k hk)
        rw [h0]
        constructor
        · intro h; omega
        · rintro ⟨hb', -⟩; exact absurd (hyW k hk) (fun hw => not_black_white hb' hw)
      · rw [hnm_o b hb ho]; exact hI.bf_used b hb
  · by_cases hc : ∃ k < sp, stb d c k = b
    · obtain ⟨k, hk, rfl⟩ := hc; rw [hbf_b k hk]
    · push Not at hc; rw [hbf_o b hb hc]; exact hI.bf_le b hb
  · by_cases hc : ∃ k < sp, stb d c k = b
    · obtain ⟨k, hk, rfl⟩ := hc; exact hsB k hk
    · push Not at hc; rw [hbf_o b hb hc] at h; exact hI.bf_black b hb h
  · by_cases hc : ∃ k < sp, stb d c k = b
    · obtain ⟨k, hk, rfl⟩ := hc; rw [hbf_b k hk] at h; omega
    · push Not at hc; rw [hbf_o b hb hc] at h
      exact fun hr => hI.dead b hb h (hr.mono fun x hx => hU_ge x hx)
  · by_cases hbu : b = stb d c (sp - 1)
    · subst hbu; rcases hptr with h | h <;> rw [h] <;> have := hI.ptr_ge _ hu <;> omega
    · rw [show ptr d c' b = ptr d c b from hfr _ (by omega) (by
        intro e; exact hbu (by omega))]; exact hI.ptr_ge b hb
  · by_cases hbu : b = stb d c (sp - 1)
    · subst hbu; exact hptr_le
    · rw [show ptr d c' b = ptr d c b from hfr _ (by omega) (by
        intro e; exact hbu (by omega))]; exact hI.ptr_le b hb
  · have hc : ∀ k < sp, stb d c k ≠ b := fun k hk e => by
      rw [← e, hbf_b k hk] at h; omega
    rw [hbf_o b hb hc] at h
    have hbu : b ≠ stb d c (sp - 1) := fun e => hc (sp - 1) (by omega) e.symm
    rw [show ptr d c' b = ptr d c b from hfr _ (by omega) (by
        intro e; exact hbu (by omega))] at h2
    rcases hI.handled b hb h i h1 h2 with h' | ⟨hm', h'⟩
    · left; exact hU_ge _ h'
    · right; refine ⟨hm', ?_⟩
      have hx : μ (tgt d i) - 1 < nv d := (hμ.1 _ (by rw [(hμ.2 _ hm').2]; omega)).1
      rcases h' with h' | h' | h' | ⟨k, hk, hk1, -⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl (hbf_ge _ hx h')))
      · exact absurd hk1 (hc k (by omega))
  · rw [hK 33 (by omega)] at hr
    have hrn : r < nv d := (hL.lblack r (by omega)).1
    exact hbf_ge r hrn (hI.roots r hr hLr)
  · left
    obtain ⟨h0, -⟩ := hI.cur hsp
    rw [hK 33 (by omega), ← h0, hbf_b 0 hsp]; omega

end dfs

end HK

end ClarFries
