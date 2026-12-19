module

public import ClarFries.Decide.Code
public import ClarFries.Decide.Search
public import ClarFries.Plane.Reach

/-!
# Deciding the hypothesis for bipartite plane skeletons, given a Kekulé structure

By `Skeleton.unenclosed_iff_reach`, `Skeleton.Unenclosed` holds iff every defect is reachable from
the outer face, and reaches it, in the discordance digraph of one Kekulé structure `M₀` on the
faces. Both are searches from the outer face: in the digraph, and in its reverse, which is the block
digraph with an arc across `x` iff `x` is not discordant (`Skeleton.disc_symm`).

* `Code.rcode`: the code of a block digraph for `search` (`ClarFries/Decide/Search.lean`), with
  one source block (flag `2`) and a set of target blocks (flag `1`); `Code.allReached_rcode`.
* `Skeleton.decideUnenclosed_runsWithin`: the two runs of `search`, each within
  `33 F + 16 D + 22 ≤ 147 n + 22` steps, output `[1]` and `[1]` iff `Unenclosed` holds.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

namespace Code

open Finset

section rcode

variable {D : Type*} [Fintype D] [DecidableEq D] (blk : D → Finset D) (nxt : D → D)

open Classical in
/-- The flag words: `2` on the source block, `1` on the targets. -/
noncomputable def rFlag (src : Finset D) (T : Finset (Finset D)) (f : Finset D) : ℕ :=
  if f = src then 2 else if f ∈ T then 1 else 0

open Classical in
/-- The weight words: `1` on arc slots. -/
noncomputable def rWt (arc : D → Prop) (x : D) : ℕ := if arc x then 1 else 0

/-- The code of a block digraph with a source and targets, for `search`. -/
noncomputable abbrev rcode (src : Finset D) (T : Finset (Finset D)) (arc : D → Prop) : List ℕ :=
  code blk nxt (rFlag src T) (rWt arc)

/-- The arcs of a block digraph. -/
def BR (arc : D → Prop) (f g : Finset D) : Prop := ∃ x, blk x = f ∧ blk (nxt x) = g ∧ arc x

variable {blk nxt} (hmem : ∀ x, x ∈ blk x) (hblk : ∀ x y, y ∈ blk x → blk y = blk x)
include hmem hblk

variable {src : Finset D} {T : Finset (Finset D)} {arc : D → Prop}

theorem rcode_renc :
    Search.REnc (rcode blk nxt src T arc)
      (4 + 2 * nv (rcode blk nxt src T arc) + 2 * ns (rcode blk nxt src T arc)) where
  word_le i := by
    rw [nv_code, ns_code]
    exact word_code_le hmem hblk (fun f => by unfold rFlag; split_ifs <;> omega)
      (fun x => by unfold rWt; split_ifs <;> omega) i
  size := le_rfl
  off_zero := by rw [off_code (Nat.zero_le _)]; simp [boff]
  off_last := by rw [nv_code, off_code le_rfl, ns_code, boff_last hmem hblk]
  off_mono v hv := by
    rw [nv_code] at hv
    rw [off_code hv.le, off_code hv]; exact boff_mono (Nat.le_succ v)
  arc_tgt i hi _ := by
    rw [ns_code] at hi
    obtain ⟨x, rfl⟩ := bslot_surj hmem hblk hi
    rw [tgt_code hmem hblk, nv_code]; exact bnum_lt (mem_blocks _)

theorem bnum_of_slot {x : D} {u : ℕ}
    (h1 : boff blk u ≤ bslot blk x) (h2 : bslot blk x < boff blk (u + 1)) :
    bnum blk (blk x) = u := by
  by_contra hne
  have hx := bslot_lt_succ hmem hblk x
  have hx' : boff blk (bnum blk (blk x)) ≤ bslot blk x := Nat.le_add_right _ _
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := boff_mono (blk := blk) (u := bnum blk (blk x) + 1) (v := u) hlt; omega
  · have := boff_mono (blk := blk) (u := u + 1) (v := bnum blk (blk x)) hlt; omega

theorem rarc_iff {u v : ℕ} :
    Search.RArc (rcode blk nxt src T arc) u v ↔
      ∃ x, bnum blk (blk x) = u ∧ bnum blk (blk (nxt x)) = v ∧ arc x := by
  classical
  constructor
  · rintro ⟨hu, i, h1, h2, hw, rfl⟩
    rw [nv_code] at hu
    rw [off_code hu.le] at h1
    rw [off_code (show u + 1 ≤ (blocks blk).card by omega)] at h2
    have hi : i < Fintype.card D := by
      have := boff_mono (blk := blk) (u := u + 1) (v := (blocks blk).card)
        (show u + 1 ≤ (blocks blk).card by omega)
      rw [boff_last hmem hblk] at this; omega
    obtain ⟨x, rfl⟩ := bslot_surj hmem hblk hi
    rw [wt_code hmem hblk, rWt] at hw
    refine ⟨x, bnum_of_slot hmem hblk h1 h2, (tgt_code hmem hblk x).symm, ?_⟩
    by_contra h; simp [h] at hw
  · rintro ⟨x, rfl, rfl, ha⟩
    refine ⟨by rw [nv_code]; exact bnum_lt (mem_blocks x), bslot blk x, ?_, ?_, ?_,
      tgt_code hmem hblk x⟩
    · rw [off_code (bnum_lt (mem_blocks x)).le]; exact Nat.le_add_right _ _
    · rw [off_code (bnum_lt (mem_blocks x))]; exact bslot_lt_succ hmem hblk x
    · rw [wt_code hmem hblk, rWt]; simp [ha]

/-- Paths of the code are paths of the block digraph. -/
theorem reach_rcode_iff {f g : Finset D} (hf : f ∈ blocks blk) (hg : g ∈ blocks blk) :
    Relation.ReflTransGen (Search.RArc (rcode blk nxt src T arc)) (bnum blk f) (bnum blk g) ↔
      Relation.ReflTransGen (BR blk nxt arc) f g := by
  constructor
  · intro h
    have key : ∀ a b, Relation.ReflTransGen (Search.RArc (rcode blk nxt src T arc)) a b →
        ∀ f ∈ blocks blk, bnum blk f = a → ∃ g ∈ blocks blk, bnum blk g = b ∧
          Relation.ReflTransGen (BR blk nxt arc) f g := by
      intro a b hab
      induction hab with
      | refl => intro f hf hfa; exact ⟨f, hf, hfa, .refl⟩
      | tail _ hbc ih =>
        intro f hf hfa
        obtain ⟨g, hg, hgb, hr⟩ := ih f hf hfa
        obtain ⟨x, hx1, hx2, ha⟩ := (rarc_iff hmem hblk).1 hbc
        have : blk x = g := bnum_inj (mem_blocks x) hg (hx1.trans hgb.symm)
        exact ⟨blk (nxt x), mem_blocks _, hx2, hr.tail ⟨x, this, rfl, ha⟩⟩
    obtain ⟨g', hg', hgg, hr⟩ := key _ _ h f hf rfl
    rwa [bnum_inj hg' hg hgg] at hr
  · intro h
    clear hg
    induction h with
    | refl => exact .refl
    | tail _ hbc ih =>
      obtain ⟨x, rfl, rfl, ha⟩ := hbc
      exact ih.tail ((rarc_iff hmem hblk).2 ⟨x, rfl, rfl, ha⟩)

/-- **The search decides reachability of the targets from the source.** -/
theorem allReached_rcode (hsrc : src ∈ blocks blk) (hT : ∀ f ∈ T, f ∈ blocks blk)
    (hsT : src ∉ T) :
    Search.AllReached (rcode blk nxt src T arc) ↔
      ∀ f ∈ T, Relation.ReflTransGen (BR blk nxt arc) src f := by
  classical
  have hflag : ∀ v < (blocks blk).card, flag (rcode blk nxt src T arc) v =
      rFlag src T (bat blk v) := fun v hv => flag_code hv
  have hsrc_iff : ∀ s, Search.IsSrc (rcode blk nxt src T arc) s ↔ s = bnum blk src := by
    intro s
    unfold Search.IsSrc; rw [nv_code]
    constructor
    · rintro ⟨hs, h⟩
      rw [hflag s hs, rFlag] at h
      split_ifs at h with h1 h2
      · rw [← h1, bnum_bat hs]
      · omega
      · omega
    · rintro rfl
      refine ⟨bnum_lt hsrc, ?_⟩
      rw [hflag _ (bnum_lt hsrc), bat_bnum hsrc, rFlag]; simp
  constructor
  · intro h f hf
    have hfb := hT f hf
    obtain ⟨s, hs, hr⟩ := h (bnum blk f) ⟨by rw [nv_code]; exact bnum_lt hfb, by
      rw [hflag _ (bnum_lt hfb), bat_bnum hfb, rFlag]
      simp [hf, show f ≠ src from fun e => hsT (e ▸ hf)]⟩
    rw [(hsrc_iff s).1 hs] at hr
    exact (reach_rcode_iff hmem hblk hsrc hfb).1 hr
  · intro h v ⟨hv, hfv⟩
    rw [nv_code] at hv
    rw [hflag v hv, rFlag] at hfv
    have h2 : bat blk v ∈ T := by
      by_contra h2
      by_cases h1 : bat blk v = src <;> simp [h1, h2] at hfv
    refine ⟨bnum blk src, (hsrc_iff _).2 rfl, ?_⟩
    have := (reach_rcode_iff (src := src) (T := T) hmem hblk hsrc (bat_mem hv)).2 (h _ h2)
    rwa [bnum_bat hv] at this

end rcode

end Code

end ClarFries

namespace ClarFries

open Finset Code WordRAM WordRAM.Machine HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

variable (X : Skeleton G) {col : V → ZMod 2}

theorem blocks_faceOf : blocks (faceOf X.rot) = faces X.rot := by
  classical
  ext f; simp [blocks, faces]

/-- The reverse of the discordance digraph is the block digraph of the concordant darts. -/
theorem reach_reverse (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (M : G.Subgraph)
    {a b : Finset G.Dart} :
    Relation.ReflTransGen (X.DArc col M) a b ↔
      Relation.ReflTransGen (BR (faceOf X.rot) (fun x : G.Dart => x.symm)
        (fun x => ¬ Disc col M x)) b a := by
  have key : ∀ f g, X.DArc col M f g ↔
      BR (faceOf X.rot) (fun x : G.Dart => x.symm) (fun x => ¬ Disc col M x) g f := by
    intro f g
    constructor
    · rintro ⟨x, h1, h2, h3⟩
      refine ⟨x.symm, h2, by simp only [SimpleGraph.Dart.symm_symm]; exact h1, ?_⟩
      show ¬ Disc col M x.symm
      rw [disc_symm hcol]; exact not_not.2 h3
    · rintro ⟨y, h1, h2, h3⟩
      refine ⟨y.symm, h2, by simp only [SimpleGraph.Dart.symm_symm]; exact h1, ?_⟩
      exact (disc_symm hcol M y).2 h3
  have : Function.swap (BR (faceOf X.rot) (fun x : G.Dart => x.symm)
      (fun x => ¬ Disc col M x)) = X.DArc col M := by
    funext f g; exact propext (key f g).symm
  rw [← this, Relation.reflTransGen_swap]

/-- The code of the discordance digraph of `M`, for the forward search. -/
noncomputable abbrev fwdCode (col : V → ZMod 2) (M : G.Subgraph) : List ℕ :=
  rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects (Disc col M)

/-- The code of the reversed discordance digraph of `M`, for the backward search. -/
noncomputable abbrev bwdCode (col : V → ZMod 2) (M : G.Subgraph) : List ℕ :=
  rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects (fun x => ¬ Disc col M x)

/-- **Deciding the hypothesis for a bipartite plane skeleton, given a Kekulé structure `M`**:
`search` on the forward and on the backward code of the discordance digraph of `M` (one vertex
per face, one slot per dart) outputs `[1]` and `[1]` iff `Unenclosed` holds, each within
`49 D + 22 ≤ 147 n + 22` steps (`D` darts, `n` atoms), all words at most `4 D + 4`. -/
theorem decideUnenclosed_runsWithin (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    RunsWithin (Stmt.compile Search.search 0 ++ [Instr.halt]) (inp (X.fwdCode col M))
        (4 * Fintype.card G.Dart + 4) (49 * Fintype.card G.Dart + 22)
        (Search.answer (X.fwdCode col M)) ∧
      RunsWithin (Stmt.compile Search.search 0 ++ [Instr.halt]) (inp (X.bwdCode col M))
        (4 * Fintype.card G.Dart + 4) (49 * Fintype.card G.Dart + 22)
        (Search.answer (X.bwdCode col M)) ∧
      (X.Unenclosed ↔ Search.answer (X.fwdCode col M) = [1] ∧
        Search.answer (X.bwdCode col M) = [1]) ∧
      49 * Fintype.card G.Dart + 22 ≤ 147 * Fintype.card V + 22 := by
  classical
  have hmem : ∀ x : G.Dart, x ∈ faceOf X.rot x := fun x => by
    simp [faceOf, Equiv.Perm.SameCycle.refl]
  have hblk : ∀ x y : G.Dart, y ∈ faceOf X.rot x → faceOf X.rot y = faceOf X.rot x :=
    fun x y hy => X.faceOf_eq_of_mem_faces (by simp [faces]) hy
  have hsrc : X.outer ∈ blocks (faceOf X.rot) := by rw [X.blocks_faceOf]; exact X.outer_mem
  have hT : ∀ f ∈ X.defects, f ∈ blocks (faceOf X.rot) := fun f hf => by
    rw [X.blocks_faceOf]; exact mem_of_mem_erase (X.defects_subset hf)
  have hsT : X.outer ∉ X.defects := fun h => by
    have := X.defects_subset h; simp at this
  have hFD : (faces X.rot).card ≤ Fintype.card G.Dart := by
    rw [faces]; exact card_image_le.trans (by simp)
  have hD : Fintype.card G.Dart ≤ 3 * Fintype.card V := by
    rw [G.dart_card_eq_sum_degrees]
    calc ∑ v, G.degree v ≤ ∑ _v : V, 3 :=
          sum_le_sum fun v _ => by rcases X.degree_two_or_three v with h | h <;> omega
      _ = 3 * Fintype.card V := by simp [mul_comm]
  -- the two runs
  have run : ∀ arc : G.Dart → Prop,
      RunsWithin (Stmt.compile Search.search 0 ++ [Instr.halt])
        (inp (rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects arc))
        (4 * Fintype.card G.Dart + 4) (49 * Fintype.card G.Dart + 22)
        (Search.answer (rcode (faceOf X.rot) (fun x : G.Dart => x.symm) X.outer X.defects arc)) := by
    intro arc
    have h := Search.search_runsWithin (rcode_renc hmem hblk (src := X.outer) (T := X.defects)
      (arc := arc) (nxt := fun x : G.Dart => x.symm))
    rw [nv_code, ns_code, X.blocks_faceOf] at h
    obtain ⟨k, hk, h1, h2⟩ := h
    refine ⟨k, by omega, fun i hi => ?_, h2⟩
    obtain ⟨c', hc', hw⟩ := h1 i hi
    exact ⟨c', hc', ⟨fun r => (hw.1 r).trans (by omega), fun a => (hw.2 a).trans (by omega)⟩⟩
  refine ⟨run _, run _, ?_, by omega⟩
  have hans : ∀ d, Search.answer d = [1] ↔ Search.AllReached d := by
    intro d; unfold Search.answer; split_ifs with h <;> simp [h]
  rw [hans, hans, allReached_rcode hmem hblk hsrc hT hsT,
    allReached_rcode hmem hblk hsrc hT hsT, X.unenclosed_iff_reach hcol hM]
  constructor
  · intro h
    refine ⟨fun D hD => (h D hD).1, fun D hD => (X.reach_reverse hcol M).1 (h D hD).2⟩
  · rintro ⟨h1, h2⟩ D hD
    exact ⟨h1 D hD, (X.reach_reverse hcol M).2 (h2 D hD)⟩

end Skeleton

end ClarFries
