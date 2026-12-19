module

public import ClarFries.Plane.Rim

/-!
# The parity test: rays from the defects

To decide the hypothesis, fix, for each defect `D`, a dual path from `D` to the outer
face (`Skeleton.DualPath`, "a ray"), and count the double bonds of a Kekulé structure that it
crosses (`Skeleton.crossings`). Then `Skeleton.Unenclosed` holds iff, for every defect, all
Kekulé structures cross its ray with the same parity (`Skeleton.unenclosed_iff_parity`).

The geometric input is the two-sidedness of a cycle `Z` of the skeleton, proved from exactness:
the cochain of `Z` is the coboundary of a height `H` on faces; the boundary of any set of faces has
even degree at every atom (`boundary_even`); an even set of bonds of a cycle is empty or the whole
cycle (`cycle_cut`); hence `H` takes two values, is constant on the faces joined to the outer face
without crossing `Z`, and differs by one on every face cut off by `Z` (`height_of_encloses`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

variable (X : Skeleton G)

/-! ### Boundaries of sets of faces -/

/-- The darts at an atom are permuted by the rotation. -/
theorem sum_rot_fiber {β : Type*} [AddCommMonoid β] (f : G.Dart → β) (v : V) :
    ∑ y ∈ univ.filter (fun y : G.Dart => y.fst = v), f (X.rot y) =
      ∑ y ∈ univ.filter (fun y : G.Dart => y.fst = v), f y := by
  refine Finset.sum_nbij' X.rot X.rot.symm ?_ ?_ ?_ ?_ ?_
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; rw [X.rot_fst, hy]
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [← hy, ← X.rot_fst (X.rot.symm y), Equiv.apply_symm_apply]
  · intro y _; simp
  · intro y _; simp
  · intro y _; rfl

/-- **The boundary of a set of faces is even at every atom.** For a predicate `s` on darts that
is constant along faces, the number of darts at `v` whose bond separates `s` from `¬ s` is
even. -/
theorem boundary_even (s : G.Dart → Prop) [DecidablePred s] (hs : ∀ x, s (X.next x) ↔ s x)
    (v : V) :
    Even ((univ.filter fun y : G.Dart => y.fst = v ∧ ¬ (s y ↔ s y.symm)).card) := by
  -- `s y.symm ↔ s (rot y)`
  have hrot : ∀ y, s y.symm ↔ s (X.rot y) := by
    intro y
    have := hs y.symm
    rw [X.toHexSystem.next_eq, SimpleGraph.Dart.symm_symm] at this
    exact this.symm
  let t : G.Dart → ℤ := fun y => if s y then 1 else 0
  have hsum : ∑ y ∈ univ.filter (fun y : G.Dart => y.fst = v), (t y - t (X.rot y)) = 0 := by
    rw [Finset.sum_sub_distrib, X.sum_rot_fiber t v, sub_self]
  -- each term is `[boundary] - 2 [entering]`
  let k : G.Dart → ℤ := fun y => if ¬ s y ∧ s (X.rot y) then 1 else 0
  have hterm : ∀ y, t y - t (X.rot y) =
      (if ¬ (s y ↔ s y.symm) then 1 else 0) - 2 * k y := by
    intro y
    have h3 := (hrot y).symm
    by_cases h1 : s y <;> by_cases h2 : s y.symm <;> simp [t, k, h1, h2, h3]
  rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole] at hsum
  refine ⟨∑ y ∈ univ.filter (fun y : G.Dart => y.fst = v), k y |>.toNat, ?_⟩
  have hk : 0 ≤ ∑ y ∈ univ.filter (fun y : G.Dart => y.fst = v), k y :=
    Finset.sum_nonneg fun y _ => by simp only [k]; split_ifs <;> norm_num
  rw [Finset.filter_filter] at hsum
  omega

/-! ### Even sets of bonds on a cycle -/

theorem dart_ext' {x y : G.Dart} (h : x.toProd = y.toProd) : x = y :=
  SimpleGraph.Dart.ext _ _ h

/-- A property that propagates along a chain holds everywhere on it. -/
theorem chain_iff {α : Type*} {R R' : α → α → Prop} {P : α → Prop} :
    ∀ l : List α, (∀ a ∈ l, ∀ b ∈ l, R a b → R' a b → (P a ↔ P b)) →
      List.IsChain R l → List.IsChain R' l → ∀ a ∈ l, ∀ b ∈ l, (P a ↔ P b) := by
  intro l
  induction l with
  | nil => intro _ _ _ a ha; simp at ha
  | cons a t ih =>
    intro hR h1 h2 x hx y hy
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hx hy; rw [hx, hy]
    | cons b t =>
      rw [List.isChain_cons_cons] at h1 h2
      have hab := hR a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self) h1.1 h2.1
      have ih' := ih (fun a' ha' b' hb' => hR a' (List.mem_cons_of_mem _ ha') b'
        (List.mem_cons_of_mem _ hb')) h1.2 h2.2
      have key : ∀ z ∈ a :: b :: t, (P z ↔ P b) := by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hab
        · exact ih' z hz b List.mem_cons_self
      exact (key x hx).trans (key y hy).symm

/-- **An even set of bonds of a cycle is empty or the whole cycle.** -/
theorem cycle_cut {u : V} {Z : G.Walk u u} (hZ : Z.IsCycle) (β : G.Dart → Prop)
    [DecidablePred β] (hsymm : ∀ x, β x.symm ↔ β x) (hsub : ∀ x, β x → x.edge ∈ Z.edges)
    (heven : ∀ v, Even ((univ.filter fun y : G.Dart => y.fst = v ∧ β y).card)) :
    (∀ x, ¬ β x) ∨ (∀ x, x.edge ∈ Z.edges → β x) := by
  classical
  have hcyc := hZ.isCycles_spanningCoe_toSubgraph
  -- at a vertex with two distinct neighbours along `Z`, `β` agrees on the two bonds
  have local_eq : ∀ (w a b : V) (ha : G.Adj w a) (hb : G.Adj w b), a ≠ b →
      s(w, a) ∈ Z.edges → s(w, b) ∈ Z.edges →
      (β ⟨(w, a), ha⟩ ↔ β ⟨(w, b), hb⟩) := by
    intro w a b ha hb hab hza hzb
    have hna : a ∈ Z.toSubgraph.spanningCoe.neighborSet w := by
      show Z.toSubgraph.Adj w a
      rw [← SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Walk.mem_edges_toSubgraph]; exact hza
    have hnb : b ∈ Z.toSubgraph.spanningCoe.neighborSet w := by
      show Z.toSubgraph.Adj w b
      rw [← SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Walk.mem_edges_toSubgraph]; exact hzb
    have h2 := hcyc ⟨a, hna⟩
    obtain ⟨p, q, hpq, hset⟩ := Set.ncard_eq_two.1 h2
    have hsub2 : ∀ c ∈ Z.toSubgraph.spanningCoe.neighborSet w, c = a ∨ c = b := by
      intro c hc
      rw [hset] at hc hna hnb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hna hnb
      rcases hna with rfl | rfl <;> rcases hnb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        first | exact absurd rfl hab | (left; rfl) | (right; rfl)
    -- the darts at `w` in `β` are among the two
    let da : G.Dart := ⟨(w, a), ha⟩
    let db : G.Dart := ⟨(w, b), hb⟩
    have hS : (univ.filter fun y : G.Dart => y.fst = w ∧ β y) ⊆ {da, db} := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      have hy' : y.snd ∈ Z.toSubgraph.spanningCoe.neighborSet w := by
        show Z.toSubgraph.Adj w y.snd
        rw [← hy.1, ← SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Walk.mem_edges_toSubgraph]
        exact hsub y hy.2
      rcases hsub2 _ hy' with h | h
      · simp only [mem_insert, mem_singleton]; left
        exact dart_ext' (Prod.ext hy.1 h)
      · simp only [mem_insert, mem_singleton]; right
        exact dart_ext' (Prod.ext hy.1 h)
    have hdab : da ≠ db := fun h => hab (congrArg (fun z : G.Dart => z.snd) h)
    have hev := heven w
    by_contra hne
    -- exactly one of the two is in `β`: the count is one
    have hone : (univ.filter fun y : G.Dart => y.fst = w ∧ β y).card = 1 := by
      by_cases h1 : β da
      · have h2 : ¬ β db := fun h2 => hne ⟨fun _ => h2, fun _ => h1⟩
        rw [Finset.card_eq_one]
        refine ⟨da, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [da, h1], fun y hy => ?_⟩⟩
        rcases mem_insert.1 (hS hy) with h | h
        · exact h
        · rw [mem_singleton] at h; subst h; simp at hy; exact absurd hy.2 h2
      · have h2 : β db := by by_contra h2; exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        rw [Finset.card_eq_one]
        refine ⟨db, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [db, h2], fun y hy => ?_⟩⟩
        rcases mem_insert.1 (hS hy) with h | h
        · subst h; simp at hy; exact absurd hy.2 h1
        · exact mem_singleton.1 h
    rw [hone] at hev
    exact absurd hev (by decide)
  -- along the darts of `Z`, `β` is constant
  have hedges : Z.edges = Z.darts.map SimpleGraph.Dart.edge := rfl
  have hc1 := Z.isChain_dartAdj_darts
  have hc2 : List.IsChain (fun d d' : G.Dart => d.edge ≠ d'.edge) Z.darts := by
    have := hZ.edges_nodup
    rw [hedges, List.nodup_iff_pairwise_ne, List.pairwise_map] at this
    exact this.isChain
  have hconst := chain_iff (P := β) Z.darts (fun d hd d' hd' (h1 : G.DartAdj d d') h2 => by
    -- at the vertex `d.snd = d'.fst`
    have hw : d.snd = d'.fst := h1
    have e1 : (⟨(d'.fst, d.fst), by rw [← hw]; exact d.adj.symm⟩ : G.Dart) = d.symm :=
      dart_ext' (Prod.ext hw.symm rfl)
    have hne' : d.fst ≠ d'.snd := by
      intro h; apply h2
      rw [SimpleGraph.Dart.edge, SimpleGraph.Dart.edge, Sym2.mk_eq_mk_iff]
      right; exact Prod.ext h hw
    have hz1 : s(d'.fst, d.fst) ∈ Z.edges := by
      rw [← hw, Sym2.eq_swap, hedges]; exact List.mem_map_of_mem (f := SimpleGraph.Dart.edge) hd
    have hz2 : s(d'.fst, d'.snd) ∈ Z.edges := by
      rw [hedges]; exact List.mem_map_of_mem (f := SimpleGraph.Dart.edge) hd'
    have := local_eq d'.fst d.fst d'.snd (by rw [← hw]; exact d.adj.symm) d'.adj hne' hz1 hz2
    rw [e1, hsymm] at this
    exact this) hc1 hc2
  -- conclusion
  by_cases hex : ∃ x, β x
  · right
    obtain ⟨x, hx⟩ := hex
    intro y hy
    obtain ⟨d, hd, hde⟩ := List.mem_map.1 (hedges ▸ hsub x hx)
    obtain ⟨d', hd', hde'⟩ := List.mem_map.1 (hedges ▸ hy)
    have hbd : β d := by
      rcases SimpleGraph.dart_edge_eq_iff d x |>.1 hde with rfl | rfl
      · exact hx
      · rwa [hsymm]
    have hbd' := (hconst d hd d' hd').1 hbd
    rcases SimpleGraph.dart_edge_eq_iff d' y |>.1 hde' with rfl | rfl
    · exact hbd'
    · rwa [hsymm] at hbd'
  · left; push Not at hex; exact hex

/-! ### The cochain of a cycle -/

theorem walkCochain_cycle {u : V} {Z : G.Walk u u} (hZ : Z.IsCycle) (x : G.Dart) :
    (x.edge ∈ Z.edges → walkCochain Z x = 1 ∨ walkCochain Z x = -1) ∧
      (x.edge ∉ Z.edges → walkCochain Z x = 0) := by
  classical
  have hedges : Z.edges = Z.darts.map SimpleGraph.Dart.edge := rfl
  have hnd := hZ.edges_nodup
  rw [hedges] at hnd
  have hdn : Z.darts.Nodup := List.Nodup.of_map _ hnd
  have hinj := List.inj_on_of_nodup_map hnd
  have c1 : Z.darts.count x ≤ 1 := List.nodup_iff_count_le_one.1 hdn x
  have c2 : Z.darts.count x.symm ≤ 1 := List.nodup_iff_count_le_one.1 hdn x.symm
  have hboth : ¬ (x ∈ Z.darts ∧ x.symm ∈ Z.darts) := by
    rintro ⟨h1, h2⟩
    have := hinj h1 h2 (SimpleGraph.Dart.edge_symm x).symm
    exact x.symm_ne this.symm
  constructor
  · intro hx
    rw [hedges] at hx
    obtain ⟨d, hd, hde⟩ := List.mem_map.1 hx
    rcases (SimpleGraph.dart_edge_eq_iff d x).1 hde with rfl | rfl
    · have h1 : Z.darts.count d = 1 := by
        have := List.count_pos_iff.2 hd; omega
      have h2 : Z.darts.count d.symm = 0 := List.count_eq_zero.2 fun h => hboth ⟨hd, h⟩
      left; simp [walkCochain, h1, h2]
    · have h1 : Z.darts.count x = 0 := List.count_eq_zero.2 fun h => hboth ⟨h, hd⟩
      have h2 : Z.darts.count x.symm = 1 := by
        have := List.count_pos_iff.2 hd; omega
      right; simp [walkCochain, h1, h2]
  · intro hx
    have h1 : Z.darts.count x = 0 := List.count_eq_zero.2 fun h => hx (by
      rw [hedges]; exact List.mem_map_of_mem (f := SimpleGraph.Dart.edge) h)
    have h2 : Z.darts.count x.symm = 0 := List.count_eq_zero.2 fun h => hx (by
      rw [hedges, ← SimpleGraph.Dart.edge_symm]; exact List.mem_map_of_mem (f := SimpleGraph.Dart.edge) h)
    simp [walkCochain, h1, h2]

/-! ### Two sides of a cycle -/

/-- Steps that avoid a cycle can be reversed. -/
theorem avoidStep_rev {u : V} {Z : G.Walk u u} {a b : G.Dart} (h : X.AvoidStep Z a b) :
    Relation.ReflTransGen (X.AvoidStep Z) b a := by
  rcases h with rfl | ⟨rfl, hoff⟩
  · -- from `next a` back to `a` by `next`
    have hpow : ∀ (n : ℕ) (x : G.Dart), Relation.ReflTransGen (X.AvoidStep Z) x ((X.next ^ n) x) := by
      intro n x
      induction n with
      | zero => exact .refl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.tail (Or.inl rfl)
    have hsc : X.next.SameCycle (X.next a) a := ⟨-1, by simp⟩
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have := hpow n (X.next a)
    rwa [hn] at this
  · refine Relation.ReflTransGen.single (Or.inr ⟨(SimpleGraph.Dart.symm_symm a).symm, ?_⟩)
    rwa [SimpleGraph.Dart.edge_symm]

theorem reach_symm {u : V} {Z : G.Walk u u} {a b : G.Dart}
    (h : Relation.ReflTransGen (X.AvoidStep Z) a b) : Relation.ReflTransGen (X.AvoidStep Z) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact (X.avoidStep_rev hst).trans ih

theorem reach_next {u : V} {Z : G.Walk u u} (a x : G.Dart) :
    Relation.ReflTransGen (X.AvoidStep Z) (X.next x) a ↔
      Relation.ReflTransGen (X.AvoidStep Z) x a := by
  constructor
  · intro h; exact Relation.ReflTransGen.head (Or.inl rfl) h
  · intro h; exact (X.avoidStep_rev (Or.inl rfl : X.AvoidStep Z x (X.next x))).trans h

/-- The darts joined to `a` avoiding `Z` form a set of faces whose boundary is all of `Z`, or is
empty. -/
theorem reach_cut {u : V} {Z : G.Walk u u} (hZ : Z.IsCycle) (a : G.Dart) :
    (∀ x, (Relation.ReflTransGen (X.AvoidStep Z) x a ↔
        Relation.ReflTransGen (X.AvoidStep Z) x.symm a)) ∨
      (∀ x, x.edge ∈ Z.edges → ¬ (Relation.ReflTransGen (X.AvoidStep Z) x a ↔
        Relation.ReflTransGen (X.AvoidStep Z) x.symm a)) := by
  classical
  set R : G.Dart → Prop := fun x => Relation.ReflTransGen (X.AvoidStep Z) x a
  have hoff : ∀ x, x.edge ∉ Z.edges → (R x ↔ R x.symm) := by
    intro x hx
    constructor
    · intro h
      exact (X.avoidStep_rev (Or.inr ⟨rfl, hx⟩ : X.AvoidStep Z x x.symm)).trans h
    · intro h; exact Relation.ReflTransGen.head (Or.inr ⟨rfl, hx⟩) h
  have := cycle_cut hZ (fun x => ¬ (R x ↔ R x.symm))
    (fun x => by simp only [SimpleGraph.Dart.symm_symm]; tauto)
    (fun x hx => by by_contra h; exact hx (hoff x h))
    (fun v => X.boundary_even R (X.reach_next a) v)
  rcases this with h | h
  · left; intro x; have := h x; tauto
  · right; exact h

/-- A set of darts closed under `next` and under crossing every bond is everything. -/
theorem const_of_closed (s : G.Dart → Prop) (hnext : ∀ x, s (X.next x) ↔ s x)
    (hsymm : ∀ x, s x.symm ↔ s x) (a b : G.Dart) : s a ↔ s b := by
  have hrot : ∀ x, s (X.rot x) ↔ s x := by
    intro x
    have := hnext x.symm
    rw [X.toHexSystem.next_eq, SimpleGraph.Dart.symm_symm] at this
    rw [this, hsymm]
  have := X.cmap_connected a b
  induction this with
  | refl => rfl
  | tail _ hst ih =>
    rcases hst with e | e
    · rw [e, X.toHexSystem.cmap_rot, hrot]; exact ih
    · rw [e, X.toHexSystem.cmap_rev, hsymm]; exact ih

/-- The cut of the darts joined to `a` is the whole cycle, unless every dart is joined to `a`. -/
theorem reach_cut_all {u : V} {Z : G.Walk u u} (hZ : Z.IsCycle) {a b : G.Dart}
    (hab : ¬ Relation.ReflTransGen (X.AvoidStep Z) b a) :
    ∀ x, x.edge ∈ Z.edges → ¬ (Relation.ReflTransGen (X.AvoidStep Z) x a ↔
      Relation.ReflTransGen (X.AvoidStep Z) x.symm a) := by
  rcases X.reach_cut hZ a with hall | h
  · exfalso
    have := X.const_of_closed (fun x => Relation.ReflTransGen (X.AvoidStep Z) x a)
      (X.reach_next a) (fun x => (hall x).symm) a b
    exact hab (this.1 Relation.ReflTransGen.refl)
  · exact h

/-- **Two sides.** If a cycle `Z` encloses a defect `D`, the height of the cochain of `Z` on `D`
differs by one from its height on the outer face. -/
theorem height_of_encloses {u : V} {Z : G.Walk u u} (hZ : Z.IsCycle) {D : Finset G.Dart}
    (henc : X.Encloses Z D) {h : X.cmap.faces → ℚ}
    (hh : X.cmap.cob h = walkCochain Z) {d e : G.Dart} (hd : d ∈ D) (he : e ∈ X.outer) :
    h ⟨X.cmap.face d, X.cmap.face_mem d⟩ - h ⟨X.cmap.face e, X.cmap.face_mem e⟩ = 1 ∨
      h ⟨X.cmap.face d, X.cmap.face_mem d⟩ - h ⟨X.cmap.face e, X.cmap.face_mem e⟩ = -1 := by
  classical
  set H : G.Dart → ℚ := fun x => h ⟨X.cmap.face x, X.cmap.face_mem x⟩
  have hHx : ∀ x, H x - H x.symm = walkCochain Z x := fun x => by
    rw [← hh, CMap.cob_apply, X.toHexSystem.cmap_rev]
  -- `H` is constant along steps avoiding `Z`
  have hinv : ∀ a b, X.AvoidStep Z a b → H b = H a := by
    intro a b hab
    rcases hab with rfl | ⟨rfl, hoff⟩
    · exact congrArg h (Subtype.ext (X.cmap.face_faceNext a))
    · have := hHx a
      rw [(walkCochain_cycle hZ a).2 hoff] at this
      linarith
  have hconst : ∀ a b, Relation.ReflTransGen (X.AvoidStep Z) a b → H a = H b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hst ih => exact ih.trans (hinv _ _ hst).symm
  have hde : ¬ Relation.ReflTransGen (X.AvoidStep Z) d e := henc d hd e he
  have hed : ¬ Relation.ReflTransGen (X.AvoidStep Z) e d := fun h' => hde (X.reach_symm h')
  have hR := X.reach_cut_all hZ hde
  have hQ := X.reach_cut_all hZ hed
  -- a bond of the cycle
  obtain ⟨z, hz⟩ : ∃ z, z ∈ Z.darts := by
    cases hZc : Z with
    | nil => exact absurd hZc (by intro h'; exact hZ.not_nil (by rw [h']; exact SimpleGraph.Walk.Nil.nil))
    | cons h' p => exact ⟨⟨(u, _), h'⟩, by simp⟩
  have hze : z.edge ∈ Z.edges := List.mem_map_of_mem (f := SimpleGraph.Dart.edge) hz
  have hRz := hR z hze
  have hQz := hQ z hze
  have hdisj : ∀ x, ¬ (Relation.ReflTransGen (X.AvoidStep Z) x e ∧
      Relation.ReflTransGen (X.AvoidStep Z) x d) := fun x ⟨h1, h2⟩ =>
    hde ((X.reach_symm h2).trans h1)
  have hcz := (walkCochain_cycle hZ z).1 hze
  have hHz := hHx z
  by_cases hz1 : Relation.ReflTransGen (X.AvoidStep Z) z e
  · have hz2 : ¬ Relation.ReflTransGen (X.AvoidStep Z) z.symm e := fun h' => hRz ⟨fun _ => h', fun _ => hz1⟩
    have hz3 : ¬ Relation.ReflTransGen (X.AvoidStep Z) z d := fun h' => hdisj z ⟨hz1, h'⟩
    have hz4 : Relation.ReflTransGen (X.AvoidStep Z) z.symm d := by
      by_contra h'; exact hQz ⟨fun h'' => absurd h'' hz3, fun h'' => absurd h'' h'⟩
    have a1 := hconst _ _ hz1
    have a2 := hconst _ _ hz4
    rcases hcz with c | c <;> rw [c] at hHz
    · right; show H d - H e = -1; linarith
    · left; show H d - H e = 1; linarith
  · have hz2 : Relation.ReflTransGen (X.AvoidStep Z) z.symm e := by
      by_contra h'; exact hRz ⟨fun h'' => absurd h'' hz1, fun h'' => absurd h'' h'⟩
    have hz3 : Relation.ReflTransGen (X.AvoidStep Z) z d := by
      by_contra h'
      have hz4 : ¬ Relation.ReflTransGen (X.AvoidStep Z) z.symm d := fun h'' =>
        hdisj _ ⟨hz2, h''⟩
      exact hQz ⟨fun h'' => absurd h'' h', fun h'' => absurd h'' hz4⟩
    have a1 := hconst _ _ hz2
    have a2 := hconst _ _ hz3
    rcases hcz with c | c <;> rw [c] at hHz
    · left; show H d - H e = 1; linarith
    · right; show H d - H e = -1; linarith

/-! ### Rays and crossings -/

/-- A dual path from the face `f` to the face `g`: a list of darts, each on the face where the
previous one led, crossing to the face on the other side of its bond. -/
def DualPath : Finset G.Dart → List G.Dart → Finset G.Dart → Prop
  | f, [], g => f = g
  | f, x :: L, g => faceOf X.rot x = f ∧ DualPath (faceOf X.rot x.symm) L g

/-- The number of darts of `L` whose bond is double in `N`. -/
noncomputable def crossings (N : G.Subgraph) (L : List G.Dart) : ℕ := by
  classical exact L.countP fun x => N.Adj x.fst x.snd

/-- Heights telescope along a dual path. -/
theorem sum_cob_dualPath (h : X.cmap.faces → ℚ) :
    ∀ (L : List G.Dart) (x₀ y₀ : G.Dart), X.DualPath (faceOf X.rot x₀) L (faceOf X.rot y₀) →
      (L.map (X.cmap.cob h)).sum =
        h ⟨X.cmap.face x₀, X.cmap.face_mem x₀⟩ - h ⟨X.cmap.face y₀, X.cmap.face_mem y₀⟩ := by
  intro L
  induction L with
  | nil =>
    intro x₀ y₀ hp
    have : X.cmap.face x₀ = X.cmap.face y₀ := by
      rw [X.toHexSystem.cmap_face, X.toHexSystem.cmap_face]; exact hp
    simp only [List.map_nil, List.sum_nil]
    rw [show (⟨X.cmap.face x₀, X.cmap.face_mem x₀⟩ : X.cmap.faces) =
      ⟨X.cmap.face y₀, X.cmap.face_mem y₀⟩ from Subtype.ext this, sub_self]
  | cons x L ih =>
    intro x₀ y₀ hp
    obtain ⟨h1, h2⟩ := hp
    have := ih x.symm y₀ h2
    simp only [List.map_cons, List.sum_cons, this, CMap.cob_apply, X.toHexSystem.cmap_rev]
    have e : X.cmap.face x = X.cmap.face x₀ := by
      rw [X.toHexSystem.cmap_face, X.toHexSystem.cmap_face]; exact h1
    rw [show (⟨X.cmap.face x, X.cmap.face_mem x⟩ : X.cmap.faces) =
      ⟨X.cmap.face x₀, X.cmap.face_mem x₀⟩ from Subtype.ext e]
    ring

/-- The sum of the cochain of a cycle along a list of darts has the parity of the number of its
bonds on the cycle. -/
theorem sum_walkCochain_parity {u : V} {Z : G.Walk u u} (hZ : Z.IsCycle) (L : List G.Dart) :
    ∃ k : ℤ, (L.map (walkCochain Z)).sum = (L.countP fun x => decide (x.edge ∈ Z.edges) : ℤ) - 2 * k := by
  classical
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons x L ih =>
    obtain ⟨k, hk⟩ := ih
    simp only [List.map_cons, List.sum_cons, List.countP_cons, hk]
    by_cases hx : x.edge ∈ Z.edges
    · rcases (walkCochain_cycle hZ x).1 hx with c | c
      · exact ⟨k, by rw [c]; simp [hx]; ring⟩
      · exact ⟨k + 1, by rw [c]; simp [hx]; ring⟩
    · exact ⟨k, by rw [(walkCochain_cycle hZ x).2 hx]; simp [hx]⟩

/-- **A cycle enclosing a defect is crossed an odd number of times by its ray.** -/
theorem odd_crossings_of_encloses {u : V} {Z : G.Walk u u} (hZ : Z.IsCycle) {D : Finset G.Dart}
    (hD : D ∈ X.defects) (henc : X.Encloses Z D) {L : List G.Dart}
    (hL : X.DualPath D L X.outer) : Odd (L.countP fun x => decide (x.edge ∈ Z.edges)) := by
  classical
  obtain ⟨h, hh⟩ := X.exact (walkCochain_isClosed X.toHexSystem Z rfl)
  obtain ⟨d, hd⟩ := X.face_nonempty hD
  obtain ⟨e, he⟩ := X.outer_nonempty
  have hDf : D ∈ faces X.rot := mem_of_mem_erase (X.defects_subset hD)
  have hfd : faceOf X.rot d = D := X.faceOf_eq_of_mem_faces hDf hd
  have hfe : faceOf X.rot e = X.outer := X.faceOf_eq_of_mem_faces X.outer_mem he
  have hsum := X.sum_cob_dualPath h L d e (by rw [hfd, hfe]; exact hL)
  rw [hh] at hsum
  obtain ⟨k, hk⟩ := sum_walkCochain_parity hZ L
  have h2 := X.height_of_encloses hZ henc hh hd he
  rw [hk] at hsum
  rw [Nat.odd_iff]
  rcases h2 with h2 | h2 <;> rw [h2] at hsum
  · have : ((L.countP fun x => decide (x.edge ∈ Z.edges) : ℕ) : ℤ) - 2 * k = 1 := by
      exact_mod_cast hsum
    omega
  · have : ((L.countP fun x => decide (x.edge ∈ Z.edges) : ℕ) : ℤ) - 2 * k = -1 := by
      exact_mod_cast hsum
    omega

open scoped symmDiff in
open Classical in
/-- The crossings of two matchings differ in parity by the crossings of their symmetric
difference. -/
theorem crossings_add (N N' : G.Subgraph) (L : List G.Dart) :
    ∃ k : ℕ, crossings N L + crossings N' L =
      (L.countP fun x => decide ((N.spanningCoe ∆ N'.spanningCoe).Adj x.fst x.snd)) + 2 * k := by
  classical
  induction L with
  | nil => exact ⟨0, by simp [crossings]⟩
  | cons x L ih =>
    obtain ⟨k, hk⟩ := ih
    simp only [crossings, List.countP_cons] at hk ⊢
    rw [diff_adj] at *
    by_cases h1 : N.Adj x.fst x.snd <;> by_cases h2 : N'.Adj x.fst x.snd
    · exact ⟨k + 1, by simp [h1, h2]; omega⟩
    · exact ⟨k, by simp [h1, h2]; omega⟩
    · exact ⟨k, by simp [h1, h2]; omega⟩
    · exact ⟨k, by simp [h1, h2]; omega⟩

open scoped symmDiff in
/-- **A circuit enclosing a defect changes the parity.** If a conjugated circuit `Z` of `M`
encloses the defect `D`, flipping `M` along `Z` gives a Kekulé structure crossing the ray of `D`
with the other parity. -/
theorem parity_change {M : G.Subgraph} (hM : M.IsPerfectMatching) {u : V} {Z : G.Walk u u}
    (hZ : ConjugatedCircuit M Z) {D : Finset G.Dart} (hD : D ∈ X.defects)
    (henc : X.Encloses Z D) {L : List G.Dart} (hL : X.DualPath D L X.outer) :
    ∃ M' : G.Subgraph, M'.IsPerfectMatching ∧ crossings M L % 2 ≠ crossings M' L % 2 := by
  classical
  set W := M.spanningCoe ∆ Z.toSubgraph.spanningCoe
  have hP := SimpleGraph.Subgraph.IsPerfectMatching.symmDiff_of_isAlternating hM hZ.2
    hZ.1.isCycles_spanningCoe_toSubgraph
  have hWadj : ∀ a b, W.Adj a b ↔ (M.Adj a b ∧ ¬ Z.toSubgraph.spanningCoe.Adj a b) ∨
      (Z.toSubgraph.spanningCoe.Adj a b ∧ ¬ M.Adj a b) := by
    intro a b; simp [W, symmDiff_def]
  let M' : G.Subgraph :=
    { verts := Set.univ
      Adj := W.Adj
      adj_sub := fun {a b} h => by
        rcases (hWadj a b).1 h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact M.adj_sub h1
        · exact Z.toSubgraph.adj_sub h1
      edge_vert := fun _ => Set.mem_univ _
      symm := W.symm }
  have hM' : M'.IsPerfectMatching := by
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨w, hw, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hP v
    exact ⟨w, hw, fun y hy => hu y hy⟩
  refine ⟨M', hM', fun heq => ?_⟩
  obtain ⟨k, hk⟩ := crossings_add M M' L
  have hodd := X.odd_crossings_of_encloses hZ.1 hD henc hL
  -- the bonds where `M` and `M'` differ are the bonds of `Z`
  have hsame : (L.countP fun x => decide ((M.spanningCoe ∆ M'.spanningCoe).Adj x.fst x.snd)) =
      L.countP fun x => decide (x.edge ∈ Z.edges) := by
    apply List.countP_congr
    intro x _
    simp only [decide_eq_true_eq]
    rw [diff_adj, show x.edge = s(x.fst, x.snd) from rfl, ← walk_adj_iff_mem_edges Z]
    have : M'.Adj x.fst x.snd ↔ W.Adj x.fst x.snd := Iff.rfl
    rw [this, hWadj]
    simp only [SimpleGraph.Subgraph.spanningCoe_adj]
    tauto
  rw [hsame] at hk
  rw [Nat.odd_iff] at hodd
  omega


open Classical in
/-- Counting by fibres. -/
theorem countP_fiber {α β : Type*} [Fintype β] (p : α → Prop) (f : α → β) (L : List α) :
    (L.countP fun x => decide (p x)) =
      ∑ c : β, L.countP fun x => decide (p x ∧ f x = c) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons, ih, Finset.sum_add_distrib]
    congr 1
    by_cases ha : p a
    · simp [ha]
    · simp [ha]

open scoped symmDiff in
/-- **A parity difference gives an enclosing circuit.** If two Kekulé structures cross the ray of
the defect `D` with different parities, some cycle of their symmetric difference, a conjugated
circuit of the first, encloses `D`. -/
theorem encloses_of_parity {N N' : G.Subgraph} (hN : N.IsPerfectMatching)
    (hN' : N'.IsPerfectMatching) {D : Finset G.Dart} (hD : D ∈ X.defects) {L : List G.Dart}
    (hL : X.DualPath D L X.outer) (hpar : crossings N L % 2 ≠ crossings N' L % 2) :
    ∃ (u : V) (Z : G.Walk u u), ConjugatedCircuit N Z ∧ X.Encloses Z D := by
  classical
  set W := N.spanningCoe ∆ N'.spanningCoe with hW
  have hcyc : W.IsCycles := hN.symmDiff_isCycles hN'
  have hWG : W ≤ G := diff_le N N'
  obtain ⟨k, hk⟩ := crossings_add N N' L
  have hk' : crossings N L + crossings N' L =
      (L.countP fun x => decide (W.Adj x.fst x.snd)) + 2 * k := hk
  have hodd : Odd (L.countP fun x => decide (W.Adj x.fst x.snd)) := by
    rw [Nat.odd_iff]; omega
  let comp : G.Dart → W.ConnectedComponent := fun x => W.connectedComponentMk x.fst
  rw [countP_fiber (fun x : G.Dart => W.Adj x.fst x.snd) comp L] at hodd
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (univ : Finset W.ConnectedComponent),
      Odd (L.countP fun x => decide (W.Adj x.fst x.snd ∧ comp x = c)) := by
    by_contra hall
    push Not at hall
    have : Even (∑ c : W.ConnectedComponent,
        L.countP fun x => decide (W.Adj x.fst x.snd ∧ comp x = c)) :=
      Finset.even_sum _ fun c _ => Nat.not_odd_iff_even.1 (hall c (mem_univ c))
    exact (Nat.not_even_iff_odd.2 hodd) this
  -- a bond of the component on the ray
  obtain ⟨x, -, hx⟩ : ∃ x ∈ L, W.Adj x.fst x.snd ∧ comp x = c := by
    have hpos : 0 < L.countP fun x => decide (W.Adj x.fst x.snd ∧ comp x = c) := hc.pos
    obtain ⟨x, hxL, hx⟩ := List.countP_pos_iff.1 hpos
    exact ⟨x, hxL, by simpa using hx⟩
  have hv : x.fst ∈ c.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hx.2
  obtain ⟨p, hp, hverts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv ⟨x.snd, hx.1⟩
  let Z : G.Walk x.fst x.fst := p.mapLe hWG
  have hZc : Z.IsCycle := hp.mapLe hWG
  -- the bonds of `Z` are the bonds of the component
  have hon : ∀ y : G.Dart, (W.Adj y.fst y.snd ∧ comp y = c) ↔ y.edge ∈ Z.edges := by
    intro y
    constructor
    · rintro ⟨hy, hyc⟩
      have hyv : y.fst ∈ p.toSubgraph.verts := by
        rw [hverts, SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hyc
      have := (hp.adj_toSubgraph_iff_of_isCycles hcyc hyv y.snd).2 hy
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges, ← SimpleGraph.Walk.mem_edges_toSubgraph]
      exact this
    · intro hy
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges, ← SimpleGraph.Walk.mem_edges_toSubgraph] at hy
      have hadj : p.toSubgraph.Adj y.fst y.snd := hy
      refine ⟨p.toSubgraph.adj_sub hadj, ?_⟩
      have hyv : y.fst ∈ p.toSubgraph.verts := p.toSubgraph.edge_vert hadj
      rw [hverts, SimpleGraph.ConnectedComponent.mem_supp_iff] at hyv
      exact hyv
  have hcount : (L.countP fun y => decide (y.edge ∈ Z.edges)) =
      L.countP fun y => decide (W.Adj y.fst y.snd ∧ comp y = c) := by
    apply List.countP_congr
    intro y _
    simp only [decide_eq_true_eq]
    exact (hon y).symm
  -- `Z` is a conjugated circuit of `N`
  have hZ : ConjugatedCircuit N Z := by
    refine ⟨hZc, ?_⟩
    intro a b b' hbb' hab hab'
    have hab1 : W.Adj a b := by
      have : (p.mapLe hWG).toSubgraph.Adj a b := hab
      rw [SimpleGraph.Walk.adj_toSubgraph_mapLe] at this
      exact p.toSubgraph.adj_sub this
    have hab2 : W.Adj a b' := by
      have : (p.mapLe hWG).toSubgraph.Adj a b' := hab'
      rw [SimpleGraph.Walk.adj_toSubgraph_mapLe] at this
      exact p.toSubgraph.adj_sub this
    rw [diff_adj] at hab1 hab2
    have u1 : ∀ {K : G.Subgraph}, K.IsPerfectMatching → K.Adj a b → K.Adj a b' → False := by
      intro K hK h1 h2
      obtain ⟨w, -, hw⟩ := hK.1 (hK.2 a)
      exact hbb' ((hw b h1).trans (hw b' h2).symm)
    show N.Adj a b ↔ ¬ N.Adj a b'
    constructor
    · intro h1 h2; exact u1 hN h1 h2
    · intro h2
      by_contra h1
      have m1 : N'.Adj a b := by tauto
      have m2 : N'.Adj a b' := by tauto
      exact u1 hN' m1 m2
  refine ⟨x.fst, Z, hZ, fun d hd e he hpath => ?_⟩
  -- the height of `Z` is constant off `Z`, so it is the same on `D` and on the outer face
  obtain ⟨h, hh⟩ := X.exact (walkCochain_isClosed X.toHexSystem Z rfl)
  set H : G.Dart → ℚ := fun y => h ⟨X.cmap.face y, X.cmap.face_mem y⟩
  have hHx : ∀ y, H y - H y.symm = walkCochain Z y := fun y => by
    rw [← hh, CMap.cob_apply, X.toHexSystem.cmap_rev]
  have hinv : ∀ a b, X.AvoidStep Z a b → H b = H a := by
    intro a b hab
    rcases hab with rfl | ⟨rfl, hoff⟩
    · exact congrArg h (Subtype.ext (X.cmap.face_faceNext a))
    · have := hHx a
      rw [(walkCochain_cycle hZc a).2 hoff] at this
      linarith
  have hconst : ∀ a b, Relation.ReflTransGen (X.AvoidStep Z) a b → H a = H b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hst ih => exact ih.trans (hinv _ _ hst).symm
  have hde := hconst d e hpath
  have hDf : D ∈ faces X.rot := mem_of_mem_erase (X.defects_subset hD)
  have hfd : faceOf X.rot d = D := X.faceOf_eq_of_mem_faces hDf hd
  have hfe : faceOf X.rot e = X.outer := X.faceOf_eq_of_mem_faces X.outer_mem he
  have hsum := X.sum_cob_dualPath h L d e (by rw [hfd, hfe]; exact hL)
  rw [hh] at hsum
  obtain ⟨k', hk'⟩ := sum_walkCochain_parity hZc L
  have h0 : H d - H e = 0 := by rw [hde, sub_self]
  rw [hk'] at hsum
  have : ((L.countP fun y => decide (y.edge ∈ Z.edges) : ℕ) : ℤ) - 2 * k' = 0 := by
    have := hsum.trans h0; exact_mod_cast this
  rw [hcount] at this
  rw [Nat.odd_iff] at hc
  omega

/-- **The parity test.** With a ray `P D` from every
defect `D` to the outer face, `Skeleton.Unenclosed` holds iff, for every defect, all Kekulé
structures cross its ray with the same parity. -/
theorem unenclosed_iff_parity (P : Finset G.Dart → List G.Dart)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) :
    X.Unenclosed ↔ ∀ D ∈ X.defects, ∀ N N' : G.Subgraph, N.IsPerfectMatching →
      N'.IsPerfectMatching → crossings N (P D) % 2 = crossings N' (P D) % 2 := by
  constructor
  · intro hU D hD N N' hN hN'
    by_contra hpar
    obtain ⟨u, Z, hZ, henc⟩ := X.encloses_of_parity hN hN' hD (hP D hD) hpar
    exact X.not_encloses hU hN hZ hD henc
  · intro hpar
    rw [X.unenclosed_iff']
    intro M hM u Z hZ D hD henc
    obtain ⟨M', hM', hne⟩ := X.parity_change hM hZ hD henc (hP D hD)
    exact hne (hpar D hD M M' hM hM')

/-- With one Kekulé structure `M₀` fixed, it suffices to compare with it. -/
theorem unenclosed_iff_parity_fixed (P : Finset G.Dart → List G.Dart)
    (hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer) {M₀ : G.Subgraph}
    (hM₀ : M₀.IsPerfectMatching) :
    X.Unenclosed ↔ ∀ D ∈ X.defects, ∀ N : G.Subgraph, N.IsPerfectMatching →
      crossings N (P D) % 2 = crossings M₀ (P D) % 2 := by
  rw [X.unenclosed_iff_parity P hP]
  constructor
  · intro h D hD N hN; exact h D hD N M₀ hN hM₀
  · intro h D hD N N' hN hN'; rw [h D hD N hN, h D hD N' hN']


theorem dualPath_append {f g : Finset G.Dart} {x : G.Dart} :
    ∀ L : List G.Dart, X.DualPath f L g → faceOf X.rot x = g →
      X.DualPath f (L ++ [x]) (faceOf X.rot x.symm) := by
  intro L
  induction L generalizing f with
  | nil => intro h hx; subst h; exact ⟨hx, rfl⟩
  | cons y L ih => intro h hx; exact ⟨h.1, ih h.2 hx⟩

/-- **Rays exist**: every face is joined to every other face by a dual path. -/
theorem exists_dualPath (a b : G.Dart) : ∃ L, X.DualPath (faceOf X.rot a) L (faceOf X.rot b) := by
  have := X.cmap_connected a b
  induction this with
  | refl => exact ⟨[], rfl⟩
  | @tail b c _ hst ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L ++ [b], ?_⟩
    have := X.dualPath_append L hL rfl
    rcases hst with e | e
    · rw [e, X.toHexSystem.cmap_rot, X.faceOf_rot_eq]; exact this
    · rw [e, X.toHexSystem.cmap_rev]; exact this

theorem exists_ray {D : Finset G.Dart} (hD : D ∈ X.defects) : ∃ L, X.DualPath D L X.outer := by
  obtain ⟨d, hd⟩ := X.face_nonempty hD
  obtain ⟨e, he⟩ := X.outer_nonempty
  obtain ⟨L, hL⟩ := X.exists_dualPath d e
  have hDf : D ∈ faces X.rot := mem_of_mem_erase (X.defects_subset hD)
  rw [X.faceOf_eq_of_mem_faces hDf hd, X.faceOf_eq_of_mem_faces X.outer_mem he] at hL
  exact ⟨L, hL⟩

end Skeleton

end ClarFries
