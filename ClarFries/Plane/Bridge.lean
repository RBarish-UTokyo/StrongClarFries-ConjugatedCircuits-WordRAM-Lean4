module

public import ClarFries.Plane.Proper

/-!
# The hypothesis without circuits

`Skeleton.Unenclosed` is stated through pairs of Kekulé structures. It is equivalent to: no
conjugated circuit of a Kekulé structure encloses a defect (`Skeleton.unenclosed_iff'`).

* If a conjugated circuit `Z` of `M` encloses a defect `D`, flipping `M` along `Z` gives a Kekulé
  structure `M'` (Mathlib's `symmDiff_of_isAlternating`) that differs from `M` exactly on `Z`, and
  `Unenclosed` for `M, M'` would join `D` to the outer face across no bond of `Z`.
* If `Unenclosed` fails for `M, M'` at a defect `D`, the indicator `g` of the faces cut off from the
  outer face has a coboundary supported on the bonds of `M ∆ M'`, a disjoint union of cycles
  (`symmDiff_isCycles`). Split it by connected components of `M ∆ M'`: each part is closed, hence
  the coboundary of some `H c` (`Skeleton.exact`), and `g - Σ_c H c` is constant. As `g` separates
  `D` from the outer face, some `H c` does; then the cycle of that component (Mathlib's
  `exists_cycle_toSubgraph_verts_eq_connectedComponentSupp`), which is a conjugated circuit of `M`,
  encloses `D`, because `H c` is constant across every bond off the cycle.

No Jordan curve theorem is used; exactness of the sphere does that work.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem
open scoped symmDiff

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem diff_adj (M M' : G.Subgraph) (a b : V) :
    (M.spanningCoe ∆ M'.spanningCoe).Adj a b ↔
      (M.Adj a b ∧ ¬ M'.Adj a b) ∨ (M'.Adj a b ∧ ¬ M.Adj a b) := by
  simp [symmDiff_def]

theorem diff_le (M M' : G.Subgraph) : M.spanningCoe ∆ M'.spanningCoe ≤ G := by
  intro a b h
  rcases (diff_adj M M' a b).1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact M.adj_sub h1
  · exact M'.adj_sub h1

theorem walk_adj_iff_mem_edges {u : V} (Z : G.Walk u u) (a b : V) :
    Z.toSubgraph.spanningCoe.Adj a b ↔ s(a, b) ∈ Z.edges := by
  rw [SimpleGraph.Subgraph.spanningCoe_adj, ← SimpleGraph.Walk.mem_edges_toSubgraph,
    SimpleGraph.Subgraph.mem_edgeSet]

namespace Skeleton

variable (X : Skeleton G)

theorem face_nonempty {D : Finset G.Dart} (hD : D ∈ X.defects) : ∃ d, d ∈ D := by
  have hDf : D ∈ faces X.rot := mem_of_mem_erase (X.defects_subset hD)
  rw [faces, mem_image] at hDf
  obtain ⟨d, -, rfl⟩ := hDf
  exact ⟨d, by rw [faceOf_eq_orbitOf]; exact self_mem_orbitOf _ d⟩

/-- **The enclosure lemma, first half.** Under `Unenclosed`, no conjugated circuit encloses a
defect. -/
theorem not_encloses (hU : X.Unenclosed) {M : G.Subgraph} (hM : M.IsPerfectMatching) {u : V}
    {Z : G.Walk u u} (hZ : ConjugatedCircuit M Z) {D : Finset G.Dart} (hD : D ∈ X.defects) :
    ¬ X.Encloses Z D := by
  classical
  set W := M.spanningCoe ∆ Z.toSubgraph.spanningCoe
  have hP := SimpleGraph.Subgraph.IsPerfectMatching.symmDiff_of_isAlternating hM hZ.2
    hZ.1.isCycles_spanningCoe_toSubgraph
  have hWadj : ∀ a b, W.Adj a b ↔ (M.Adj a b ∧ ¬ Z.toSubgraph.spanningCoe.Adj a b) ∨
      (Z.toSubgraph.spanningCoe.Adj a b ∧ ¬ M.Adj a b) := by
    intro a b; simp [W, symmDiff_def]
  -- the flip of `M` along `Z`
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
  intro hE
  obtain ⟨d, hd⟩ := X.face_nonempty hD
  obtain ⟨e, he, hde⟩ := hU M M' hM hM' D hD d hd
  apply hE d hd e he
  refine Relation.ReflTransGen.mono (p := X.AvoidStep Z) (fun a b hab => ?_) _ _ hde
  rcases hab with h | ⟨h, hiff⟩
  · exact Or.inl h
  · refine Or.inr ⟨h, fun hmem => ?_⟩
    have hz : Z.toSubgraph.spanningCoe.Adj a.fst a.snd := (walk_adj_iff_mem_edges Z _ _).2 hmem
    have : M'.Adj a.fst a.snd ↔ ¬ M.Adj a.fst a.snd := by
      show W.Adj a.fst a.snd ↔ _
      rw [hWadj]; tauto
    rw [this] at hiff
    tauto

/-- **The enclosure lemma, second half.** If no conjugated circuit encloses a defect, `Unenclosed`
holds. -/
theorem unenclosed_of
    (h : ∀ M : G.Subgraph, M.IsPerfectMatching → ∀ (u : V) (Z : G.Walk u u),
      ConjugatedCircuit M Z → ∀ D ∈ X.defects, ¬ X.Encloses Z D) : X.Unenclosed := by
  classical
  intro M M' hM hM' D hD d hd
  by_contra hno
  have hdR : ¬ X.Reaches M M' d := hno
  set W := M.spanningCoe ∆ M'.spanningCoe with hW
  have hcyc : W.IsCycles := hM.symmDiff_isCycles hM'
  have hWG : W ≤ G := diff_le M M'
  -- crossing a bond off `M ∆ M'` is a step
  have hcross : ∀ x : G.Dart, ¬ W.Adj x.fst x.snd →
      (X.Reaches M M' x ↔ X.Reaches M M' x.symm) := by
    intro x hx
    have hiff : M.Adj x.fst x.snd ↔ M'.Adj x.fst x.snd := by
      rw [diff_adj] at hx; tauto
    have hiff' : M.Adj x.symm.fst x.symm.snd ↔ M'.Adj x.symm.fst x.symm.snd := by
      show M.Adj x.snd x.fst ↔ M'.Adj x.snd x.fst
      rw [M.adj_comm, M'.adj_comm]; exact hiff
    constructor
    · intro hr
      exact Reaches.head (Or.inr ⟨(SimpleGraph.Dart.symm_symm x).symm, hiff'⟩) hr
    · intro hr
      exact Reaches.head (Or.inr ⟨rfl, hiff⟩) hr
  -- reachability is a property of faces
  have hface : ∀ x y : G.Dart, y ∈ X.cmap.face x →
      (X.Reaches M M' y ↔ X.Reaches M M' x) := by
    intro x y hy
    have h1 : X.next.SameCycle x y := (X.face_eq_iff x y).1 hy
    obtain ⟨i, -, hi⟩ := (sameCycle_iff_exists_pow_lt X.next x).1 h1
    obtain ⟨j, -, hj⟩ := (sameCycle_iff_exists_pow_lt X.next y).1 h1.symm
    exact ⟨fun hr => X.reaches_of_pow i (by rw [hi]; exact hr),
      fun hr => X.reaches_of_pow j (by rw [hj]; exact hr)⟩
  -- the indicator of the faces cut off from the outer face
  let g : X.cmap.faces → ℚ := fun f => if ∀ y ∈ f.1, X.Reaches M M' y then 0 else 1
  have hg : ∀ x, g ⟨X.cmap.face x, X.cmap.face_mem x⟩ = if X.Reaches M M' x then 0 else 1 := by
    intro x
    simp only [g]
    congr 1
    apply propext
    exact ⟨fun hall => hall x ((X.face_eq_iff x x).2 (.refl _ _)),
      fun hr y hy => (hface x y hy).2 hr⟩
  have hcobg : ∀ x : G.Dart, ¬ W.Adj x.fst x.snd → X.cmap.cob g x = 0 := by
    intro x hx
    rw [CMap.cob_apply, X.cmap_rev, hg, hg]
    by_cases hr : X.Reaches M M' x
    · have hr' := (hcross x hx).1 hr
      simp only [hr, hr', ite_true, sub_self]
    · have hr' : ¬ X.Reaches M M' x.symm := fun h' => hr ((hcross x hx).2 h')
      simp only [hr, hr', ite_false, sub_self]
  -- split the coboundary of `g` by components of `M ∆ M'`
  let comp : G.Dart → W.ConnectedComponent := fun x => W.connectedComponentMk x.fst
  let f : W.ConnectedComponent → G.Dart → ℚ := fun c x =>
    if W.Adj x.fst x.snd ∧ comp x = c then X.cmap.cob g x else 0
  have hcomp_symm : ∀ x : G.Dart, W.Adj x.fst x.snd → comp x.symm = comp x := fun x hx =>
    (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hx).symm
  have hclosed : ∀ c, X.cmap.IsClosed (f c) := by
    intro c
    refine ⟨fun x => ?_, fun d₀ => ?_⟩
    · rw [X.cmap_rev]
      have hcl := (X.cmap.cob_isClosed g).1 x
      rw [X.cmap_rev] at hcl
      by_cases hx : W.Adj x.fst x.snd
      · have hxs : W.Adj x.symm.fst x.symm.snd := hx.symm
        simp only [f, hx, hxs, true_and, hcomp_symm x hx, hcl]
        split_ifs <;> simp
      · have hxs : ¬ W.Adj x.snd x.fst := fun h' => hx h'.symm
        have hxs' : ¬ W.Adj x.symm.fst x.symm.snd := hxs
        simp only [f, hx, hxs', false_and, ite_false, neg_zero]
    · rw [X.cmap_vert]
      by_cases hc : W.connectedComponentMk d₀.fst = c
      · have e : ∀ x ∈ (univ.filter fun x : G.Dart => x.fst = d₀.fst), f c x = X.cmap.cob g x := by
          intro x hx
          have hxv := (mem_filter.1 hx).2
          by_cases hW' : W.Adj x.fst x.snd
          · have : comp x = c := by simp only [comp, hxv]; exact hc
            simp [f, hW', this]
          · simp [f, hW', hcobg x hW']
        rw [Finset.sum_congr rfl e]
        have := (X.cmap.cob_isClosed g).2 d₀
        rwa [X.cmap_vert] at this
      · refine Finset.sum_eq_zero fun x hx => ?_
        have hxv := (mem_filter.1 hx).2
        have : comp x ≠ c := by simp only [comp, hxv]; exact hc
        simp [f, this]
  choose H hH using fun c => X.exact (hclosed c)
  -- `g` minus the sum of the `H c` is constant
  have hsum : X.cmap.cob (g - ∑ c, H c) = 0 := by
    funext x
    rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply]
    simp only [hH, f]
    by_cases hx : W.Adj x.fst x.snd
    · simp only [hx, true_and]
      rw [Finset.sum_ite_eq univ (comp x)]
      simp
    · simp [hx, hcobg x hx]
  obtain ⟨e₀, he₀⟩ := X.outer_nonempty
  have hconst := X.cmap.cob_eq_zero_const X.cmap_connected hsum d e₀
  simp only [Pi.sub_apply, Finset.sum_apply, hg, if_neg hdR,
    if_pos (reaches_of_mem_outer (M := M) (F := M') he₀)] at hconst
  -- some component separates `d` from the outer face
  obtain ⟨c, -, hc⟩ : ∃ c ∈ univ, H c ⟨X.cmap.face d, X.cmap.face_mem d⟩ -
      H c ⟨X.cmap.face e₀, X.cmap.face_mem e₀⟩ ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    rw [Finset.sum_sub_distrib]
    intro h0
    have : (∑ c, H c ⟨X.cmap.face d, X.cmap.face_mem d⟩) =
        ∑ c, H c ⟨X.cmap.face e₀, X.cmap.face_mem e₀⟩ := sub_eq_zero.1 h0
    rw [this] at hconst
    linarith
  -- the component has a bond
  obtain ⟨x, hx⟩ : ∃ x : G.Dart, f c x ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : X.cmap.cob (H c) = 0 := by rw [hH]; funext x; exact hall x
    exact hc (sub_eq_zero.2 (X.cmap.cob_eq_zero_const X.cmap_connected h0 d e₀))
  have hxW : W.Adj x.fst x.snd ∧ comp x = c := by
    by_contra hn; exact hx (by simp only [f, if_neg hn])
  have hv : x.fst ∈ c.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hxW.2
  obtain ⟨p, hp, hverts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv ⟨x.snd, hxW.1⟩
  let Z : G.Walk x.fst x.fst := p.mapLe hWG
  -- every bond of the component is on the cycle
  have hon : ∀ y : G.Dart, W.Adj y.fst y.snd → comp y = c → y.edge ∈ Z.edges := by
    intro y hy hyc
    have hyv : y.fst ∈ p.toSubgraph.verts := by
      rw [hverts, SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hyc
    have := (hp.adj_toSubgraph_iff_of_isCycles hcyc hyv y.snd).2 hy
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges, ← SimpleGraph.Walk.mem_edges_toSubgraph]
    exact this
  have hZ : ConjugatedCircuit M Z := by
    refine ⟨hp.mapLe hWG, ?_⟩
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
    have u1 : ∀ {N : G.Subgraph}, N.IsPerfectMatching → N.Adj a b → N.Adj a b' → False := by
      intro N hN h1 h2
      obtain ⟨w, -, hw⟩ := hN.1 (hN.2 a)
      exact hbb' ((hw b h1).trans (hw b' h2).symm)
    show M.Adj a b ↔ ¬ M.Adj a b'
    constructor
    · intro h1 h2; exact u1 hM h1 h2
    · intro h2
      by_contra h1
      have m1 : M'.Adj a b := by tauto
      have m2 : M'.Adj a b' := by tauto
      exact u1 hM' m1 m2
  apply h M hM x.fst Z hZ D hD
  -- `Z` encloses `D`: `H c` is constant across every bond off `Z`
  intro d' hd' e he hpath
  have hinv : ∀ a b, X.AvoidStep Z a b →
      H c ⟨X.cmap.face b, X.cmap.face_mem b⟩ = H c ⟨X.cmap.face a, X.cmap.face_mem a⟩ := by
    intro a b hab
    rcases hab with rfl | ⟨rfl, hoff⟩
    · exact congrArg (H c) (Subtype.ext (X.cmap.face_faceNext a))
    · have h0 : f c a = 0 := by
        have hn : ¬ (W.Adj a.fst a.snd ∧ comp a = c) := fun ⟨h1, h2⟩ => hoff (hon a h1 h2)
        simp only [f, hn, ite_false]
      rw [← hH, CMap.cob_apply, X.cmap_rev] at h0
      linarith
  have key : ∀ e', Relation.ReflTransGen (X.AvoidStep Z) d' e' →
      H c ⟨X.cmap.face e', X.cmap.face_mem e'⟩ = H c ⟨X.cmap.face d', X.cmap.face_mem d'⟩ := by
    intro e' h'
    induction h' with
    | refl => rfl
    | tail _ hbc ih => exact (hinv _ _ hbc).trans ih
  have hpath' := key e hpath
  have hDf : D ∈ faces X.rot := mem_of_mem_erase (X.defects_subset hD)
  have e1 : X.cmap.face d' = X.cmap.face d := by
    rw [X.cmap_face, X.cmap_face, X.faceOf_eq_of_mem_faces hDf hd',
      X.faceOf_eq_of_mem_faces hDf hd]
  have e2 : X.cmap.face e = X.cmap.face e₀ := by
    rw [X.cmap_face, X.cmap_face, X.faceOf_eq_of_mem_faces X.outer_mem he,
      X.faceOf_eq_of_mem_faces X.outer_mem he₀]
  apply hc
  have := hpath'
  rw [show (⟨X.cmap.face e, X.cmap.face_mem e⟩ : X.cmap.faces) =
      ⟨X.cmap.face e₀, X.cmap.face_mem e₀⟩ from Subtype.ext e2,
    show (⟨X.cmap.face d', X.cmap.face_mem d'⟩ : X.cmap.faces) =
      ⟨X.cmap.face d, X.cmap.face_mem d⟩ from Subtype.ext e1] at this
  rw [this, sub_self]

/-- **The enclosure lemma**: `Unenclosed` holds if and only if no conjugated circuit of a Kekulé
structure encloses a defect. -/
theorem unenclosed_iff' :
    X.Unenclosed ↔ ∀ M : G.Subgraph, M.IsPerfectMatching → ∀ (u : V) (Z : G.Walk u u),
      ConjugatedCircuit M Z → ∀ D ∈ X.defects, ¬ X.Encloses Z D :=
  ⟨fun hU _ hM _ _ hZ _ hD => X.not_encloses hU hM hZ hD, X.unenclosed_of⟩

end Skeleton

end ClarFries
