module

public import ClarFries.Plane.Ray

/-!
# The reachability test for bipartite plane skeletons

For a bipartite plane skeleton with a 2-colouring `col` and one Kekulé structure `M₀`, call a dart
`x` *discordant* if its bond is double in `M₀` exactly when `x` starts at a black atom
(`ind M₀ x ≠ gam col x`), and draw an arc from the face of `x` to the face across it
(`Skeleton.DArc`). Then (`Skeleton.unenclosed_iff_reach`):

  `X.Unenclosed ↔` every defect is reachable from the outer face, and reaches it, along arcs.

The proof goes through heights. For a Kekulé structure `N`, the signed cochain
`sgn · (ind N - ind M₀)` is closed, hence the coboundary of a height `H` on the faces; along an
arc the height does not decrease, so a defect in the strong component of the outer face has
height `0`, and every ray from it crosses `N` and `M₀` with the same parity. Conversely, the
indicator of the faces reached from the outer face (or reaching it), shifted to vanish there, is
a height: it defines a Kekulé structure crossing the ray of a defect outside that set with the
other parity. With `Skeleton.unenclosed_iff_parity_fixed` this gives the test, which needs only two
searches in a digraph with one vertex per face.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

variable (X : Skeleton G) (col : V → ZMod 2)

/-- `+1` on darts from black atoms, `-1` on darts from white atoms. -/
noncomputable def sgnc (x : G.Dart) : ℚ := if col x.fst = 0 then 1 else -1

/-- `0` on darts from black atoms, `1` on darts from white atoms. -/
noncomputable def gamc (x : G.Dart) : ℤ := if col x.fst = 0 then 0 else 1

/-- A dart is discordant for `M` if its bond is double exactly when it starts at a black atom. -/
def Disc (M : G.Subgraph) (x : G.Dart) : Prop := ind M x ≠ gamc col x

/-- The arcs of the discordance digraph on all faces. -/
def DArc (M : G.Subgraph) (f g : Finset G.Dart) : Prop :=
  ∃ x, faceOf X.rot x = f ∧ faceOf X.rot x.symm = g ∧ Disc col M x

/-- The signed cochain of a subgraph. -/
noncomputable def scoch (M : G.Subgraph) (x : G.Dart) : ℚ := sgnc col x * ind M x

variable {col}

theorem col_ne {x : G.Dart} (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    (col x.snd = 0 ↔ col x.fst ≠ 0) := by
  have h := hcol _ _ x.adj
  generalize col x.fst = a at h ⊢
  generalize col x.snd = b at h ⊢
  revert a b; decide

variable (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
include hcol

theorem sgnc_symm (x : G.Dart) : sgnc col x.symm = - sgnc col x := by
  have := col_ne (x := x) hcol
  unfold sgnc
  rw [show x.symm.fst = x.snd from rfl]
  by_cases h : col x.fst = 0
  · simp only [show ¬ col x.snd = 0 by tauto, h, ↓reduceIte]
  · simp only [show col x.snd = 0 by tauto, h, ↓reduceIte]; ring

theorem disc_symm (M : G.Subgraph) (x : G.Dart) : Disc col M x.symm ↔ ¬ Disc col M x := by
  have := col_ne (x := x) hcol
  unfold Disc gamc
  rw [ind_symm, show x.symm.fst = x.snd from rfl]
  have hi : ind M x = 0 ∨ ind M x = 1 := by unfold ind; split_ifs <;> simp
  by_cases h : col x.fst = 0
  · simp only [show ¬ col x.snd = 0 by tauto, h, ↓reduceIte]; omega
  · simp only [show col x.snd = 0 by tauto, h, ↓reduceIte]; omega

omit hcol in
/-- At each atom, a perfect matching has exactly one double bond. -/
theorem sum_ind_at {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) :
    ∑ x ∈ univ.filter (fun x : G.Dart => x.fst = v), (ind M x : ℚ) = 1 := by
  classical
  obtain ⟨w, hw, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM v
  have hd : G.Adj v w := M.adj_sub hw
  let x₀ : G.Dart := ⟨(v, w), hd⟩
  rw [Finset.sum_eq_single_of_mem x₀ (by simp [x₀])]
  · simp [ind, x₀, hw]
  · intro x hx hne
    simp only [mem_filter, mem_univ, true_and] at hx
    have : ¬ M.Adj x.fst x.snd := by
      intro hadj
      apply hne
      rw [hx] at hadj
      have := hu _ hadj
      apply SimpleGraph.Dart.ext; exact Prod.ext hx this
    simp [ind, this]

/-- The signed cochains of two perfect matchings differ by a closed cochain. -/
theorem scoch_sub_isClosed {M N : G.Subgraph} (hM : M.IsPerfectMatching)
    (hN : N.IsPerfectMatching) : X.cmap.IsClosed (fun x => scoch col N x - scoch col M x) := by
  refine ⟨fun x => ?_, fun d => ?_⟩
  · show scoch col N (X.cmap.rev x) - scoch col M (X.cmap.rev x) = -(scoch col N x - scoch col M x)
    rw [X.toHexSystem.cmap_rev]
    simp only [scoch, sgnc_symm hcol, ind_symm]; ring
  · rw [X.toHexSystem.cmap_vert, sum_sub_distrib]
    have key : ∀ M : G.Subgraph, M.IsPerfectMatching →
        ∑ x ∈ univ.filter (fun x : G.Dart => x.fst = d.fst), scoch col M x = sgnc col d := by
      intro M hM
      have : ∀ x ∈ univ.filter (fun x : G.Dart => x.fst = d.fst), scoch col M x =
          sgnc col d * ind M x := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        simp [scoch, sgnc, hx]
      rw [sum_congr rfl this, ← mul_sum, sum_ind_at hM, mul_one]
    rw [key N hN, key M hM, sub_self]

omit hcol in
theorem crossings_cons (N : G.Subgraph) (x : G.Dart) (L : List G.Dart) :
    (crossings N (x :: L) : ℚ) = (ind N x : ℚ) + crossings N L := by
  classical
  unfold crossings ind
  by_cases h : N.Adj x.fst x.snd <;> simp [h, add_comm]

omit hcol in
/-- The signed cochains telescope to the crossing numbers, modulo `2`. -/
theorem sum_scoch_parity (M N : G.Subgraph) (L : List G.Dart) :
    ∃ k : ℤ, (L.map fun x => scoch col N x - scoch col M x).sum =
      (crossings N L : ℚ) - crossings M L - 2 * k := by
  induction L with
  | nil => exact ⟨0, by simp [crossings]⟩
  | cons x L ih =>
    obtain ⟨k, hk⟩ := ih
    rw [List.map_cons, List.sum_cons, hk, crossings_cons, crossings_cons]
    have hN : ind N x = 0 ∨ ind N x = 1 := by unfold ind; split_ifs <;> simp
    have hM : ind M x = 0 ∨ ind M x = 1 := by unfold ind; split_ifs <;> simp
    unfold scoch sgnc
    by_cases hc : col x.fst = 0 <;> simp only [hc, ↓reduceIte] <;>
      rcases hN with h1 | h1 <;> rcases hM with h2 | h2 <;> rw [h1, h2] <;> push_cast
    all_goals first
      | (refine ⟨k, ?_⟩; ring1)
      | (refine ⟨k - 1, ?_⟩; push_cast; ring1)
      | (refine ⟨k + 1, ?_⟩; push_cast; ring1)

/-- A height on the faces, extended by `0`. -/
noncomputable def hof (h : X.cmap.faces → ℚ) (f : Finset G.Dart) : ℚ :=
  if hf : f ∈ X.cmap.faces then h ⟨f, hf⟩ else 0

omit hcol in
theorem hof_eq (h : X.cmap.faces → ℚ) {f : Finset G.Dart} (hf : f ∈ X.cmap.faces) :
    X.hof h f = h ⟨f, hf⟩ := by simp [hof, hf]

omit hcol in
theorem hof_face (h : X.cmap.faces → ℚ) (x : G.Dart) :
    X.hof h (faceOf X.rot x) = h ⟨X.cmap.face x, X.cmap.face_mem x⟩ := by
  have hm : faceOf X.rot x ∈ X.cmap.faces := by
    rw [← X.toHexSystem.cmap_face]; exact X.cmap.face_mem x
  rw [X.hof_eq h hm]
  congr 1

omit hcol in
theorem cob_eq_hof (h : X.cmap.faces → ℚ) (x : G.Dart) :
    X.cmap.cob h x = X.hof h (faceOf X.rot x) - X.hof h (faceOf X.rot x.symm) := by
  rw [CMap.cob_apply, X.toHexSystem.cmap_rev, X.hof_face, X.hof_face]

omit hcol in
/-- Along a discordant dart the difference of signed cochains is not positive. -/
theorem scoch_sub_nonpos {M N : G.Subgraph} {x : G.Dart} (hx : Disc col M x) :
    scoch col N x - scoch col M x ≤ 0 := by
  unfold Disc gamc at hx
  unfold scoch sgnc
  have hN : ind N x = 0 ∨ ind N x = 1 := by unfold ind; split_ifs <;> simp
  have hM : ind M x = 0 ∨ ind M x = 1 := by unfold ind; split_ifs <;> simp
  by_cases hc : col x.fst = 0
  · simp only [hc, ↓reduceIte] at hx ⊢
    have : ind M x = 1 := by omega
    rcases hN with h | h <;> simp [this, h]
  · simp only [hc, ↓reduceIte] at hx ⊢
    have : ind M x = 0 := by omega
    rcases hN with h | h <;> simp [this, h]

omit hcol in
/-- **Heights do not decrease along arcs.** -/
theorem hof_mono {M N : G.Subgraph} {h : X.cmap.faces → ℚ}
    (hh : X.cmap.cob h = fun x => scoch col N x - scoch col M x) {f g : Finset G.Dart}
    (hfg : Relation.ReflTransGen (X.DArc col M) f g) : X.hof h f ≤ X.hof h g := by
  induction hfg with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    obtain ⟨x, rfl, rfl, hx⟩ := hbc
    have := scoch_sub_nonpos (N := N) hx
    rw [← congrFun hh x, X.cob_eq_hof] at this
    linarith

/-- **A defect in the strong component of the outer face is never enclosed.** -/
theorem parity_eq_of_reach {M N : G.Subgraph} (hM : M.IsPerfectMatching)
    (hN : N.IsPerfectMatching) {D : Finset G.Dart} (hD : D ∈ X.defects)
    (h1 : Relation.ReflTransGen (X.DArc col M) X.outer D)
    (h2 : Relation.ReflTransGen (X.DArc col M) D X.outer) {L : List G.Dart}
    (hL : X.DualPath D L X.outer) : crossings N L % 2 = crossings M L % 2 := by
  obtain ⟨h, hh⟩ := X.exact (X.scoch_sub_isClosed hcol hM hN)
  have a := X.hof_mono hh h1
  have b := X.hof_mono hh h2
  obtain ⟨d, hd⟩ := X.face_nonempty hD
  obtain ⟨e, he⟩ := X.outer_nonempty
  have hDf : D ∈ faces X.rot := mem_of_mem_erase (X.defects_subset hD)
  have hfd : faceOf X.rot d = D := X.faceOf_eq_of_mem_faces hDf hd
  have hfe : faceOf X.rot e = X.outer := X.faceOf_eq_of_mem_faces X.outer_mem he
  have hsum := X.sum_cob_dualPath h L d e (by rw [hfd, hfe]; exact hL)
  have hd' : h ⟨X.cmap.face d, X.cmap.face_mem d⟩ = X.hof h D := by
    rw [← X.hof_face h d, hfd]
  have he' : h ⟨X.cmap.face e, X.cmap.face_mem e⟩ = X.hof h X.outer := by
    rw [← X.hof_face h e, hfe]
  rw [hd', he', hh] at hsum
  obtain ⟨k, hk⟩ := sum_scoch_parity (col := col) M N L
  rw [hk] at hsum
  have : (crossings N L : ℤ) = crossings M L + 2 * k := by
    have : ((crossings N L : ℤ) : ℚ) = ((crossings M L + 2 * k : ℤ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this
  omega

/-- `+1` on darts from black atoms, `-1` on darts from white atoms, in `ℤ`. -/
def sgz (col : V → ZMod 2) (x : G.Dart) : ℤ := if col x.fst = 0 then 1 else -1

/-- **An integer height gives a Kekulé structure.** If `H` does not decrease along discordant
darts and changes by at most one across each bond, then `ind M + sgn · δH` is a perfect matching
`N`, with `scoch N - scoch M = δH`. -/
theorem exists_matching_of_height {M : G.Subgraph} (hM : M.IsPerfectMatching)
    (H : Finset G.Dart → ℤ)
    (hmono : ∀ x, Disc col M x → H (faceOf X.rot x) ≤ H (faceOf X.rot x.symm))
    (hbnd : ∀ x, H (faceOf X.rot x) - H (faceOf X.rot x.symm) ≤ 1) :
    ∃ N : G.Subgraph, N.IsPerfectMatching ∧ ∀ x, scoch col N x - scoch col M x =
      (H (faceOf X.rot x) - H (faceOf X.rot x.symm) : ℤ) := by
  classical
  set d : G.Dart → ℤ := fun x => H (faceOf X.rot x) - H (faceOf X.rot x.symm) with hd
  have hdsymm : ∀ x : G.Dart, d x.symm = - d x := fun x => by simp [hd, SimpleGraph.Dart.symm_symm]
  have hsg : ∀ x : G.Dart, sgz col x.symm = - sgz col x := by
    intro x
    have := col_ne (x := x) hcol
    unfold sgz; rw [show x.symm.fst = x.snd from rfl]
    by_cases h : col x.fst = 0
    · simp only [show ¬ col x.snd = 0 by tauto, h, ↓reduceIte]
    · simp only [show col x.snd = 0 by tauto, h, ↓reduceIte]; ring
  set t : G.Dart → ℤ := fun x => ind M x + sgz col x * d x with ht
  have hts : ∀ x : G.Dart, t x.symm = t x := fun x => by
    simp only [ht, ind_symm, hsg, hdsymm]; ring
  have hd1 : ∀ x : G.Dart, -1 ≤ d x ∧ d x ≤ 1 := fun x => by
    have a := hbnd x; have b := hbnd x.symm
    rw [SimpleGraph.Dart.symm_symm] at b
    simp only [hd]; omega
  have ht01 : ∀ x : G.Dart, t x = 0 ∨ t x = 1 := by
    intro x
    have hi : ind M x = 0 ∨ ind M x = 1 := by unfold ind; split_ifs <;> simp
    have h1 := hd1 x
    have hdx : Disc col M x → d x ≤ 0 := fun h => by
      have := hmono x h; simp only [hd]; omega
    have hdx' : ¬ Disc col M x → 0 ≤ d x := fun h => by
      have := hmono x.symm ((disc_symm hcol M x).2 h)
      rw [SimpleGraph.Dart.symm_symm] at this; simp only [hd]; omega
    simp only [Disc, gamc] at hdx hdx'
    simp only [ht, sgz]
    by_cases hc : col x.fst = 0
    · simp only [hc, ↓reduceIte] at hdx hdx' ⊢
      rcases hi with hi | hi
      · have := hdx' (by rw [hi]; omega); rw [hi]; omega
      · have := hdx (by rw [hi]; omega); rw [hi]; omega
    · simp only [hc, ↓reduceIte] at hdx hdx' ⊢
      rcases hi with hi | hi
      · have := hdx (by rw [hi]; omega); rw [hi]; omega
      · have := hdx' (by rw [hi]; omega); rw [hi]; omega
  -- vertex sums of the height difference vanish
  have hsum0 : ∀ v : V, ∑ x ∈ univ.filter (fun x : G.Dart => x.fst = v), d x = 0 := by
    intro v
    by_cases hv : ∃ y : G.Dart, y.fst = v
    · obtain ⟨y, rfl⟩ := hv
      have hcl := (X.cmap.cob_isClosed (fun f => (H f.1 : ℚ))).2 y
      rw [X.toHexSystem.cmap_vert] at hcl
      have : ∀ x, X.cmap.cob (fun f => (H f.1 : ℚ)) x = (d x : ℚ) := by
        intro x
        rw [CMap.cob_apply]
        show (H (X.cmap.face x) : ℚ) - H (X.cmap.face (X.cmap.rev x)) = _
        rw [X.toHexSystem.cmap_rev, X.toHexSystem.cmap_face, X.toHexSystem.cmap_face]
        simp [hd]
      simp only [this] at hcl
      exact_mod_cast hcl
    · push Not at hv
      rw [Finset.sum_eq_zero]; intro x hx; simp at hx; exact absurd hx (hv x)
  have hsum1 : ∀ v : V, ∑ x ∈ univ.filter (fun x : G.Dart => x.fst = v), t x = 1 := by
    intro v
    have hi := sum_ind_at hM v
    have hi' : ∑ x ∈ univ.filter (fun x : G.Dart => x.fst = v), ind M x = 1 := by
      exact_mod_cast hi
    have : ∀ x ∈ univ.filter (fun x : G.Dart => x.fst = v), t x =
        ind M x + (if col v = 0 then 1 else -1) * d x := by
      intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
      simp [ht, sgz, hx]
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, hsum0, hi']; ring
  let N : G.Subgraph :=
    { verts := Set.univ
      Adj := fun a b => ∃ h : G.Adj a b, t ⟨(a, b), h⟩ = 1
      adj_sub := fun ⟨h, _⟩ => h
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun a b ⟨h, h'⟩ => ⟨h.symm, by
        have := hts ⟨(a, b), h⟩; rw [← h']; exact this⟩⟩ }
  have hNadj : ∀ x : G.Dart, N.Adj x.fst x.snd ↔ t x = 1 := fun x =>
    ⟨fun h => h.2, fun h => ⟨x.adj, h⟩⟩
  have hindN : ∀ x : G.Dart, ind N x = t x := by
    intro x
    unfold ind
    rcases ht01 x with h | h
    · have : ¬ N.Adj x.fst x.snd := by rw [hNadj, h]; omega
      simp only [this, ↓reduceIte, h]
    · simp only [(hNadj x).2 h, ↓reduceIte, h]
  refine ⟨N, ?_, fun x => ?_⟩
  · rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    set S := univ.filter (fun x : G.Dart => x.fst = v)
    have hcard : (S.filter fun x => t x = 1).card = 1 := by
      have := hsum1 v
      rw [show ∑ x ∈ S, t x = ∑ x ∈ S, (if t x = 1 then 1 else 0) from
        sum_congr rfl fun x _ => by rcases ht01 x with h | h <;> simp [h], sum_boole] at this
      exact_mod_cast this
    obtain ⟨x, hx⟩ := card_eq_one.1 hcard
    have hxS : x ∈ S.filter fun x => t x = 1 := hx ▸ mem_singleton_self x
    simp only [S, mem_filter, mem_univ, true_and] at hxS
    refine ⟨x.snd, ?_, fun w hw => ?_⟩
    · rw [← hxS.1]; exact (hNadj x).2 hxS.2
    · obtain ⟨hvw, htw⟩ := hw
      have : (⟨(v, w), hvw⟩ : G.Dart) ∈ S.filter fun x => t x = 1 := by
        simp [S, htw]
      rw [hx, mem_singleton] at this
      rw [← this]
  · simp only [scoch, hindN]
    unfold sgnc
    simp only [ht, sgz]
    by_cases hc : col x.fst = 0 <;> simp [hc, hd]

omit hcol in
/-- Differences of a function on faces telescope along a dual path. -/
theorem sum_dualPath (F : Finset G.Dart → ℚ) :
    ∀ (L : List G.Dart) (f g : Finset G.Dart), X.DualPath f L g →
      (L.map fun x => F (faceOf X.rot x) - F (faceOf X.rot x.symm)).sum = F f - F g := by
  intro L
  induction L with
  | nil => intro f g h; simp only [DualPath] at h; subst h; simp
  | cons x L ih =>
    intro f g h
    obtain ⟨h1, h2⟩ := h
    rw [List.map_cons, List.sum_cons, ih _ _ h2, h1]; ring

omit hcol in
theorem parity_ne_of_sum {M N : G.Subgraph} {L : List G.Dart} {c : ℚ}
    (hsum : (L.map fun x => scoch col N x - scoch col M x).sum = c) (hc : c = 1 ∨ c = -1) :
    crossings N L % 2 ≠ crossings M L % 2 := by
  obtain ⟨k, hk⟩ := sum_scoch_parity (col := col) M N L
  rw [hsum] at hk
  intro heq
  rcases hc with rfl | rfl
  · have : ((crossings N L : ℤ) : ℚ) = ((crossings M L + 2 * k + 1 : ℤ) : ℚ) := by
      push_cast; linarith
    have := (Int.cast_inj).1 this; omega
  · have : ((crossings N L : ℤ) : ℚ) = ((crossings M L + 2 * k - 1 : ℤ) : ℚ) := by
      push_cast; linarith
    have := (Int.cast_inj).1 this; omega

/-- **The reachability test** for bipartite plane skeletons: given one Kekulé structure `M₀`,
`Unenclosed` holds iff every defect lies in the strong component of the outer face of the
discordance digraph of `M₀` on the faces. -/
theorem unenclosed_iff_reach {M₀ : G.Subgraph} (hM₀ : M₀.IsPerfectMatching) :
    X.Unenclosed ↔ ∀ D ∈ X.defects, Relation.ReflTransGen (X.DArc col M₀) X.outer D ∧
      Relation.ReflTransGen (X.DArc col M₀) D X.outer := by
  classical
  let P : Finset G.Dart → List G.Dart := fun D =>
    if hD : D ∈ X.defects then Classical.choose (X.exists_ray hD) else []
  have hP : ∀ D ∈ X.defects, X.DualPath D (P D) X.outer := fun D hD => by
    simp only [P, hD, ↓reduceDIte]; exact Classical.choose_spec (X.exists_ray hD)
  rw [X.unenclosed_iff_parity_fixed P hP hM₀]
  constructor
  · intro h D hD
    by_contra hn
    rw [not_and_or] at hn
    rcases hn with hn | hn
    · -- the faces reached from the outer face, at height `0`; the others at `-1`
      let H : Finset G.Dart → ℤ := fun f =>
        if Relation.ReflTransGen (X.DArc col M₀) X.outer f then 0 else -1
      obtain ⟨N, hN, hNH⟩ := X.exists_matching_of_height hcol hM₀ H (fun x hx => by
          simp only [H]
          by_cases h1 : Relation.ReflTransGen (X.DArc col M₀) X.outer (faceOf X.rot x)
          · have h2 := h1.tail ⟨x, rfl, rfl, hx⟩
            simp [h1, h2]
          · simp only [h1, ↓reduceIte]; split_ifs <;> omega)
        (fun x => by simp only [H]; split_ifs <;> omega)
      have hsum := X.sum_dualPath (fun f => (H f : ℚ)) (P D) D X.outer (hP D hD)
      have hsum' : ((P D).map fun x => scoch col N x - scoch col M₀ x).sum =
          (H D : ℚ) - H X.outer := by
        rw [← hsum]; congr 1; apply List.map_congr_left; intro x _; rw [hNH]; push_cast; ring
      refine parity_ne_of_sum (col := col) hsum' (Or.inr ?_) (h D hD N hN)
      simp [H, hn, Relation.ReflTransGen.refl]
    · let H : Finset G.Dart → ℤ := fun f =>
        if Relation.ReflTransGen (X.DArc col M₀) f X.outer then 0 else 1
      obtain ⟨N, hN, hNH⟩ := X.exists_matching_of_height hcol hM₀ H (fun x hx => by
          simp only [H]
          by_cases h1 : Relation.ReflTransGen (X.DArc col M₀) (faceOf X.rot x.symm) X.outer
          · have h2 := h1.head ⟨x, rfl, rfl, hx⟩
            simp [h1, h2]
          · simp only [h1, ↓reduceIte]; split_ifs <;> omega)
        (fun x => by simp only [H]; split_ifs <;> omega)
      have hsum := X.sum_dualPath (fun f => (H f : ℚ)) (P D) D X.outer (hP D hD)
      have hsum' : ((P D).map fun x => scoch col N x - scoch col M₀ x).sum =
          (H D : ℚ) - H X.outer := by
        rw [← hsum]; congr 1; apply List.map_congr_left; intro x _; rw [hNH]; push_cast; ring
      refine parity_ne_of_sum (col := col) hsum' (Or.inl ?_) (h D hD N hN)
      simp [H, hn, Relation.ReflTransGen.refl]
  · intro h D hD N hN
    exact X.parity_eq_of_reach hcol hM₀ hN hD (h D hD).1 (h D hD).2 (hP D hD)

end Skeleton

end ClarFries
