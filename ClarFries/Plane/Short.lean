module

public import ClarFries.Plane.Heights

/-!
# Short boundaries

Let `R` be a nonempty union of faces of a skeleton, all of them hexagons. A *boundary dart* of `R`
is a dart outside `R` whose reverse is in `R`. Then `R` has at least six boundary darts
(`Skeleton.six_le_boundary`): with at most five, the boundary darts form one cycle of the
first-return map of the rotation (each cycle has at least three darts), so a cochain supported on
the bonds of `R` that is closed is the coboundary of a function on the faces of `R` and one value
outside (`Skeleton.exact`); counting dimensions, `E - V + 1 ≤ F` for the bonds, atoms and faces of
`R`, while hexagons are hexagons and atoms have at most three bonds, which forces six boundary
darts. This is the length bound for conjugated circuits.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem Module

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Skeleton

variable (X : Skeleton G)

theorem not_mem_hex_of_mem_defect {D : Finset G.Dart} (hD : D ∈ X.defects) {e : G.Dart}
    (he : e ∈ D) : ∀ H ∈ X.hexes, e ∉ H := by
  intro H hH heH
  have hDf : D ∈ faces X.rot := mem_of_mem_erase (X.defects_subset hD)
  have h1 := X.hexesAreFaces H hH e heH
  have h2 := X.faceOf_eq_of_mem_faces hDf he
  exact X.defect_not_hex hD (h2 ▸ h1 ▸ hH)

/-- An atom all of whose darts lie on hexagons has three bonds. -/
theorem degree_three_of_hexes {v : V} (h : ∀ x : G.Dart, x.fst = v → ∃ H ∈ X.hexes, x ∈ H) :
    G.degree v = 3 := by
  rcases X.degree_two_or_three v with hv | hv
  · exfalso
    rcases X.degree_two v hv with ho | ⟨D, hD, hDv⟩
    · obtain ⟨y, hy, hyv⟩ := mem_image.1 ho
      obtain ⟨H, hH, hyH⟩ := h y hyv
      exact X.not_mem_hex_of_mem_outer hy H hH hyH
    · obtain ⟨y, hy, hyv⟩ := mem_image.1 hDv
      obtain ⟨H, hH, hyH⟩ := h y hyv
      exact X.not_mem_hex_of_mem_defect hD hy H hH hyH
  · exact hv

theorem face_eq_iff (x y : G.Dart) : y ∈ X.cmap.face x ↔ X.next.SameCycle x y := by
  rw [X.cmap_face, faceOf_eq_orbitOf, mem_orbitOf]; rfl

variable {R : Finset G.Dart} (hnext : ∀ x, X.next x ∈ R ↔ x ∈ R)
include hnext

theorem mem_of_mem_face {x y : G.Dart} (hx : x ∈ R) (hy : y ∈ X.cmap.face x) : y ∈ R := by
  have hy' : X.next.SameCycle x y := by
    rw [X.cmap_face, faceOf_eq_orbitOf, mem_orbitOf] at hy; exact hy
  have := apply_eq_of_sameCycle (f := fun d => decide (d ∈ R)) (fun d => by simp [hnext]) hy'
  simpa [hx] using this

theorem prev_mem_iff (x : G.Dart) : X.prev x ∈ R ↔ x ∈ R := by
  rw [← hnext, next_prev]

/-- **Short boundaries.** -/
theorem six_le_boundary (hRne : R.Nonempty) (hhex : ∀ x ∈ R, ∃ H ∈ X.hexes, x ∈ H) :
    6 ≤ (univ.filter fun y : G.Dart => y ∉ R ∧ y.symm ∈ R).card := by
  classical
  set Bd := univ.filter fun y : G.Dart => y ∉ R ∧ y.symm ∈ R with hBd
  set D' := univ.filter fun x : G.Dart => x ∈ R ∨ x.symm ∈ R with hD'
  by_contra hlt
  push Not at hlt
  have mBd : ∀ y, y ∈ Bd ↔ y ∉ R ∧ y.symm ∈ R := fun y => by simp [hBd]
  have mD' : ∀ x, x ∈ D' ↔ x ∈ R ∨ x.symm ∈ R := fun x => by simp [hD']
  have hRD : ∀ x ∈ R, x ∈ D' := fun x hx => (mD' x).2 (Or.inl hx)
  have hD'symm : ∀ x, x.symm ∈ D' ↔ x ∈ D' := by
    intro x; rw [mD', mD', SimpleGraph.Dart.symm_symm]; tauto
  have hnotD : ∀ x, x ∉ D' → x ∉ R ∧ x.symm ∉ R := by
    intro x hx; rw [mD'] at hx; tauto
  have hrot_symm : ∀ d : G.Dart, X.rot d = X.next d.symm := by
    intro d; rw [X.next_eq, SimpleGraph.Dart.symm_symm]
  -- the outer face is not in `R`
  obtain ⟨e₀, he₀⟩ := X.outer_nonempty
  have he₀R : e₀ ∉ R := by
    intro h
    obtain ⟨H, hH, hH'⟩ := hhex e₀ h
    exact X.not_mem_hex_of_mem_outer he₀ H hH hH'
  -- some boundary dart
  obtain ⟨y₀, hy₀⟩ : Bd.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsymm : ∀ y, y.symm ∈ R → y ∈ R := by
      intro y hy
      by_contra hy'
      have : y ∈ Bd := (mBd y).2 ⟨hy', hy⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    obtain ⟨x₀, hx₀⟩ := hRne
    have key : ∀ d, Relation.ReflTransGen (fun a b => b = X.cmap.rot a ∨ b = X.cmap.rev a) x₀ d →
        d ∈ R := by
      intro d hd
      induction hd with
      | refl => exact hx₀
      | tail _ hab ih =>
        rcases hab with rfl | rfl
        · rw [X.cmap_rot, hrot_symm, hnext]
          exact hsymm _ (by rw [SimpleGraph.Dart.symm_symm]; exact ih)
        · rw [X.cmap_rev]
          exact hsymm _ (by rw [SimpleGraph.Dart.symm_symm]; exact ih)
    exact he₀R (key e₀ (X.cmap_connected x₀ e₀))
  -- the first-return map on boundary darts
  let nb : G.Dart → G.Dart := fun y =>
    if X.rot y.symm ∈ D' then X.rot y.symm else X.rot (X.rot y.symm)
  have nb_spec : ∀ y ∈ Bd, (X.rot y.symm ∈ D' ∧ nb y = X.rot y.symm) ∨
      (X.rot y.symm ∉ D' ∧ nb y = X.rot (X.rot y.symm)) := by
    intro y _
    by_cases h : X.rot y.symm ∈ D'
    · left; exact ⟨h, by simp [nb, h]⟩
    · right; exact ⟨h, by simp [nb, h]⟩
  have nb_mem : ∀ y ∈ Bd, nb y ∈ Bd := by
    intro y hy
    obtain ⟨hyR, hysR⟩ := (mBd y).1 hy
    have hn : X.rot y.symm ∉ R := by rw [hrot_symm, SimpleGraph.Dart.symm_symm, hnext]; exact hyR
    rcases nb_spec y hy with ⟨h, e⟩ | ⟨h, e⟩
    · rw [e, mBd]
      refine ⟨hn, ?_⟩
      rcases (mD' _).1 h with h' | h'
      · exact absurd h' hn
      · exact h'
    · rw [e, mBd]
      have hu := hnotD _ h
      refine ⟨?_, ?_⟩
      · rw [hrot_symm, hnext]; exact hu.2
      · -- `rot (rot (y.symm))` is the reverse of the dart before `y.symm` on its face
        rcases X.deg3 y.symm with h3 | h2
        · have : (X.rot (X.rot y.symm)).symm = X.prev y.symm := by
            simp only [prev]
            congr 1
            apply X.rot.injective
            rw [Equiv.apply_symm_apply, h3]
          rw [this, prev_mem_iff X hnext]; exact hysR
        · exfalso
          have : (X.rot y.symm).symm = X.prev y.symm := by
            simp only [prev]
            congr 1
            apply X.rot.injective
            rw [Equiv.apply_symm_apply, h2]
          apply hu.2
          rw [this, prev_mem_iff X hnext]; exact hysR
  have nb_fst : ∀ y ∈ Bd, (nb y).fst = y.snd := by
    intro y hy
    rcases nb_spec y hy with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> simp [X.rot_fst]
  have nb_inj : ∀ y ∈ Bd, ∀ y' ∈ Bd, nb y = nb y' → y = y' := by
    intro y hy y' hy' he
    have hsR : ∀ z ∈ Bd, z.symm ∈ D' := fun z hz => hRD _ ((mBd z).1 hz).2
    rcases nb_spec y hy with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases nb_spec y' hy' with ⟨h', e'⟩ | ⟨h', e'⟩ <;>
      rw [e, e'] at he
    · have := X.rot.injective he
      simpa using congrArg SimpleGraph.Dart.symm this
    · have := X.rot.injective he
      exact absurd (this ▸ hsR y hy) h'
    · have := X.rot.injective he
      exact absurd (this.symm ▸ hsR y' hy') h
    · have := X.rot.injective (X.rot.injective he)
      simpa using congrArg SimpleGraph.Dart.symm this
  have nb_ne : ∀ y ∈ Bd, nb y ≠ y := by
    intro y hy h
    have := nb_fst y hy
    rw [h] at this
    exact G.ne_of_adj y.adj this
  have nb_ne2 : ∀ y ∈ Bd, nb (nb y) ≠ y := by
    intro y hy h
    have h1 := nb_fst y hy
    have h2 := nb_fst (nb y) (nb_mem y hy)
    rw [h] at h2
    have : nb y = y.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2.symm)
    have hm := (mBd _).1 (nb_mem y hy)
    rw [this] at hm
    exact hm.1 ((mBd y).1 hy).2
  -- boundary darts carry the same value of any function on faces whose coboundary vanishes off
  -- the bonds of `R`
  have hconst : ∀ h : X.cmap.faces → ℚ, (∀ x, x ∉ D' → X.cmap.cob h x = 0) →
      ∀ y ∈ Bd, ∀ y' ∈ Bd, h ⟨X.cmap.face y, X.cmap.face_mem _⟩ =
        h ⟨X.cmap.face y', X.cmap.face_mem _⟩ := by
    intro h hh
    have hf : ∀ d d' : G.Dart, X.cmap.face d = X.cmap.face d' →
        h ⟨X.cmap.face d, X.cmap.face_mem _⟩ = h ⟨X.cmap.face d', X.cmap.face_mem _⟩ :=
      fun d d' e => congrArg h (Subtype.ext e)
    have hstep : ∀ y ∈ Bd, h ⟨X.cmap.face (nb y), X.cmap.face_mem _⟩ =
        h ⟨X.cmap.face y, X.cmap.face_mem _⟩ := by
      intro y hy
      have e1 : X.cmap.face (X.rot y.symm) = X.cmap.face y := by
        rw [hrot_symm, SimpleGraph.Dart.symm_symm]; exact X.cmap.face_faceNext y
      rcases nb_spec y hy with ⟨-, e⟩ | ⟨h', e⟩
      · rw [e]; exact hf _ _ e1
      · rw [e]
        have h0 := hh _ h'
        rw [CMap.cob_apply, sub_eq_zero] at h0
        have e2 : X.cmap.face (X.rot (X.rot y.symm)) = X.cmap.face (X.cmap.rev (X.rot y.symm)) := by
          rw [hrot_symm (X.rot y.symm)]; exact X.cmap.face_faceNext _
        rw [hf _ _ e2, ← h0]; exact hf _ _ e1
    -- `nb` as a permutation of the boundary darts
    let nb' : Bd → Bd := fun b => ⟨nb b.1, nb_mem b.1 b.2⟩
    have hinj : Function.Injective nb' := fun b b' e =>
      Subtype.ext (nb_inj b.1 b.2 b'.1 b'.2 (congrArg Subtype.val e))
    let σ : Equiv.Perm Bd := Equiv.ofBijective nb' (Finite.injective_iff_bijective.1 hinj)
    have hσ : ∀ b, (σ b).1 = nb b.1 := fun b => rfl
    let f : Bd → ℚ := fun b => h ⟨X.cmap.face b.1, X.cmap.face_mem _⟩
    have hfσ : ∀ b, f (σ b) = f b := fun b => by simp only [f, hσ]; exact hstep b.1 b.2
    have hsc : ∀ b b' : Bd, σ.SameCycle b b' := by
      intro b b'
      by_contra hns
      have hne : ∀ c c' : Bd, σ.SameCycle b c → σ.SameCycle b' c' → c ≠ c' := by
        intro c c' hc hc' hcc
        subst hcc
        exact hns (hc.trans hc'.symm)
      have s1 : σ.SameCycle b (σ b) := (Equiv.Perm.SameCycle.refl _ _).apply_right
      have s2 : σ.SameCycle b (σ (σ b)) := s1.apply_right
      have t1 : σ.SameCycle b' (σ b') := (Equiv.Perm.SameCycle.refl _ _).apply_right
      have t2 : σ.SameCycle b' (σ (σ b')) := t1.apply_right
      have d1 : ∀ c : Bd, σ c ≠ c := fun c e => nb_ne c.1 c.2 (congrArg Subtype.val e)
      have d2 : ∀ c : Bd, σ (σ c) ≠ c := fun c e => nb_ne2 c.1 c.2 (congrArg Subtype.val e)
      have d3 : ∀ c : Bd, σ (σ c) ≠ σ c := fun c e => d1 c (σ.injective e)
      have hnd : [b, σ b, σ (σ b), b', σ b', σ (σ b')].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, not_or,
          List.not_mem_nil, List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨(d1 b).symm, (d2 b).symm, hne _ _ (.refl _ _) (.refl _ _),
          hne _ _ (.refl _ _) t1, hne _ _ (.refl _ _) t2⟩,
          ⟨(d3 b).symm, hne _ _ s1 (.refl _ _), hne _ _ s1 t1, hne _ _ s1 t2⟩,
          ⟨hne _ _ s2 (.refl _ _), hne _ _ s2 t1, hne _ _ s2 t2⟩,
          ⟨(d1 b').symm, (d2 b').symm⟩, (d3 b').symm⟩
      have hc := List.toFinset_card_of_nodup hnd
      have hle := Finset.card_le_univ [b, σ b, σ (σ b), b', σ b', σ (σ b')].toFinset
      rw [hc, Fintype.card_coe] at hle
      simp at hle
      omega
    intro y hy y' hy'
    exact apply_eq_of_sameCycle hfσ (hsc ⟨y, hy⟩ ⟨y', hy'⟩) |>.symm
  -- the faces of `R`
  set RF := R.image fun x => X.cmap.face x with hRF
  have self_mem : ∀ x : G.Dart, x ∈ X.cmap.face x := fun x =>
    (X.face_eq_iff x x).2 (Equiv.Perm.SameCycle.refl _ _)
  have face_RF : ∀ x, X.cmap.face x ∈ RF ↔ x ∈ R := by
    intro x
    constructor
    · intro h
      obtain ⟨r, hr, e⟩ := mem_image.1 h
      exact mem_of_mem_face X hnext hr (by rw [e]; exact self_mem x)
    · intro h; exact mem_image_of_mem _ h
  have hcardRF : 6 * RF.card = R.card := by
    rw [card_eq_sum_card_image (fun x => X.cmap.face x) R, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun f hf => ?_
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hf
    have : R.filter (fun x => X.cmap.face x = X.cmap.face r) = X.cmap.face r := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨-, e⟩; rw [← e]; exact self_mem x
      · intro hx
        exact ⟨mem_of_mem_face X hnext hr hx, orbitOf_eq_of_mem X.cmap.faceNext hx⟩
    rw [this]
    obtain ⟨H, hH, hrH⟩ := hhex r hr
    rw [X.cmap_face, X.hexesAreFaces H hH r hrH]
    exact (X.hexagon H hH).1.symm
  have hcardD : D'.card = R.card + Bd.card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      rw [mem_union, mD', mBd]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx hx'
      exact ((mBd x).1 hx').1 hx
  -- an orientation of the bonds of `R`
  set O' := X.cmap.orient.filter (· ∈ D') with hO'
  have mO' : ∀ x, x ∈ O' ↔ x ∈ X.cmap.orient ∧ x ∈ D' := fun x => by simp [hO']
  have hO'D : ∀ x ∈ O', x ∈ D' := fun x hx => ((mO' x).1 hx).2
  have hO'symm : ∀ x ∈ O', x.symm ∉ O' := by
    intro x hx hx'
    have h1 := ((mO' x).1 hx).1
    have h2 := ((mO' _).1 hx').1
    have : X.cmap.rev x ∈ X.cmap.orient := h2
    exact (X.cmap.rev_mem_orient x).1 this h1
  have hcardO : 2 * O'.card = D'.card := by
    have hU : D' = O' ∪ O'.image SimpleGraph.Dart.symm := by
      ext x
      rw [mem_union, mem_image, mO']
      constructor
      · intro hx
        by_cases ho : x ∈ X.cmap.orient
        · exact Or.inl ⟨ho, hx⟩
        · right
          refine ⟨x.symm, (mO' _).2 ⟨?_, (hD'symm x).2 hx⟩, SimpleGraph.Dart.symm_symm x⟩
          exact (X.cmap.rev_mem_orient x).2 ho
      · rintro (⟨-, hx⟩ | ⟨y, hy, rfl⟩)
        · exact hx
        · exact (hD'symm y).2 (hO'D y hy)
    have hdisj : Disjoint O' (O'.image SimpleGraph.Dart.symm) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
      exact hO'symm y hy (by simpa using hx)
    rw [hU, card_union_of_disjoint hdisj,
      card_image_of_injective _ SimpleGraph.Dart.symm_involutive.injective]
    ring
  -- the atoms of `R`
  set Vs := D'.image fun x : G.Dart => x.fst with hVs
  -- extension of a function on `O'` to an antisymmetric cochain
  let E : (O' → ℚ) →ₗ[ℚ] (G.Dart → ℚ) :=
    { toFun := fun a x => if hx : x ∈ O' then a ⟨x, hx⟩ else
          if hx' : x.symm ∈ O' then - a ⟨x.symm, hx'⟩ else 0
      map_add' := fun a b => by funext x; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r a => by
        funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have E_apply : ∀ a x, E a x = if hx : x ∈ O' then a ⟨x, hx⟩ else
      if hx' : x.symm ∈ O' then - a ⟨x.symm, hx'⟩ else 0 := fun a x => rfl
  have E_off : ∀ a x, x ∉ D' → E a x = 0 := by
    intro a x hx
    rw [E_apply, dite_eq_right_of_eq_false (eq_false (fun h => hx (hO'D x h))),
      dite_eq_right_of_eq_false (eq_false (fun h => hx ((hD'symm x).1 (hO'D _ h))))]
  have E_O : ∀ a (o : O'), E a o.1 = a o := by
    intro a o; rw [E_apply, dite_eq_left_of_eq_true (eq_true o.2)]
  have E_anti : ∀ a x, E a x.symm = - E a x := by
    intro a x
    by_cases hx : x ∈ O'
    · have := hO'symm x hx
      rw [E_apply, E_apply, dite_eq_right_of_eq_false (eq_false this),
        dite_eq_left_of_eq_true (eq_true hx)]
      simp only [SimpleGraph.Dart.symm_symm, dite_eq_left_of_eq_true (eq_true hx)]
    · by_cases hx' : x.symm ∈ O'
      · rw [E_apply, E_apply, dite_eq_left_of_eq_true (eq_true hx'),
          dite_eq_right_of_eq_false (eq_false hx), dite_eq_left_of_eq_true (eq_true hx'), neg_neg]
      · rw [E_apply, E_apply, dite_eq_right_of_eq_false (eq_false hx'),
          dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hx')]
        simp only [SimpleGraph.Dart.symm_symm, dite_eq_right_of_eq_false (eq_false hx), neg_zero]
  -- vertex sums
  let bd : (O' → ℚ) →ₗ[ℚ] (Vs → ℚ) :=
    { toFun := fun a v => ∑ x ∈ univ.filter (fun x : G.Dart => x.fst = v.1), E a x
      map_add' := fun a b => by funext v; simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by funext v; simp [map_smul, Finset.mul_sum] }
  have bd_apply : ∀ a v, bd a v = ∑ x ∈ univ.filter (fun x : G.Dart => x.fst = v.1), E a x :=
    fun a v => rfl
  have hsum : ∀ a, ∑ v : Vs, bd a v = 0 := by
    intro a
    simp only [bd_apply]
    rw [Finset.sum_coe_sort Vs (fun v => ∑ x ∈ univ.filter (fun x : G.Dart => x.fst = v), E a x)]
    have h1 : ∑ v ∈ Vs, ∑ x ∈ univ.filter (fun x : G.Dart => x.fst = v), E a x =
        ∑ v, ∑ x ∈ univ.filter (fun x : G.Dart => x.fst = v), E a x := by
      refine Finset.sum_subset (subset_univ _) fun v _ hv => ?_
      refine Finset.sum_eq_zero fun x hx => E_off a x fun hxD => hv ?_
      rw [← (mem_filter.1 hx).2]; exact mem_image_of_mem _ hxD
    rw [h1, Finset.sum_fiberwise]
    have h2 := sum_dart_symm (E a)
    simp only [E_anti, Finset.sum_neg_distrib] at h2
    linarith
  obtain ⟨x₀, hx₀⟩ := hRne
  have hv₀ : x₀.fst ∈ Vs := mem_image_of_mem _ (hRD _ hx₀)
  have hrange : LinearMap.range bd ≠ ⊤ := by
    intro htop
    have hmem : (fun v : Vs => if v = ⟨x₀.fst, hv₀⟩ then (1 : ℚ) else 0) ∈ LinearMap.range bd := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := hmem
    have := hsum a
    rw [ha, Finset.sum_ite_eq' univ] at this
    simp at this
  have hdim1 : finrank ℚ (LinearMap.range bd) < Vs.card := by
    have := Submodule.finrank_lt hrange
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  -- functions on the faces of `R`
  let hextL : (RF → ℚ) →ₗ[ℚ] (X.cmap.faces → ℚ) :=
    { toFun := fun g f => if hf : f.1 ∈ RF then g ⟨f.1, hf⟩ else 0
      map_add' := fun a b => by funext f; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r a => by
        funext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let Γ : (RF → ℚ) →ₗ[ℚ] (O' → ℚ) :=
    LinearMap.funLeft ℚ ℚ (Subtype.val : O' → G.Dart) ∘ₗ X.cmap.cob ∘ₗ hextL
  have hker : LinearMap.ker bd ≤ LinearMap.range Γ := by
    intro a ha
    rw [LinearMap.mem_ker] at ha
    have hcl : X.cmap.IsClosed (E a) := by
      refine ⟨fun x => ?_, fun d => ?_⟩
      · rw [X.cmap_rev]; exact E_anti a x
      · rw [X.cmap_vert]
        by_cases hd : d.fst ∈ Vs
        · have := congrFun ha ⟨d.fst, hd⟩
          rw [bd_apply] at this
          exact this
        · refine Finset.sum_eq_zero fun x hx => E_off a x fun hxD => hd ?_
          rw [← (mem_filter.1 hx).2]; exact mem_image_of_mem _ hxD
    obtain ⟨h, hh⟩ := X.exact hcl
    have hoff : ∀ x, x ∉ D' → X.cmap.cob h x = 0 := fun x hx => by rw [hh]; exact E_off a x hx
    have hB := hconst h hoff
    set h₀ := h ⟨X.cmap.face y₀, X.cmap.face_mem _⟩ with hh₀
    let ht : X.cmap.faces → ℚ := fun f => if f.1 ∈ RF then h₀ else h f
    have hht : X.cmap.cob ht = 0 := by
      funext x
      simp only [CMap.cob_apply, Pi.zero_apply, ht, X.cmap_rev, face_RF]
      by_cases hx : x ∈ R <;> by_cases hxs : x.symm ∈ R <;> simp only [hx, hxs, ite_true, ite_false]
      · ring
      · have := hB y₀ hy₀ x.symm ((mBd _).2 ⟨hxs, by rwa [SimpleGraph.Dart.symm_symm]⟩)
        rw [← this]; ring
      · have := hB y₀ hy₀ x ((mBd _).2 ⟨hx, hxs⟩)
        rw [← this]; ring
      · have := hoff x (by rw [mD']; tauto)
        rw [CMap.cob_apply] at this
        exact this
    have hconst' : ∀ x, x ∉ R → h ⟨X.cmap.face x, X.cmap.face_mem _⟩ = h₀ := by
      intro x hx
      have := X.cmap.cob_eq_zero_const X.cmap_connected hht x y₀
      simp only [ht, face_RF, hx, ((mBd y₀).1 hy₀).1, ite_false] at this
      exact this
    have hRFf : ∀ f ∈ RF, f ∈ X.cmap.faces := by
      intro f hf
      obtain ⟨r, -, e⟩ := mem_image.1 hf
      rw [← e]; exact X.cmap.face_mem r
    refine ⟨fun f => h ⟨f.1, hRFf f.1 f.2⟩ - h₀, ?_⟩
    have hg : hextL (fun f => h ⟨f.1, hRFf f.1 f.2⟩ - h₀) = fun f => h f - h₀ := by
      funext f
      show (if hf : f.1 ∈ RF then h ⟨f.1, hRFf f.1 hf⟩ - h₀ else 0) = h f - h₀
      split_ifs with hf
      · rfl
      · obtain ⟨d, hd⟩ := (mem_orbits _).1 f.2
        have hdR : d ∉ R := by
          rw [← face_RF]; intro h'; apply hf; rw [← hd]; exact h'
        have e : f = ⟨X.cmap.face d, X.cmap.face_mem d⟩ := Subtype.ext hd.symm
        rw [e, hconst' d hdR, sub_self]
    funext o
    show X.cmap.cob (hextL _) o.1 = a o
    rw [hg, CMap.cob_apply]
    have := congrFun hh o.1
    rw [CMap.cob_apply] at this
    rw [← E_O a o, ← this]; ring
  have hdim2 := LinearMap.finrank_range_add_finrank_ker bd
  have hdim3 := Submodule.finrank_mono hker
  have hdim4 := LinearMap.finrank_range_le Γ
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hdim2 hdim4
  -- atoms have at most three bonds
  have hdeg : 3 * Vs.card ≤ D'.card + Bd.card := by
    have e1 : D'.card = ∑ v ∈ Vs, (D'.filter fun x => x.fst = v).card :=
      card_eq_sum_card_image (fun x : G.Dart => x.fst) D'
    have e2 : Bd.card = ∑ v ∈ Vs, (Bd.filter fun y => y.snd = v).card := by
      refine card_eq_sum_card_fiberwise fun y hy => ?_
      have := hRD _ ((mBd y).1 hy).2
      exact mem_image_of_mem (fun x : G.Dart => x.fst) this
    rw [e1, e2, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨d, hdD, rfl⟩ := mem_image.1 hv
    by_cases hall : ∀ x : G.Dart, x.fst = d.fst → x ∈ R
    · have h3 := X.degree_three_of_hexes (fun x hx => hhex x (hall x hx))
      have hsub : (univ.filter fun x : G.Dart => x.fst = d.fst) ⊆
          D'.filter (fun x => x.fst = d.fst) := by
        intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨hRD _ (hall x hx.2), hx.2⟩
      have := card_le_card hsub
      rw [G.dart_fst_fiber_card_eq_degree, h3] at this
      omega
    · push Not at hall
      obtain ⟨x₁, hx₁, hx₁R⟩ := hall
      obtain ⟨e, he, heR⟩ : ∃ e : G.Dart, e.fst = d.fst ∧ e ∈ R := by
        rcases (mD' d).1 hdD with h | h
        · exact ⟨d, rfl, h⟩
        · exact ⟨X.rot d, X.rot_fst d, by rw [hrot_symm, hnext]; exact h⟩
      obtain ⟨e', he', he'R, hre'⟩ : ∃ e' : G.Dart, e'.fst = d.fst ∧ e' ∈ R ∧ X.rot e' ∉ R := by
        by_contra hno
        push Not at hno
        apply hx₁R
        obtain ⟨i, -, hi⟩ := (sameCycle_iff_exists_pow_lt X.rot e).1
          ((X.toHexSystem.sameCycle_iff).2 (he.trans hx₁.symm))
        rw [← hi]
        clear hi
        induction i with
        | zero => simpa using heR
        | succ i ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hno _ (by rw [X.toHexSystem.rot_pow_fst]; exact he) ih
      have hb : e'.symm ∈ Bd.filter fun y => y.snd = d.fst := by
        rw [mem_filter, mBd, SimpleGraph.Dart.symm_symm]
        exact ⟨⟨fun h => hre' (by rw [hrot_symm, hnext]; exact h), he'R⟩, he'⟩
      have hp : X.rot.symm e' ∈ D'.filter fun x => x.fst = d.fst := by
        rw [mem_filter, mD']
        refine ⟨Or.inr ?_, ?_⟩
        · have : (X.rot.symm e').symm = X.prev e' := rfl
          rw [this, prev_mem_iff X hnext]; exact he'R
        · have := X.rot_fst (X.rot.symm e')
          rw [Equiv.apply_symm_apply] at this
          rw [← this, he']
      have he'D : e' ∈ D'.filter fun x => x.fst = d.fst := by
        rw [mem_filter]; exact ⟨hRD _ he'R, he'⟩
      have hne : X.rot.symm e' ≠ e' := by
        intro h
        apply X.rot_ne e'
        conv_lhs => rw [← h]
        exact Equiv.apply_symm_apply _ _
      have c1 : 1 < (D'.filter fun x => x.fst = d.fst).card :=
        Finset.one_lt_card.2 ⟨_, hp, _, he'D, hne⟩
      have c2 : 0 < (Bd.filter fun y => y.snd = d.fst).card := card_pos.2 ⟨_, hb⟩
      omega
  omega

end Skeleton

end ClarFries
