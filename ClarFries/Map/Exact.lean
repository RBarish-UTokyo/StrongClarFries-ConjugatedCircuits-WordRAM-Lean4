module

public import ClarFries.Map.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Closed cochains are coboundaries

For a connected combinatorial map `M`, a *cochain* is a function `c : D → ℚ`. It is *closed* if
it is antisymmetric (`c (rev d) = - c d`) and sums to zero over the darts of every vertex. The
*coboundary* of a function `h` on faces is `d ↦ h (face d) - h (face (rev d))`; it is closed.

`CMap.exact`: if `#V + #F + k = #E + 2` and `L` is a linear map to `ℚ^k` that vanishes on
coboundaries and is onto when restricted to closed cochains, then every closed cochain killed by
`L` is a coboundary. For `k = 0` this is the case of the sphere. The proof is a dimension count.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset Module

variable {D : Type*} [Fintype D] [DecidableEq D]

namespace CMap

variable (M : CMap D)

/-! ### Orientation: one dart of each edge -/

/-- A set of darts containing exactly one of `d` and `rev d` for every `d`. -/
noncomputable def orient : Finset D :=
  by classical exact {d | Fintype.equivFin D d < Fintype.equivFin D (M.rev d)}

theorem mem_orient (d : D) :
    d ∈ M.orient ↔ Fintype.equivFin D d < Fintype.equivFin D (M.rev d) := by
  classical
  simp [orient]

theorem rev_mem_orient (d : D) : M.rev d ∈ M.orient ↔ d ∉ M.orient := by
  rw [mem_orient, mem_orient, rev_rev', not_lt]
  have hne : Fintype.equivFin D d ≠ Fintype.equivFin D (M.rev d) := by
    intro h
    exact M.rev_ne d ((Fintype.equivFin D).injective h).symm
  constructor
  · intro h; exact h.le
  · intro h; exact lt_of_le_of_ne h (Ne.symm hne)

theorem card_orient : 2 * M.orient.card = Fintype.card D := by
  classical
  have h1 : (M.orient.image M.rev) = M.orientᶜ := by
    ext d
    simp only [mem_image, mem_compl]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun h => (M.rev_mem_orient x).1 h hx
    · intro hd
      refine ⟨M.rev d, ?_, M.rev_rev' d⟩
      exact (M.rev_mem_orient d).2 hd
  have h2 : (M.orient.image M.rev).card = M.orient.card :=
    Finset.card_image_of_injective _ M.rev.injective
  have h3 := Finset.card_add_card_compl M.orient
  rw [← h1, h2] at h3
  omega

/-! ### Cochains -/

/-- The antisymmetric extension of a function on the orientation. -/
noncomputable def ext : (M.orient → ℚ) →ₗ[ℚ] (D → ℚ) where
  toFun c d := if h : d ∈ M.orient then c ⟨d, h⟩ else
    - c ⟨M.rev d, (M.rev_mem_orient d).2 h⟩
  map_add' a b := by
    funext d
    by_cases h : d ∈ M.orient <;> simp [h]; ring
  map_smul' r a := by
    funext d
    by_cases h : d ∈ M.orient <;> simp [h]

/-- Restriction to the orientation. -/
noncomputable def restr : (D → ℚ) →ₗ[ℚ] (M.orient → ℚ) where
  toFun c e := c e.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `c` is antisymmetric. -/
def Antisymm (c : D → ℚ) : Prop := ∀ d, c (M.rev d) = - c d

theorem ext_restr {c : D → ℚ} (hc : M.Antisymm c) : M.ext (M.restr c) = c := by
  funext d
  by_cases h : d ∈ M.orient
  · simp [ext, restr, h]
  · simp [ext, restr, h, hc d]

theorem ext_antisymm (c : M.orient → ℚ) : M.Antisymm (M.ext c) := by
  intro d
  by_cases h : d ∈ M.orient
  · have h' : M.rev d ∉ M.orient := fun h' => ((M.rev_mem_orient d).1 h') h
    simp [ext, h, h', M.rev_rev']
  · have h' : M.rev d ∈ M.orient := (M.rev_mem_orient d).2 h
    simp [ext, h, h']

theorem restr_ext (c : M.orient → ℚ) : M.restr (M.ext c) = c := by
  funext e
  simp [ext, restr, e.2]

/-- The sum of `c` over the darts of every vertex. -/
noncomputable def bdry : (D → ℚ) →ₗ[ℚ] (M.vertices → ℚ) where
  toFun c O := ∑ x ∈ O.1, c x
  map_add' a b := by funext O; simp [Finset.sum_add_distrib]
  map_smul' r a := by funext O; simp [Finset.mul_sum]

/-- A closed cochain: antisymmetric, summing to zero around every vertex. -/
def IsClosed (c : D → ℚ) : Prop := M.Antisymm c ∧ ∀ d, ∑ x ∈ M.vert d, c x = 0

theorem bdry_eq_zero_iff (c : D → ℚ) : M.bdry c = 0 ↔ ∀ d, ∑ x ∈ M.vert d, c x = 0 := by
  constructor
  · intro h d
    have := congrFun h ⟨M.vert d, M.vert_mem d⟩
    simpa [bdry] using this
  · intro h
    funext O
    obtain ⟨d, hd⟩ := (mem_orbits _).1 O.2
    simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    rw [← hd]
    exact h d

/-- The coboundary of a function on faces. -/
noncomputable def cob : (M.faces → ℚ) →ₗ[ℚ] (D → ℚ) where
  toFun h d := h ⟨M.face d, M.face_mem d⟩ - h ⟨M.face (M.rev d), M.face_mem _⟩
  map_add' a b := by funext d; simp; ring
  map_smul' r a := by funext d; simp; ring

theorem cob_apply (h : M.faces → ℚ) (d : D) :
    M.cob h d = h ⟨M.face d, M.face_mem d⟩ - h ⟨M.face (M.rev d), M.face_mem _⟩ := rfl

theorem cob_isClosed (h : M.faces → ℚ) : M.IsClosed (M.cob h) := by
  refine ⟨fun d => by simp [cob_apply, M.rev_rev'], fun d => ?_⟩
  simp only [cob_apply, Finset.sum_sub_distrib]
  have : ∑ x ∈ M.vert d, h ⟨M.face (M.rev x), M.face_mem _⟩ =
      ∑ x ∈ M.vert d, h ⟨M.face (M.rot x), M.face_mem _⟩ := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [M.face_rot]
  rw [this, vert, sum_orbitOf_comp M.rot d (fun x => h ⟨M.face x, M.face_mem _⟩)]
  ring

/-! ### Dimension counts -/

/-- Functions on the vertices with total sum zero. -/
noncomputable def sumZero : Submodule ℚ (M.vertices → ℚ) :=
  LinearMap.ker (∑ O : M.vertices, LinearMap.proj O)

theorem mem_sumZero (p : M.vertices → ℚ) : p ∈ M.sumZero ↔ ∑ O, p O = 0 := by
  simp [sumZero]

theorem finrank_sumZero (hne : M.vertices.Nonempty) :
    finrank ℚ M.sumZero + 1 = M.vertices.card := by
  classical
  simp only [sumZero]
  set f : (M.vertices → ℚ) →ₗ[ℚ] ℚ := ∑ O : M.vertices, LinearMap.proj O
  have hsurj : LinearMap.range f = ⊤ := by
    obtain ⟨O, hO⟩ := hne
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨Pi.single ⟨O, hO⟩ r, ?_⟩
    simp [f, Finset.sum_apply, Pi.single_apply]
  have := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top, finrank_self] at this
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  change finrank ℚ (LinearMap.ker f) + 1 = _
  omega

/-- The indicator of the vertex of `d`, minus that of the vertex of `rev d`, is a boundary. -/
theorem single_sub_single_mem_range (d : D) :
    Pi.single ⟨M.vert d, M.vert_mem d⟩ (1 : ℚ) -
        Pi.single ⟨M.vert (M.rev d), M.vert_mem _⟩ (1 : ℚ) ∈
      LinearMap.range (M.bdry ∘ₗ M.ext) := by
  classical
  refine ⟨M.restr (Pi.single d 1 - Pi.single (M.rev d) 1), ?_⟩
  have hanti : M.Antisymm (Pi.single d 1 - Pi.single (M.rev d) 1 : D → ℚ) := by
    intro x
    by_cases h1 : x = d
    · subst h1
      simp [M.rev_ne x, (M.rev_ne x).symm]
    · by_cases h2 : x = M.rev d
      · subst h2
        simp [M.rev_rev', M.rev_ne d, (M.rev_ne d).symm]
      · have h3 : M.rev x ≠ d := fun h => h2 (by rw [← h, M.rev_rev'])
        have h4 : M.rev x ≠ M.rev d := fun h => h1 (M.rev.injective h)
        simp [h1, h2, h3, h4]
  simp only [LinearMap.coe_comp, Function.comp_apply, M.ext_restr hanti]
  funext O
  obtain ⟨e, he⟩ := (mem_orbits _).1 O.2
  simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Finset.sum_sub_distrib,
    Finset.sum_pi_single']
  have key : ∀ y : D, (y ∈ O.1 ↔ (⟨M.vert y, M.vert_mem y⟩ : M.vertices) = O) := by
    intro y
    rw [Subtype.ext_iff]
    simp only
    rw [← he, vert]
    constructor
    · intro hy; exact orbitOf_eq_of_mem _ hy
    · intro hy; rw [← hy]; exact self_mem_orbitOf _ y
  have e : ∀ y : D, (if y ∈ (O : Finset D) then (1 : ℚ) else 0) =
      (Pi.single (⟨M.vert y, M.vert_mem y⟩ : M.vertices) (1 : ℚ) : M.vertices → ℚ) O := by
    intro y
    by_cases h : y ∈ (O : Finset D)
    · simp only [h, ↓reduceIte]
      rw [← (key y).1 h, Pi.single_eq_same]
    · simp only [h, ↓reduceIte]
      rw [Pi.single_eq_of_ne]
      intro h'; exact h ((key y).2 h'.symm)
  rw [e d, e (M.rev d)]

theorem sumZero_le_range (hc : M.Connected) :
    M.sumZero ≤ LinearMap.range (M.bdry ∘ₗ M.ext) := by
  classical
  set R := LinearMap.range (M.bdry ∘ₗ M.ext)
  -- differences of vertex indicators along connections lie in the range
  have hdiff : ∀ d d' : D, Pi.single ⟨M.vert d, M.vert_mem d⟩ (1 : ℚ) -
      Pi.single ⟨M.vert d', M.vert_mem d'⟩ (1 : ℚ) ∈ R := by
    intro d d'
    induction hc d d' with
    | refl => simp
    | @tail a b _ hab ih =>
      rcases hab with rfl | rfl
      · simpa using ih
      · have := R.add_mem ih (M.single_sub_single_mem_range a)
        simpa using this
  intro p hp
  rw [mem_sumZero] at hp
  rcases isEmpty_or_nonempty D with hD | ⟨⟨dd⟩⟩
  · have : p = 0 := by
      funext O
      obtain ⟨d, _⟩ := (mem_orbits _).1 O.2
      exact (hD.false d).elim
    rw [this]; exact R.zero_mem
  obtain ⟨O0, hO0⟩ : M.vertices.Nonempty := ⟨_, M.vert_mem dd⟩
  obtain ⟨d0, hd0⟩ := (mem_orbits _).1 hO0
  have hp' : p = ∑ O : M.vertices, p O • (Pi.single O (1 : ℚ) - Pi.single ⟨O0, hO0⟩ 1) := by
    funext O'
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hp, zero_mul, sub_zero, Finset.sum_eq_single O']
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [hp']
  refine R.sum_mem fun O _ => R.smul_mem _ ?_
  obtain ⟨d, hd⟩ := (mem_orbits _).1 O.2
  have := hdiff d d0
  have e1 : (⟨M.vert d, M.vert_mem d⟩ : M.vertices) = O := Subtype.ext hd
  have e2 : (⟨M.vert d0, M.vert_mem d0⟩ : M.vertices) = ⟨O0, hO0⟩ := Subtype.ext hd0
  rwa [e1, e2] at this

/-- A function on faces with zero coboundary is constant. -/
theorem cob_eq_zero_const (hc : M.Connected) {h : M.faces → ℚ} (h0 : M.cob h = 0) (d d' : D) :
    h ⟨M.face d, M.face_mem d⟩ = h ⟨M.face d', M.face_mem d'⟩ := by
  induction hc d d' with
  | refl => rfl
  | @tail a b _ hab ih =>
    have ha := congrFun h0 a
    simp only [cob_apply, Pi.zero_apply, sub_eq_zero] at ha
    rcases hab with rfl | rfl
    · rw [ih, ha]
      congr 2
      exact (M.face_rot a).symm
    · rw [ih, ha]

theorem finrank_ker_cob_le (hc : M.Connected) : finrank ℚ (LinearMap.ker M.cob) ≤ 1 := by
  rcases isEmpty_or_nonempty D with hD | ⟨⟨d0⟩⟩
  · have : Subsingleton (M.faces → ℚ) := by
      refine ⟨fun a b => funext fun O => ?_⟩
      obtain ⟨d, _⟩ := (mem_orbits _).1 O.2
      exact (hD.false d).elim
    have := finrank_zero_of_subsingleton (R := ℚ) (M := LinearMap.ker M.cob)
    omega
  refine finrank_le_one ⟨fun _ => 1, ?_⟩ fun w => ⟨w.1 ⟨M.face d0, M.face_mem d0⟩, ?_⟩
  · funext d; simp [cob_apply]
  · apply Subtype.ext
    funext O
    obtain ⟨d, hd⟩ := (mem_orbits _).1 O.2
    have := M.cob_eq_zero_const hc (LinearMap.mem_ker.1 w.2) d0 d
    have e : (⟨M.face d, M.face_mem d⟩ : M.faces) = O := Subtype.ext hd
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [this, e]

/-- **Exactness.** In a connected map with `#V + #F + k = #E + 2`, a closed cochain killed by a
linear map `L : (D → ℚ) → ℚ^k` that vanishes on coboundaries and maps the closed cochains onto
`ℚ^k` is a coboundary. -/
theorem exact (hc : M.Connected) {k : ℕ} (L : (D → ℚ) →ₗ[ℚ] (Fin k → ℚ))
    (hL : ∀ h, L (M.cob h) = 0) (hsurj : ∀ y, ∃ c, M.IsClosed c ∧ L c = y)
    (heuler : M.vertices.card + M.faces.card + k = M.orient.card + 2)
    {c : D → ℚ} (hcl : M.IsClosed c) (hLc : L c = 0) : ∃ h, M.cob h = c := by
  classical
  set B := LinearMap.ker (M.bdry ∘ₗ M.ext)
  set K := B ⊓ LinearMap.ker (L ∘ₗ M.ext)
  set R := LinearMap.range (M.restr ∘ₗ M.cob)
  have hext_cob : ∀ h, M.ext (M.restr (M.cob h)) = M.cob h :=
    fun h => M.ext_restr (M.cob_isClosed h).1
  -- the coboundaries lie in `K`
  have hRK : R ≤ K := by
    rintro _ ⟨h, rfl⟩
    refine ⟨?_, ?_⟩
    · show (M.bdry ∘ₗ M.ext) (M.restr (M.cob h)) = 0
      simp only [LinearMap.coe_comp, Function.comp_apply, hext_cob]
      exact (M.bdry_eq_zero_iff _).2 (M.cob_isClosed h).2
    · show (L ∘ₗ M.ext) (M.restr (M.cob h)) = 0
      simp only [LinearMap.coe_comp, Function.comp_apply, hext_cob, hL]
  -- `finrank R ≥ F - 1`
  have hR : M.faces.card ≤ finrank ℚ R + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (M.restr ∘ₗ M.cob)
    have h2 : LinearMap.ker (M.restr ∘ₗ M.cob) = LinearMap.ker M.cob := by
      ext h
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply]
      constructor
      · intro h0; rw [← hext_cob, h0, map_zero]
      · intro h0; rw [h0, map_zero]
    rw [h2, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    change finrank ℚ R + _ = _ at h1
    have := M.finrank_ker_cob_le hc
    omega
  -- `finrank B ≤ E - V + 1`
  have hB : finrank ℚ B + M.vertices.card ≤ M.orient.card + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (M.bdry ∘ₗ M.ext)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    change _ + finrank ℚ B = _ at h1
    rcases isEmpty_or_nonempty D with hD | ⟨⟨d0⟩⟩
    · have : M.vertices.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro O hO
        obtain ⟨d, _⟩ := (mem_orbits _).1 hO
        exact hD.false d
      omega
    have h2 := M.finrank_sumZero ⟨_, M.vert_mem d0⟩
    have h3 := Submodule.finrank_mono (M.sumZero_le_range hc)
    omega
  -- `finrank K ≤ finrank B - k`
  have hK : finrank ℚ K + k ≤ finrank ℚ B := by
    set f := (L ∘ₗ M.ext).domRestrict B
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 : LinearMap.range f = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      obtain ⟨c', hc', rfl⟩ := hsurj y
      refine ⟨⟨M.restr c', ?_⟩, ?_⟩
      · show (M.bdry ∘ₗ M.ext) (M.restr c') = 0
        simp only [LinearMap.coe_comp, Function.comp_apply, M.ext_restr hc'.1]
        exact (M.bdry_eq_zero_iff _).2 hc'.2
      · simp [f, M.ext_restr hc'.1]
    have h3 : finrank ℚ (LinearMap.ker f) = finrank ℚ K := by
      rw [← Submodule.finrank_map_subtype_eq, LinearMap.ker_domRestrict,
        Submodule.map_comap_subtype]
    rw [h2, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, h3] at h1
    omega
  have hEq : R = K := Submodule.eq_of_le_of_finrank_le hRK (by omega)
  have hcK : M.restr c ∈ K := by
    refine ⟨?_, ?_⟩
    · show (M.bdry ∘ₗ M.ext) (M.restr c) = 0
      simp only [LinearMap.coe_comp, Function.comp_apply, M.ext_restr hcl.1]
      exact (M.bdry_eq_zero_iff _).2 hcl.2
    · show (L ∘ₗ M.ext) (M.restr c) = 0
      simp only [LinearMap.coe_comp, Function.comp_apply, M.ext_restr hcl.1, hLc]
  rw [← hEq] at hcK
  obtain ⟨h, hh⟩ := hcK
  refine ⟨h, ?_⟩
  rw [← hext_cob, ← M.ext_restr hcl.1]
  exact congrArg M.ext hh

/-- On a torus (`#V + #F = #E`) some closed cochain is not a coboundary. -/
theorem exists_closed_not_cob [Nonempty D]
    (heuler : M.vertices.card + M.faces.card = M.orient.card) :
    ∃ c, M.IsClosed c ∧ ∀ h, M.cob h ≠ c := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨d0⟩ := ‹Nonempty D›
  set B := LinearMap.ker (M.bdry ∘ₗ M.ext)
  set R := LinearMap.range (M.restr ∘ₗ M.cob)
  -- every closed cochain is a coboundary
  have hBR : B ≤ R := by
    intro c hc'
    have hcl : M.IsClosed (M.ext c) := by
      refine ⟨M.ext_antisymm c, (M.bdry_eq_zero_iff _).1 ?_⟩
      have := LinearMap.mem_ker.1 hc'
      simpa using this
    obtain ⟨h, hh⟩ := hall _ hcl
    exact ⟨h, by simp [hh, restr_ext]⟩
  -- `finrank B ≥ E - V + 1`
  have hB : M.orient.card + 1 ≤ finrank ℚ B + M.vertices.card := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (M.bdry ∘ₗ M.ext)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    change _ + finrank ℚ B = _ at h1
    have h2 := M.finrank_sumZero ⟨_, M.vert_mem d0⟩
    have h3 : LinearMap.range (M.bdry ∘ₗ M.ext) ≤ M.sumZero := by
      rintro _ ⟨c, rfl⟩
      rw [mem_sumZero]
      show ∑ O : M.vertices, ∑ x ∈ O.1, M.ext c x = 0
      rw [Finset.sum_coe_sort M.vertices (fun O => ∑ x ∈ O, M.ext c x)]
      rw [vertices, sum_orbits_sum]
      have ha : ∀ d, M.ext c (M.rev d) = - M.ext c d := M.ext_antisymm c
      have : ∑ x, M.ext c x = ∑ x, M.ext c (M.rev x) :=
        (Equiv.sum_comp M.rev (M.ext c)).symm
      simp only [ha, Finset.sum_neg_distrib] at this
      linarith
    have h4 := Submodule.finrank_mono h3
    omega
  -- `finrank R ≤ F - 1`
  have hR : finrank ℚ R + 1 ≤ M.faces.card := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (M.restr ∘ₗ M.cob)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    change finrank ℚ R + _ = _ at h1
    have hne : LinearMap.ker (M.restr ∘ₗ M.cob) ≠ ⊥ := by
      intro hbot
      have hmem : (fun _ => (1 : ℚ)) ∈ LinearMap.ker (M.restr ∘ₗ M.cob) := by
        simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply]
        funext e; simp [restr, cob_apply]
      rw [hbot, Submodule.mem_bot] at hmem
      have := congrFun hmem ⟨M.face d0, M.face_mem d0⟩
      simp at this
    have : finrank ℚ (LinearMap.ker (M.restr ∘ₗ M.cob)) ≠ 0 := fun h0 =>
      hne (Submodule.finrank_eq_zero.1 h0)
    omega
  have := Submodule.finrank_mono hBR
  omega

/-- **Exactness on the sphere** (`k = 0`). -/
theorem exact_sphere (hc : M.Connected)
    (heuler : M.vertices.card + M.faces.card = M.orient.card + 2)
    {c : D → ℚ} (hcl : M.IsClosed c) : ∃ h, M.cob h = c := by
  refine M.exact hc (k := 0) 0 (fun _ => rfl) (fun y => ⟨0, ?_, Subsingleton.elim _ _⟩)
    (by simpa using heuler) hcl (Subsingleton.elim _ _)
  refine ⟨fun d => by simp, fun d => by simp⟩

end CMap

end ClarFries
