module

public import ClarFries.Plane.Parity
public import ClarFries.Core.Heights

/-!
# Signed heights on a skeleton

Fix perfect matchings `M` and `F` of a skeleton in which no conjugated circuit encloses a defect.
A dart *reaches* the outer face if it is joined to it by steps that do not cross a bond on which
`M` and `F` differ; a *wall* is a bond on which they differ or one of whose sides does not reach.
The walls form a 2-colourable graph (`Skeleton.colorable_two`), with colouring `χ = ±1`, and the
cochain `χ(x.fst) ([x ∈ M] - [x ∈ F])` is closed, hence the coboundary of an integer function
`k` on faces vanishing on the outer face (`Skeleton.exact`). The signed height is
`Δ x = χ(x.fst) k(x)` (`Skeleton.Pot`).

The upward step: if `k` has a positive value, a face where `k` is maximal is a hexagon on which `M`
alternates with `χ (2[x ∈ M] - 1) > 0`, unless every such face has a dart leading to another
such face; a closed chain of these crossings is ruled out by dual exactness
(`Skeleton.exact_dual`), weighing each dart by `(χ(x.fst) - χ(x.snd)) (1 - 3[x ∈ M])`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem ind_zero_or_one (M : G.Subgraph) (x : G.Dart) : ind M x = 0 ∨ ind M x = 1 := by
  unfold ind; split_ifs <;> simp

theorem ind_eq_of_iff {M F : G.Subgraph} {x : G.Dart}
    (h : M.Adj x.fst x.snd ↔ F.Adj x.fst x.snd) : ind M x = ind F x := by
  unfold ind
  by_cases h1 : M.Adj x.fst x.snd
  · simp [h1, h.1 h1]
  · have h2 : ¬ F.Adj x.fst x.snd := fun h2 => h1 (h.2 h2)
    simp [h1, h2]

theorem iff_of_ind_eq {M F : G.Subgraph} {x : G.Dart} (h : ind M x = ind F x) :
    M.Adj x.fst x.snd ↔ F.Adj x.fst x.snd := by
  unfold ind at h
  by_cases h1 : M.Adj x.fst x.snd <;> by_cases h2 : F.Adj x.fst x.snd <;> simp_all

theorem sum_ind_fiber {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) :
    ∑ x ∈ (univ.filter fun x : G.Dart => x.fst = v), ind M x = 1 := by
  obtain ⟨x₀, h0, hd⟩ := exists_dbl hM v
  rw [Finset.sum_eq_single_of_mem x₀ (by simp [h0])]
  · exact ind_eq_one.2 hd
  · intro y hy hne
    rw [ind_eq_zero]
    intro hy'
    exact hne (eq_of_dbl hM ((mem_filter.1 hy).2.trans h0.symm) hy' hd)

theorem dart_symm_fst (x : G.Dart) : x.symm.fst = x.snd := rfl

theorem dart_symm_snd (x : G.Dart) : x.symm.snd = x.fst := rfl

theorem sum_dart_symm {β : Type*} [AddCommMonoid β] (f : G.Dart → β) :
    ∑ x : G.Dart, f x.symm = ∑ x, f x :=
  Fintype.sum_equiv (dartReverse G) _ _ (fun _ => rfl)

theorem symm_eq_iff {x y : G.Dart} : y = x.symm ↔ y.symm = x := by
  constructor
  · rintro rfl; exact SimpleGraph.Dart.symm_symm x
  · rintro rfl; exact (SimpleGraph.Dart.symm_symm y).symm

theorem apply_eq_of_sameCycle {D : Type*} [Fintype D] [DecidableEq D] {β : Type*}
    {σ : Equiv.Perm D} {f : D → β} (hf : ∀ x, f (σ x) = f x) {x y : D} (h : σ.SameCycle x y) :
    f y = f x := by
  obtain ⟨i, -, rfl⟩ := (sameCycle_iff_exists_pow_lt σ x).1 h
  clear h
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]

namespace Skeleton

variable (X : Skeleton G)

theorem outer_nonempty : X.outer.Nonempty := by
  have hm := X.outer_mem
  simp only [faces, mem_image] at hm
  obtain ⟨d, -, hd⟩ := hm
  exact ⟨d, by rw [← hd, faceOf_eq_orbitOf]; exact self_mem_orbitOf _ d⟩

theorem sameCycle_of_mem_outer {e e' : G.Dart} (he : e ∈ X.outer) (he' : e' ∈ X.outer) :
    X.next.SameCycle e e' := by
  have h1 := X.faceOf_eq_of_mem_faces X.outer_mem he
  have h2 := X.faceOf_eq_of_mem_faces X.outer_mem he'
  rw [faceOf_eq_orbitOf] at h1 h2
  have := (orbitOf_eq_iff _).1 (h1.trans h2.symm)
  exact this

theorem not_mem_hex_of_mem_outer {e : G.Dart} (he : e ∈ X.outer) :
    ∀ H ∈ X.hexes, e ∉ H := by
  intro H hH heH
  have h1 := X.hexesAreFaces H hH e heH
  have h2 := X.faceOf_eq_of_mem_faces X.outer_mem he
  exact X.outer_not_hex (h2 ▸ h1 ▸ hH)

variable (M F : G.Subgraph)

/-- The dart `x` reaches the outer face without crossing a bond on which `M` and `F` differ. -/
def Reaches (x : G.Dart) : Prop := ∃ e ∈ X.outer, Relation.ReflTransGen (X.Step M F) x e

/-- A wall: a bond on which `M` and `F` differ, or with a side that does not reach the outer
face. -/
def Wall (x : G.Dart) : Prop := ind M x ≠ ind F x ∨ ¬ X.Reaches M F x ∨ ¬ X.Reaches M F x.symm

variable {X M F}

theorem wall_symm (x : G.Dart) : X.Wall M F x.symm ↔ X.Wall M F x := by
  simp only [Wall, ind_symm, SimpleGraph.Dart.symm_symm]
  tauto

theorem Reaches.head {a b : G.Dart} (hab : X.Step M F a b) (hb : X.Reaches M F b) :
    X.Reaches M F a := by
  obtain ⟨e, he, hbe⟩ := hb
  exact ⟨e, he, Relation.ReflTransGen.head hab hbe⟩

theorem reaches_of_mem_outer {e : G.Dart} (he : e ∈ X.outer) : X.Reaches M F e :=
  ⟨e, he, Relation.ReflTransGen.refl⟩

theorem not_wall {x : G.Dart} (h : ¬ X.Wall M F x) :
    ind M x = ind F x ∧ X.Reaches M F x ∧ X.Reaches M F x.symm := by
  simp only [Wall, not_or, not_not] at h
  exact h

theorem wall_of_not_reaches {x : G.Dart} (h : ¬ X.Reaches M F x) : X.Wall M F x :=
  Or.inr (Or.inl h)

/-- Reaching the outer face by steps that cross no wall. -/
theorem reaches_openStep {x : G.Dart} (hx : X.Reaches M F x) :
    ∃ e ∈ X.outer, Relation.ReflTransGen (X.OpenStep (X.Wall M F)) x e := by
  obtain ⟨e, he, hxe⟩ := hx
  refine ⟨e, he, ?_⟩
  induction hxe using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a b hab hbe ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rcases hab with h | ⟨h, hiff⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      simp only [Wall, not_or, not_not]
      refine ⟨ind_eq_of_iff hiff, ⟨e, he, Relation.ReflTransGen.head (Or.inr ⟨h, hiff⟩) hbe⟩,
        ⟨e, he, h ▸ hbe⟩⟩

variable (hU : X.Unenclosed) (hM : M.IsPerfectMatching) (hF : F.IsPerfectMatching)
include hU hM hF

theorem reaches_or_hex (x : G.Dart) : X.Reaches M F x ∨ ∃ H ∈ X.hexes, x ∈ H := by
  have hx : x ∈ faceOf X.rot x := by rw [faceOf_eq_orbitOf]; exact self_mem_orbitOf _ x
  by_cases ho : faceOf X.rot x = X.outer
  · left; exact reaches_of_mem_outer (ho ▸ hx)
  by_cases hd : faceOf X.rot x ∈ X.defects
  · left; exact hU M F hM hF _ hd x hx
  right
  refine ⟨faceOf X.rot x, ?_, hx⟩
  rw [X.hexes_eq]
  exact mem_sdiff.2 ⟨mem_erase.2 ⟨ho, faceOf_mem_faces _ _⟩, hd⟩

theorem reaches_of_degree_two {v : V} (hv : G.degree v = 2) :
    ∃ x : G.Dart, x.fst = v ∧ X.Reaches M F x := by
  rcases X.degree_two v hv with ho | ⟨D, hD, hDv⟩
  · obtain ⟨y, hy, hyv⟩ := mem_image.1 ho
    exact ⟨y, hyv, reaches_of_mem_outer hy⟩
  · obtain ⟨y, hy, hyv⟩ := mem_image.1 hDv
    exact ⟨y, hyv, hU M F hM hF D hD y hy⟩

omit hU hM hF

variable (X M F)

/-- A signed-height potential: a colouring `χ` alternating across walls and an integer function
`k` on faces (constant along faces) with coboundary `χ ([· ∈ M] - [· ∈ F])`, vanishing on darts
that reach the outer face. -/
structure Pot where
  χ : V → ℤ
  χ_eq : ∀ v, χ v = 1 ∨ χ v = -1
  χ_wall : ∀ x, X.Wall M F x → χ x.snd = - χ x.fst
  k : G.Dart → ℤ
  k_next : ∀ x, k (X.next x) = k x
  k_symm : ∀ x, k x - k x.symm = χ x.fst * (ind M x - ind F x)
  k_reach : ∀ x, X.Reaches M F x → k x = 0

variable {X M F}

namespace Pot

variable (π : X.Pot M F)

/-- The opposite potential `(-χ, -k)`, with the same signed heights. -/
def neg : X.Pot M F where
  χ v := - π.χ v
  χ_eq v := by rcases π.χ_eq v with h | h <;> simp [h]
  χ_wall x hx := by rw [π.χ_wall x hx]
  k x := - π.k x
  k_next x := by rw [π.k_next]
  k_symm x := by have := π.k_symm x; linear_combination -this
  k_reach x hx := by rw [π.k_reach x hx, neg_zero]

/-- The signed height. -/
def Δ (x : G.Dart) : ℤ := π.χ x.fst * π.k x

theorem neg_Δ : π.neg.Δ = π.Δ := by
  funext x; simp only [Δ, neg]; ring

theorem not_reaches {x : G.Dart} (h : π.k x ≠ 0) : ¬ X.Reaches M F x :=
  fun hr => h (π.k_reach x hr)

theorem wall {x : G.Dart} (h : π.k x ≠ 0) : X.Wall M F x :=
  wall_of_not_reaches (π.not_reaches h)

theorem χ_sq (v : V) : π.χ v * π.χ v = 1 := by
  rcases π.χ_eq v with h | h <;> simp [h]

theorem k_face {d y : G.Dart} (hy : y ∈ faceOf X.rot d) : π.k y = π.k d := by
  rw [faceOf_eq_orbitOf, mem_orbitOf] at hy
  exact apply_eq_of_sameCycle π.k_next hy

theorem Δ_next (x : G.Dart) : π.Δ (X.next x) = - π.Δ x := by
  simp only [Δ, π.k_next, X.next_fst]
  by_cases h : π.k x = 0
  · simp [h]
  · rw [π.χ_wall x (π.wall h)]; ring

theorem Δ_sum (x : G.Dart) : π.Δ x + π.Δ x.symm = ind M x - ind F x := by
  simp only [Δ, dart_symm_fst]
  by_cases hw : X.Wall M F x
  · rw [π.χ_wall x hw]
    have h1 := π.k_symm x
    have h2 := π.χ_sq x.fst
    linear_combination π.χ x.fst * h1 + (ind M x - ind F x) * h2
  · obtain ⟨hi, hr, hr'⟩ := not_wall hw
    rw [π.k_reach x hr, π.k_reach _ hr', hi]; ring

theorem Δ_zero (hU : X.Unenclosed) (hM : M.IsPerfectMatching) (hF : F.IsPerfectMatching)
    {x : G.Dart} (hx : ∀ H ∈ X.hexes, x ∉ H) : π.Δ x = 0 := by
  rcases reaches_or_hex hU hM hF x with h | ⟨H, hH, hxH⟩
  · simp [Δ, π.k_reach x h]
  · exact absurd hxH (hx H hH)

end Pot

/-- **Existence of a signed-height potential.** -/
theorem exists_pot (hU : X.Unenclosed) (hM : M.IsPerfectMatching) (hF : F.IsPerfectMatching) :
    Nonempty (X.Pot M F) := by
  classical
  have hopen : ∀ x, (∃ e ∈ X.outer, Relation.ReflTransGen (X.OpenStep (X.Wall M F)) x e) ∨
      ∃ H ∈ X.hexes, x ∈ H := fun x =>
    (reaches_or_hex hU hM hF x).imp_left reaches_openStep
  obtain ⟨C⟩ := X.colorable_two (X.Wall M F) wall_symm hopen
  let χ : V → ℤ := fun v => if C v = 0 then 1 else -1
  have hχ : ∀ v, χ v = 1 ∨ χ v = -1 := by
    intro v; simp only [χ]; split_ifs <;> simp
  have hχw : ∀ x, X.Wall M F x → χ x.snd = - χ x.fst := by
    intro x hx
    have hadj : (bgraph (X.Wall M F)).Adj x.fst x.snd := ⟨x.adj, Or.inl hx⟩
    have hne : C x.fst ≠ C x.snd := C.valid hadj
    simp only [χ]
    generalize C x.fst = a at hne
    generalize C x.snd = b at hne
    fin_cases a <;> fin_cases b <;> simp_all
  -- the closed cochain
  let c : G.Dart → ℚ := fun x => (χ x.fst : ℚ) * ((ind M x : ℚ) - ind F x)
  have hcl : X.cmap.IsClosed c := by
    refine ⟨fun x => ?_, fun d => ?_⟩
    · simp only [c, cmap_rev, dart_symm_fst, ind_symm]
      by_cases hi : ind M x = ind F x
      · rw [hi]; ring
      · rw [hχw x (Or.inl hi)]; push_cast; ring
    · rw [X.cmap_vert]
      have e : ∀ x ∈ (univ.filter fun x : G.Dart => x.fst = d.fst),
          c x = (χ d.fst : ℚ) * ((ind M x : ℚ) - ind F x) := by
        intro x hx; simp only [c, (mem_filter.1 hx).2]
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have e1 : ∑ x ∈ (univ.filter fun x : G.Dart => x.fst = d.fst), (ind M x : ℚ) = 1 := by
        exact_mod_cast sum_ind_fiber hM d.fst
      have e2 : ∑ x ∈ (univ.filter fun x : G.Dart => x.fst = d.fst), (ind F x : ℚ) = 1 := by
        exact_mod_cast sum_ind_fiber hF d.fst
      rw [e1, e2]; ring
  obtain ⟨h, hh⟩ := X.exact hcl
  obtain ⟨e₀, he₀⟩ := X.outer_nonempty
  have hint : ∀ d, ∃ n : ℤ, X.cmap.cob h d = n := by
    intro d
    refine ⟨χ d.fst * (ind M d - ind F d), ?_⟩
    rw [hh]; push_cast; rfl
  have hk := X.cmap.cob_int X.cmap_connected hint e₀
  choose k hkdef using hk
  have k_next : ∀ x, k (X.next x) = k x := by
    intro x
    have ka := hkdef x
    have kb := hkdef (X.next x)
    have e : (⟨X.cmap.face (X.next x), X.cmap.face_mem _⟩ : X.cmap.faces) =
        ⟨X.cmap.face x, X.cmap.face_mem _⟩ := Subtype.ext (X.cmap.face_faceNext x)
    rw [e] at kb
    exact_mod_cast kb.symm.trans ka
  have k_symm : ∀ x, k x - k x.symm = χ x.fst * (ind M x - ind F x) := by
    intro x
    have e1 := hkdef x
    have e2 := hkdef x.symm
    have : c x = X.cmap.cob h x := by rw [hh]
    rw [CMap.cob_apply] at this
    have hr : X.cmap.rev x = x.symm := rfl
    rw [hr] at this
    have : ((k x - k x.symm : ℤ) : ℚ) = ((χ x.fst * (ind M x - ind F x) : ℤ) : ℚ) := by
      push_cast; simp only [c] at this; linarith
    exact_mod_cast this
  have k_outer : ∀ e ∈ X.outer, k e = 0 := by
    intro e he
    have hf : X.cmap.face e = X.cmap.face e₀ := by
      rw [X.cmap_face, X.cmap_face, X.faceOf_eq_of_mem_faces X.outer_mem he,
        X.faceOf_eq_of_mem_faces X.outer_mem he₀]
    have := hkdef e
    simp only [hf, sub_self] at this
    exact_mod_cast this.symm
  have k_reach : ∀ x, X.Reaches M F x → k x = 0 := by
    rintro x ⟨e, he, hxe⟩
    induction hxe using Relation.ReflTransGen.head_induction_on with
    | refl => exact k_outer _ he
    | @head a b hab _ ih =>
      rcases hab with rfl | ⟨rfl, hiff⟩
      · rw [← ih, k_next]
      · have := k_symm a
        rw [ind_eq_of_iff hiff, sub_self, mul_zero] at this
        omega
  exact ⟨⟨χ, hχ, hχw, k, k_next, k_symm, k_reach⟩⟩

/-- **Uniqueness of signed heights.** -/
theorem eq_zero_of_props (d : G.Dart → ℤ) (hnext : ∀ x, d (X.next x) = - d x)
    (hsum : ∀ x, d x + d x.symm = 0) (hzero : ∀ x, (∀ H ∈ X.hexes, x ∉ H) → d x = 0) :
    d = 0 := by
  have hrot : ∀ x, d (X.rot x) = d x := by
    intro x
    have h1 := hnext x.symm
    rw [X.next_eq, SimpleGraph.Dart.symm_symm] at h1
    have h2 := hsum x
    linarith
  have hfib : ∀ x y : G.Dart, x.fst = y.fst → d y = d x := fun x y h =>
    apply_eq_of_sameCycle hrot ((X.toHexSystem.sameCycle_iff).2 h)
  have hwalk : ∀ {u v : V} (p : G.Walk u v), (∀ x : G.Dart, x.fst = u → d x = 0) →
      ∀ x : G.Dart, x.fst = v → d x = 0 := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons a w b hadj p ih =>
      intro ha
      apply ih
      intro x hx
      let e : G.Dart := ⟨(a, w), hadj⟩
      have h1 : d e = 0 := ha e rfl
      have h2 : d (X.next e) = 0 := by rw [hnext, h1, neg_zero]
      rw [hfib (X.next e) x (by rw [X.next_fst]; exact hx.symm), h2]
  obtain ⟨e₀, he₀⟩ := X.outer_nonempty
  have h0 : d e₀ = 0 := hzero e₀ (X.not_mem_hex_of_mem_outer he₀)
  funext x
  obtain ⟨p⟩ := X.connected.preconnected e₀.fst x.fst
  exact hwalk p (fun y hy => by rw [hfib e₀ y hy.symm, h0]) x rfl

namespace Pot

variable (hU : X.Unenclosed) (hM : M.IsPerfectMatching) (hF : F.IsPerfectMatching)
include hU hM hF

/-- **The upward step**, for a potential with a positive value. -/
theorem upward_pos (π : X.Pot M F) (hpos : ∃ x, 0 < π.k x) :
    ∃ H ∈ X.hexes, X.IsAlternating M H ∧ ∀ x ∈ H, 0 < π.Δ x * (2 * ind M x - 1) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hpos
  obtain ⟨d₀, -, hmax⟩ := Finset.exists_max_image univ π.k ⟨x₀, mem_univ _⟩
  have hmax' : ∀ x, π.k x ≤ π.k d₀ := fun x => hmax x (mem_univ _)
  have hm : 0 < π.k d₀ := lt_of_lt_of_le hx₀ (hmax' x₀)
  have hk0 : π.k d₀ ≠ 0 := by omega
  have hval : ∀ x, π.χ x.fst * (2 * ind M x - 1) = 1 ∨ π.χ x.fst * (2 * ind M x - 1) = -1 := by
    intro x
    rcases π.χ_eq x.fst with h | h <;> rcases ind_zero_or_one M x with h' | h' <;> simp [h, h']
  by_contra hno
  -- every face at the maximum has a bad dart
  have hA : ∀ d, π.k d = π.k d₀ →
      ∃ x ∈ faceOf X.rot d, π.χ x.fst * (2 * ind M x - 1) < 0 := by
    intro d hd
    by_contra hgood
    push Not at hgood
    have hdne : π.k d ≠ 0 := by omega
    obtain ⟨H, hH, hdH⟩ := (reaches_or_hex hU hM hF d).resolve_left (π.not_reaches hdne)
    have hHf := X.hexesAreFaces H hH d hdH
    have good : ∀ x ∈ faceOf X.rot d, π.χ x.fst * (2 * ind M x - 1) = 1 := fun x hx =>
      (hval x).resolve_right (by have := hgood x hx; omega)
    apply hno
    refine ⟨H, hH, ?_, ?_⟩
    · intro x hx
      rw [← hHf] at hx
      have hnx : X.next x ∈ faceOf X.rot d := by
        rw [faceOf_eq_orbitOf] at hx ⊢; exact (apply_mem_orbitOf_iff _).2 hx
      have hkx : π.k x ≠ 0 := by rw [π.k_face hx]; exact hdne
      have hw := π.χ_wall x (π.wall hkx)
      have g1 := good x hx
      have g2 := good _ hnx
      rw [X.next_fst, hw] at g2
      have hi : ind M (X.next x) = 1 - ind M x := by
        rcases π.χ_eq x.fst with h | h <;> rcases ind_zero_or_one M x with h' | h' <;>
          rcases ind_zero_or_one M (X.next x) with h'' | h'' <;> rw [h, h'] at g1 <;>
          rw [h, h''] at g2 <;> omega
      have a1 : M.Adj x.fst x.snd ↔ ind M x = 1 := ind_eq_one.symm
      have a2 : M.Adj (X.next x).fst (X.next x).snd ↔ ind M (X.next x) = 1 := ind_eq_one.symm
      rw [a1, a2, hi]
      rcases ind_zero_or_one M x with h | h <;> simp [h]
    · intro x hx
      rw [← hHf] at hx
      have g1 := good x hx
      simp only [Pot.Δ]
      rw [π.k_face hx]
      have : π.χ x.fst * π.k d * (2 * ind M x - 1) =
          π.k d * (π.χ x.fst * (2 * ind M x - 1)) := by ring
      rw [this, g1]; omega
  -- across a bad dart the maximum is kept
  have hB : ∀ x, π.k x = π.k d₀ → π.χ x.fst * (2 * ind M x - 1) < 0 →
      π.k x.symm = π.k d₀ := by
    intro x hx hbad
    have hs := π.k_symm x
    have := hmax' x.symm
    rcases π.χ_eq x.fst with h | h <;> rcases ind_zero_or_one M x with h' | h' <;>
      rcases ind_zero_or_one F x with h'' | h'' <;> rw [h, h', h''] at hs <;>
      rw [h, h'] at hbad <;> omega
  choose! b hb_mem hb_bad using hA
  let φ : G.Dart → G.Dart := fun d => (b d).symm
  have hφ : ∀ d, π.k d = π.k d₀ → π.k (φ d) = π.k d₀ := by
    intro d hd
    have h1 : π.k (b d) = π.k d₀ := by rw [π.k_face (hb_mem d hd), hd]
    exact hB _ h1 (hb_bad d hd)
  have hiter : ∀ t, π.k (φ^[t] d₀) = π.k d₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply']; exact hφ _ ih
  obtain ⟨i, j, hij, hEq⟩ : ∃ i j, i < j ∧ φ^[i] d₀ = φ^[j] d₀ := by
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => φ^[t] d₀)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  -- the closed chain of crossings
  let n := j - i
  have hnpos : 0 < n := by omega
  let z : ℕ → G.Dart := fun t => φ^[t + i] d₀
  have hz0 : z n = z 0 := by
    show φ^[n + i] d₀ = φ^[0 + i] d₀
    rw [show n + i = j by omega, zero_add]; exact hEq.symm
  have hzk : ∀ t, π.k (z t) = π.k d₀ := fun t => hiter _
  have hzs : ∀ t, z (t + 1) = (b (z t)).symm := by
    intro t
    show φ^[t + 1 + i] d₀ = (b (φ^[t + i] d₀)).symm
    rw [show t + 1 + i = (t + i) + 1 by omega, Function.iterate_succ_apply']
  let y : ℕ → G.Dart := fun t => b (z t)
  have hy_mem : ∀ t, y t ∈ faceOf X.rot (z t) := fun t => hb_mem _ (hzk t)
  have hy_bad : ∀ t, π.χ (y t).fst * (2 * ind M (y t) - 1) < 0 := fun t => hb_bad _ (hzk t)
  have hyk : ∀ t, π.k (y t) = π.k d₀ := fun t => by rw [π.k_face (hy_mem t), hzk t]
  have hysk : ∀ t, π.k (y t).symm = π.k d₀ := fun t => by
    show π.k (b (z t)).symm = _
    rw [← hzs t]; exact hzk _
  let c : G.Dart → ℚ := fun x =>
    ∑ t ∈ range n, ((if y t = x then 1 else 0) - (if (y t).symm = x then 1 else 0))
  have hanti : ∀ x, c x.symm = - c x := by
    intro x
    simp only [c, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have e1 : (y t = x.symm) ↔ ((y t).symm = x) := symm_eq_iff
    have e2 : ((y t).symm = x.symm) ↔ (y t = x) := by rw [symm_eq_iff, SimpleGraph.Dart.symm_symm]
    simp only [e1, e2]; ring
  have hface : ∀ d, ∑ x ∈ X.cmap.face d, c x = 0 := by
    intro d
    rw [X.cmap_face]
    simp only [c]
    rw [Finset.sum_comm]
    have e : ∀ t ∈ range n, ∑ x ∈ faceOf X.rot d,
        ((if y t = x then (1 : ℚ) else 0) - (if (y t).symm = x then 1 else 0)) =
        (if z t ∈ faceOf X.rot d then 1 else 0) -
          (if z (t + 1) ∈ faceOf X.rot d then 1 else 0) := by
      intro t _
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, hzs t]
      have : y t ∈ faceOf X.rot d ↔ z t ∈ faceOf X.rot d := by
        have hm := hy_mem t
        rw [faceOf_eq_orbitOf] at hm ⊢
        rw [mem_orbitOf, mem_orbitOf]
        rw [mem_orbitOf] at hm
        exact ⟨fun h => h.trans hm.symm, fun h => h.trans hm⟩
      simp only [this]
      rfl
    rw [Finset.sum_congr rfl e, Finset.sum_range_sub', hz0, sub_self]
  obtain ⟨p, hp⟩ := X.exact_dual hanti hface
  let q : G.Dart → ℚ := fun x => p ⟨X.cmap.vert x, X.cmap.vert_mem x⟩
  have hq : ∀ x, c x = q x - q x.symm := hp
  have hqfst : ∀ x x' : G.Dart, x.fst = x'.fst → q x = q x' := by
    intro x x' h
    have : X.cmap.vert x = X.cmap.vert x' := by rw [X.cmap_vert, X.cmap_vert, h]
    exact congrArg p (Subtype.ext this)
  have hcr : ∀ x, X.Reaches M F x → c x = 0 := by
    intro x hx
    have hk : π.k x = 0 := π.k_reach x hx
    simp only [c]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h1 : y t ≠ x := fun h => hk0 (by rw [← hyk t, h, hk])
    have h2 : (y t).symm ≠ x := fun h => hk0 (by rw [← hysk t, h, hk])
    simp [h1, h2]
  obtain ⟨e₀, he₀⟩ := X.outer_nonempty
  have hqstep : ∀ a b, X.Step M F a b → X.Reaches M F a → q b = q a := by
    intro a b hab ha
    have := hq a
    rw [hcr a ha] at this
    rcases hab with rfl | ⟨rfl, -⟩
    · rw [hqfst (X.next a) a.symm (by rw [X.next_fst]; rfl)]; linarith
    · linarith
  have hqchain : ∀ x e, e ∈ X.outer → Relation.ReflTransGen (X.Step M F) x e → q x = q e := by
    intro x e he hxe
    induction hxe using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a b hab hbe ih =>
      rw [← ih]; exact (hqstep a b hab ⟨e, he, .head hab hbe⟩).symm
  have houter : ∀ e ∈ X.outer, Relation.ReflTransGen (X.Step M F) e e₀ := by
    intro e he
    obtain ⟨i, -, hi⟩ := (sameCycle_iff_exists_pow_lt _ e).1 (X.sameCycle_of_mem_outer he he₀)
    rw [← hi]
    clear hi
    induction i with
    | zero => exact .refl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.tail (Or.inl rfl)
  have hqreach : ∀ x, X.Reaches M F x → q x = q e₀ := by
    rintro x ⟨e, he, hxe⟩
    rw [hqchain x e he hxe, hqchain e e₀ he₀ (houter e he)]
  -- the weights
  let W : G.Dart → ℚ := fun x => ((π.χ x.fst : ℚ) - π.χ x.snd) * (1 - 3 * (ind M x : ℚ))
  have hWanti : ∀ x, W x.symm = - W x := by
    intro x; simp only [W, dart_symm_fst, dart_symm_snd, ind_symm]; ring
  have hWy : ∀ t, 0 < W (y t) := by
    intro t
    have hw := π.χ_wall _ (π.wall (by rw [hyk t]; exact hk0))
    have hb := hy_bad t
    simp only [W, hw]
    rcases π.χ_eq (y t).fst with h | h <;> rcases ind_zero_or_one M (y t) with h' | h' <;>
      rw [h, h'] at hb <;> first | (norm_num at hb; done) | norm_num [h, h']
  have hL1 : ∑ x, c x * W x = ∑ t ∈ range n, 2 * W (y t) := by
    simp only [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      mem_univ, ite_true]
    rw [hWanti]; ring
  have hWsum : ∑ x, W x = 0 := by
    have := sum_dart_symm W
    simp only [hWanti, Finset.sum_neg_distrib] at this
    linarith
  have hA1 : ∑ x, q x.symm * W x = ∑ x, q x * W x.symm := by
    have := sum_dart_symm (fun x => q x * W x.symm)
    simpa only [SimpleGraph.Dart.symm_symm] using this
  have hL2 : ∑ x, c x * W x = 2 * ∑ x, (q x - q e₀) * W x := by
    have e1 : ∑ x, c x * W x = ∑ x, q x * W x - ∑ x, q x.symm * W x := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by rw [hq]; ring
    have e2 : ∑ x, (q x - q e₀) * W x = ∑ x, q x * W x - q e₀ * ∑ x, W x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, hA1, hWsum]
    simp only [hWanti, mul_neg, Finset.sum_neg_distrib]; ring
  have hL3 : ∑ x, (q x - q e₀) * W x = 0 := by
    rw [← Finset.sum_fiberwise univ (fun x : G.Dart => x.fst)]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : ∃ x : G.Dart, x.fst = v ∧ X.Reaches M F x
    · obtain ⟨x₁, hx₁, hr⟩ := hv
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hqfst x x₁ ((mem_filter.1 hx).2.trans hx₁.symm), hqreach x₁ hr, sub_self, zero_mul]
    · push Not at hv
      have hdeg : G.degree v = 3 := by
        rcases X.degree_two_or_three v with h | h
        · obtain ⟨x, hx, hr⟩ := reaches_of_degree_two hU hM hF h
          exact absurd hr (hv x hx)
        · exact h
      obtain ⟨x₁, hx₁⟩ := X.exists_dart v
      have e : ∀ x ∈ (univ.filter fun x : G.Dart => x.fst = v), (q x - q e₀) * W x =
          (q x₁ - q e₀) * (2 * π.χ v) * (1 - 3 * (ind M x : ℚ)) := by
        intro x hx
        have hxv := (mem_filter.1 hx).2
        rw [hqfst x x₁ (hxv.trans hx₁.symm)]
        have hw := π.χ_wall x (wall_of_not_reaches (hv x hxv))
        simp only [W, hw, hxv]; push_cast; ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have e1 : ∑ x ∈ (univ.filter fun x : G.Dart => x.fst = v), (ind M x : ℚ) = 1 := by
        exact_mod_cast sum_ind_fiber hM v
      have e2 : ∑ x ∈ (univ.filter fun x : G.Dart => x.fst = v), (1 : ℚ) = 3 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have := G.dart_fst_fiber_card_eq_degree v
        rw [hdeg] at this
        exact_mod_cast this
      rw [e1, e2]; ring
  have hpos : 0 < ∑ t ∈ range n, 2 * W (y t) :=
    Finset.sum_pos (fun t _ => by linarith [hWy t]) (nonempty_range_iff.2 (by omega))
  rw [← hL1, hL2, hL3] at hpos
  simp at hpos

/-- **The upward step.** -/
theorem upward (π : X.Pot M F) (h : ∃ x, π.Δ x ≠ 0) :
    ∃ H ∈ X.hexes, X.IsAlternating M H ∧ ∀ x ∈ H, 0 < π.Δ x * (2 * ind M x - 1) := by
  obtain ⟨x, hx⟩ := h
  have hk : π.k x ≠ 0 := fun h0 => hx (by simp [Pot.Δ, h0])
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have := π.neg.upward_pos hU hM hF ⟨x, by simp only [Pot.neg]; omega⟩
    rwa [π.neg_Δ] at this
  · exact π.upward_pos hU hM hF ⟨x, hpos⟩

end Pot

/-- **A height system towards every Kekulé structure**, when no conjugated circuit encloses a
defect. -/
noncomputable def heightSystem (hU : X.Unenclosed) {F : G.Subgraph} (hF : F.IsPerfectMatching) :
    HeightSystem X.toHexSystem F := by
  classical
  exact {
    Δ := fun M => if hM : M.IsPerfectMatching then (X.exists_pot hU hM hF).some.Δ else fun _ => 0
    next_eq := fun M hM x => by rw [dite_eq_left_of_eq_true (eq_true hM)]; exact Pot.Δ_next _ x
    sum_eq := fun M hM x => by rw [dite_eq_left_of_eq_true (eq_true hM)]; exact Pot.Δ_sum _ x
    zero := fun M hM x hx => by rw [dite_eq_left_of_eq_true (eq_true hM)]; exact Pot.Δ_zero _ hU hM hF hx
    unique := fun M hM f h1 h2 h3 => by
      rw [dite_eq_left_of_eq_true (eq_true hM)]
      set π := (X.exists_pot hU hM hF).some
      have := X.eq_zero_of_props (fun x => f x - π.Δ x)
        (fun x => by rw [h1, π.Δ_next]; ring)
        (fun x => by have := h2 x; have := π.Δ_sum x; linarith)
        (fun x hx => by rw [h3 x hx, π.Δ_zero hU hM hF hx]; ring)
      funext x
      have := congrFun this x
      simp only [Pi.zero_apply] at this
      linarith
    upward := fun M hM h => by
      rw [dite_eq_left_of_eq_true (eq_true hM)] at h ⊢
      exact Pot.upward hU hM hF _ h }

end Skeleton

end ClarFries
