module

public import ClarFries.Plane.Map
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Even closed walks

Let `bedge` be a symmetric set of bonds of a skeleton, and call a dart *open* if it reaches the
outer face by steps `x ↦ next x` and `x ↦ x.symm` across bonds not in `bedge`. If every dart that
is not open lies on a hexagon, every closed walk along bonds of `bedge` has even length
(`even_length`): its crossing cochain is the coboundary of a function `h` on faces
(`Skeleton.exact`), which vanishes on open faces, and the length is congruent to
`Σ_F |F| h(F)`, a sum over hexagons. Consequently the bonds of `bedge` form a 2-colourable graph
(`colorable_two`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem count_fst_eq_count_snd {u : V} (p : G.Walk u u) (v : V) :
    (p.darts.map (·.fst)).count v = (p.darts.map (·.snd)).count v := by
  have h1 := p.map_fst_darts_append
  have h2 := p.cons_map_snd_darts
  have : (p.darts.map (·.fst) ++ [u]).count v = (u :: p.darts.map (·.snd)).count v := by
    rw [h1, h2]
  simp only [List.count_append, List.count_cons, List.count_nil] at this
  split_ifs at this <;> omega

theorem countP_fst_eq_countP_snd {u : V} (p : G.Walk u u) (v : V) :
    p.darts.countP (fun x => decide (x.fst = v)) = p.darts.countP (fun x => decide (x.snd = v)) := by
  have := count_fst_eq_count_snd p v
  simp only [List.count_eq_countP, List.countP_map] at this
  convert this using 2 <;> funext x <;> rw [Bool.eq_iff_iff] <;> simp

theorem sum_count_eq (L : List G.Dart) (q : G.Dart → Prop) [DecidablePred q] :
    ∑ x ∈ (univ.filter q), (L.count x : ℚ) = ((L.filter q).length : ℚ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have e : ∀ x : G.Dart, (List.count x (a :: L) : ℚ) = List.count x L + if a = x then 1 else 0 := by
      intro x
      rw [List.count_cons]
      split_ifs with h1 h2 h2 <;> simp_all
    simp only [e, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, mem_filter, mem_univ, true_and,
      List.filter_cons]
    by_cases ha : q a <;> simp [ha]

namespace Skeleton

variable (X : Skeleton G)

/-- One step towards the outer face: along a face, or across a bond outside `bedge`. -/
def OpenStep (bedge : G.Dart → Prop) (a b : G.Dart) : Prop :=
  b = X.next a ∨ (b = a.symm ∧ ¬ bedge a)

/-- **Even closed walks.** -/
theorem even_length (bedge : G.Dart → Prop) (hsymm : ∀ x, bedge x.symm ↔ bedge x)
    (hopen : ∀ x, (∃ e ∈ X.outer, Relation.ReflTransGen (X.OpenStep bedge) x e) ∨
      ∃ H ∈ X.hexes, x ∈ H)
    {u : V} (p : G.Walk u u) (hp : ∀ d ∈ p.darts, bedge d) : Even p.length := by
  classical
  -- the crossing cochain of the walk
  let cnt : G.Dart → ℚ := fun x => (p.darts.count x : ℚ)
  let c : G.Dart → ℚ := fun x => cnt x - cnt x.symm
  have hcl : X.cmap.IsClosed c := by
    refine ⟨fun x => ?_, fun y => ?_⟩
    · show cnt x.symm - cnt x.symm.symm = -(cnt x - cnt x.symm)
      rw [SimpleGraph.Dart.symm_symm]; ring
    · rw [X.cmap_vert]
      simp only [c, Finset.sum_sub_distrib]
      have e1 := sum_count_eq p.darts (fun x : G.Dart => x.fst = y.fst)
      have e2 : ∑ x ∈ (univ.filter fun x : G.Dart => x.fst = y.fst), cnt x.symm =
          ((p.darts.filter fun x : G.Dart => x.snd = y.fst).length : ℚ) := by
        rw [← sum_count_eq p.darts (fun x : G.Dart => x.snd = y.fst)]
        refine Finset.sum_nbij' (fun x => x.symm) (fun x => x.symm) ?_ ?_ ?_ ?_ ?_
        · intro x hx; simpa using hx
        · intro x hx; simpa using hx
        · intro x _; simp
        · intro x _; simp
        · intro x _; rfl
      rw [show ∑ x ∈ (univ.filter fun x : G.Dart => x.fst = y.fst), cnt x = _ from e1, e2]
      have := countP_fst_eq_countP_snd p y.fst
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at this
      rw [this, sub_self]
  obtain ⟨h, hh⟩ := X.exact hcl
  -- integer values, relative to the outer face
  obtain ⟨e₀, he₀⟩ : X.outer.Nonempty := by
    have hm := X.outer_mem
    simp only [faces, mem_image] at hm
    obtain ⟨d, -, hd⟩ := hm
    exact ⟨d, by rw [← hd, faceOf_eq_orbitOf]; exact self_mem_orbitOf _ d⟩
  have hint : ∀ d, ∃ n : ℤ, X.cmap.cob h d = n := by
    intro d
    refine ⟨(p.darts.count d : ℤ) - (p.darts.count d.symm : ℤ), ?_⟩
    rw [hh]; push_cast; rfl
  have hk := X.cmap.cob_int X.cmap_connected hint e₀
  choose k hkdef using hk
  -- `k` vanishes on open darts
  have houter : ∀ e ∈ X.outer, k e = 0 := by
    intro e he
    have hf : X.cmap.face e = X.cmap.face e₀ := by
      rw [X.cmap_face, X.cmap_face, X.faceOf_eq_of_mem_faces X.outer_mem he,
        X.faceOf_eq_of_mem_faces X.outer_mem he₀]
    have := hkdef e
    simp only [hf, sub_self] at this
    exact_mod_cast this.symm
  have hstep : ∀ a b, X.OpenStep bedge a b → k a = k b := by
    intro a b hab
    have ka := hkdef a
    have kb := hkdef b
    rcases hab with rfl | ⟨rfl, hnb⟩
    · have e : (⟨X.cmap.face (X.next a), X.cmap.face_mem _⟩ : X.cmap.faces) =
          ⟨X.cmap.face a, X.cmap.face_mem _⟩ := Subtype.ext (X.cmap.face_faceNext a)
      rw [e] at kb
      exact_mod_cast ka.symm.trans kb
    · -- the walk does not use the bond of `a`
      have h0 : c a = 0 := by
        have c1 : cnt a = 0 := by
          simp only [cnt, Nat.cast_eq_zero, List.count_eq_zero]
          exact fun hm => hnb (hp _ hm)
        have c2 : cnt a.symm = 0 := by
          simp only [cnt, Nat.cast_eq_zero, List.count_eq_zero]
          exact fun hm => hnb ((hsymm a).1 (hp _ hm))
        simp [c, c1, c2]
      rw [← hh, CMap.cob_apply] at h0
      have : X.cmap.rev a = a.symm := rfl
      rw [this] at h0
      have : (k a : ℚ) = k a.symm := by linarith
      exact_mod_cast this
  have hopen0 : ∀ x, (∃ e ∈ X.outer, Relation.ReflTransGen (X.OpenStep bedge) x e) → k x = 0 := by
    rintro x ⟨e, he, hxe⟩
    induction hxe using Relation.ReflTransGen.head_induction_on with
    | refl => exact houter _ he
    | head hab _ ih => exact (hstep _ _ hab).trans ih
  -- the parity count
  have hpar : ∀ x, cnt x - cnt x.symm = (k x : ℚ) - k x.symm := by
    intro x
    have := hh ▸ (rfl : X.cmap.cob h x = X.cmap.cob h x)
    have e1 := hkdef x
    have e2 := hkdef x.symm
    have : c x = X.cmap.cob h x := by rw [hh]
    rw [CMap.cob_apply] at this
    simp only [c] at this
    have hr : X.cmap.rev x = x.symm := rfl
    rw [hr] at this
    linarith
  have hlen : (p.length : ℚ) = ∑ x, cnt x := by
    have := sum_count_eq p.darts (fun _ : G.Dart => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    rw [List.filter_eq_self.2 (fun _ _ => by simp)] at this
    rw [← p.length_darts]; exact this.symm
  -- `Σ_x k x` is a sum over hexagons
  have hsumk : Even (∑ x, k x) := by
    rw [← sum_orbits_sum X.cmap.faceNext]
    refine Finset.even_sum _ fun O hO => ?_
    obtain ⟨d, rfl⟩ := (mem_orbits _).1 hO
    have hconst : ∀ x ∈ orbitOf X.cmap.faceNext d, k x = k d := by
      intro x hx
      have e1 := hkdef x
      have e2 := hkdef d
      have : X.cmap.face x = X.cmap.face d := orbitOf_eq_of_mem _ hx
      have e : (⟨X.cmap.face x, X.cmap.face_mem _⟩ : X.cmap.faces) =
          ⟨X.cmap.face d, X.cmap.face_mem _⟩ := Subtype.ext this
      rw [e] at e1
      exact_mod_cast e1.symm.trans e2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rcases hopen d with hd | ⟨H, hH, hdH⟩
    · rw [hopen0 d hd, mul_zero]; exact ⟨0, rfl⟩
    · have : orbitOf X.cmap.faceNext d = H := by
        have := X.hexesAreFaces H hH d hdH
        rw [← this, faceOf_eq_orbitOf]; rfl
      rw [this, (X.hexagon H hH).1]
      exact Even.mul_right (by decide) _
  -- `|p| ≡ Σ k (mod 2)`
  have hdiff : (p.length : ℤ) - ∑ x, k x = 2 * ∑ x ∈ X.cmap.orient,
      ((p.darts.count x.symm : ℤ) - k x.symm) := by
    have h1 : (p.length : ℤ) = ∑ x, (p.darts.count x : ℤ) := by
      have := hlen
      simp only [cnt] at this
      exact_mod_cast this
    rw [h1, X.cmap.sum_orient, X.cmap.sum_orient (fun x => k x), ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := hpar x
    simp only [cnt] at this
    have hr : X.cmap.rev x = x.symm := rfl
    rw [hr]
    have : (p.darts.count x : ℤ) - p.darts.count x.symm = k x - k x.symm := by exact_mod_cast this
    linarith
  have : Even ((p.length : ℤ)) := by
    have h2 : Even ((p.length : ℤ) - ∑ x, k x) := by rw [hdiff]; exact even_two_mul _
    have := h2.add hsumk
    simpa using this
  exact_mod_cast this

/-- The graph of the bonds in `bedge`. -/
def bgraph (bedge : G.Dart → Prop) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, bedge ⟨(u, v), h⟩ ∨ bedge ⟨(v, u), h.symm⟩
  symm := ⟨fun _ _ ⟨h, hb⟩ => ⟨h.symm, hb.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩

theorem bgraph_le (bedge : G.Dart → Prop) : bgraph bedge ≤ G := fun _ _ h => h.choose

/-- **The bonds of `bedge` form a 2-colourable graph.** -/
theorem colorable_two (bedge : G.Dart → Prop) (hsymm : ∀ x, bedge x.symm ↔ bedge x)
    (hopen : ∀ x, (∃ e ∈ X.outer, Relation.ReflTransGen (X.OpenStep bedge) x e) ∨
      ∃ H ∈ X.hexes, x ∈ H) : (bgraph bedge).Colorable 2 := by
  rw [SimpleGraph.two_colorable_iff_forall_loop_even]
  intro u w
  have := X.even_length bedge hsymm hopen (w.mapLe (bgraph_le bedge)) (by
    intro d hd
    rw [SimpleGraph.Walk.darts_map, List.mem_map] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    have hb : ∃ h : G.Adj d'.fst d'.snd, bedge ⟨(d'.fst, d'.snd), h⟩ ∨
        bedge ⟨(d'.snd, d'.fst), h.symm⟩ := d'.adj
    obtain ⟨h, hb⟩ := hb
    rcases hb with hb | hb
    · exact hb
    · exact (hsymm ⟨(d'.fst, d'.snd), h⟩).1 hb)
  rwa [SimpleGraph.Walk.length_mapLe] at this

end Skeleton

end ClarFries
