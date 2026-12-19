module

public import PlanarFlow.BKMNW.Matching

/-!
# Isomorphisms of combinatorial maps

An isomorphism of combinatorial maps `M ≅ M'` (`PlanarFlow.CombMap.MapIso`): bijections of the
darts, the vertices and the faces commuting with the reversal, the tail, the face and the next
dart. Everything the maximum-flow and matching theorems use is invariant:

* `MapIso.isPlane`, `MapIso.rotTrans`, `MapIso.faceTrans`: planarity, transitive rotations and
  transitive faces pass from `M'` to `M`;
* `MapIso.div_comp`: net outflows are carried along;
* `MapIso.isFlow`, `MapIso.val_comp`, `MapIso.isMax`: flows, their values and maximum flows;
* `MapIso.isPerfect`: perfect matchings (of `PlanarFlow.BKMNW.IsPerfect`).

`MapIso.symm` reverses an isomorphism, so each fact holds in both directions.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PlanarFlow

namespace CombMap

open Finset

variable {D V F D' V' F' : Type*}

/-- **An isomorphism of combinatorial maps.** -/
structure MapIso (M : CombMap D V F) (M' : CombMap D' V' F') where
  /-- The darts. -/
  σ : D ≃ D'
  /-- The vertices. -/
  τ : V ≃ V'
  /-- The faces. -/
  φ : F ≃ F'
  rev : ∀ d, σ (M.rev d) = M'.rev (σ d)
  tail : ∀ d, τ (M.tail d) = M'.tail (σ d)
  face : ∀ d, φ (M.face d) = M'.face (σ d)
  next : ∀ d, σ (M.next d) = M'.next (σ d)

namespace MapIso

variable {M : CombMap D V F} {M' : CombMap D' V' F'} (I : MapIso M M')
include I

/-- The inverse isomorphism. -/
def symm : MapIso M' M where
  σ := I.σ.symm
  τ := I.τ.symm
  φ := I.φ.symm
  rev d := by
    apply I.σ.injective; rw [I.rev]; simp
  tail d := by
    apply I.τ.injective; rw [I.tail]; simp
  face d := by
    apply I.φ.injective; rw [I.face]; simp
  next d := by
    apply I.σ.injective; rw [I.next]; simp

theorem head (d : D) : I.τ (M.head d) = M'.head (I.σ d) := by
  unfold CombMap.head; rw [I.tail, I.rev]

theorem rot (d : D) : I.σ (M.rot d) = M'.rot (I.σ d) := by
  unfold CombMap.rot; rw [I.next, I.rev]

theorem rot_iterate (k : ℕ) (d : D) : I.σ (M.rot^[k] d) = M'.rot^[k] (I.σ d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, I.rot]

theorem next_iterate (k : ℕ) (d : D) : I.σ (M.next^[k] d) = M'.next^[k] (I.σ d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, I.next]

theorem tail_eq_iff (d : D) (v : V) : M.tail d = v ↔ M'.tail (I.σ d) = I.τ v := by
  rw [← I.tail]; exact I.τ.injective.eq_iff.symm

/-- **Transitive rotations are invariant.** -/
theorem rotTrans (h : M'.RotTrans) : M.RotTrans := fun d d' hdd => by
  obtain ⟨k, hk⟩ := h (I.σ d) (I.σ d') (by rw [← I.tail, ← I.tail, hdd])
  exact ⟨k, I.σ.injective (by rw [I.rot_iterate, hk])⟩

/-- **Transitive faces are invariant.** -/
theorem faceTrans (h : M'.FaceTrans) : M.FaceTrans := fun d d' hdd => by
  obtain ⟨k, hk⟩ := h (I.σ d) (I.σ d') (by rw [← I.face, ← I.face, hdd])
  exact ⟨k, I.σ.injective (by rw [I.next_iterate, hk])⟩

/-- **Planarity is invariant.** -/
theorem isPlane [Fintype D] [Fintype V] [Fintype F] [Fintype D'] [Fintype V'] [Fintype F']
    (h : M'.IsPlane) : M.IsPlane := by
  have hadj : ∀ a b, M'.Adj a b → M.Adj (I.τ.symm a) (I.τ.symm b) := by
    rintro a b ⟨d, rfl, rfl⟩
    refine ⟨I.σ.symm d, ?_, ?_⟩
    · apply I.τ.injective; rw [I.tail]; simp
    · apply I.τ.injective; rw [I.head]; simp
  have hdual : ∀ x y, M'.DualAdj x y → M.DualAdj (I.φ.symm x) (I.φ.symm y) := by
    rintro x y ⟨d, rfl, rfl⟩
    refine ⟨I.σ.symm d, ?_, ?_⟩
    · apply I.φ.injective; rw [I.face]; simp
    · apply I.φ.injective; rw [I.face, I.rev]; simp
  obtain ⟨⟨v⟩, hconn, hdc, heul⟩ := h
  refine ⟨⟨I.τ.symm v⟩, fun a b => ?_, fun x y => ?_, ?_⟩
  · have := Relation.ReflTransGen.lift _ hadj _ _ (hconn (I.τ a) (I.τ b))
    simpa [Function.onFun] using this
  · have := Relation.ReflTransGen.lift _ hdual _ _ (hdc (I.φ x) (I.φ y))
    simpa [Function.onFun] using this
  · rw [Fintype.card_congr I.σ, Fintype.card_congr I.τ, Fintype.card_congr I.φ]
    exact heul

section Flows

variable [Fintype D] [DecidableEq V] [Fintype D'] [DecidableEq V']

/-- **Net outflows are carried along.** -/
theorem div_comp (g : D' → ℤ) (v : V) : M.div (fun d => g (I.σ d)) v = M'.div g (I.τ v) := by
  unfold CombMap.div
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv I.σ _ _ fun d => ?_
  simp only [I.tail_eq_iff]

theorem antisymm_comp {g : D' → ℤ} (h : M'.IsAntisymm g) : M.IsAntisymm fun d => g (I.σ d) :=
  fun d => by simp only [I.rev]; exact h _

variable {u : D → ℤ} {u' : D' → ℤ} {S T : Finset V} {S' T' : Finset V'}

/-- **Flows are carried along.** -/
theorem isFlow (hu : ∀ d, u d = u' (I.σ d)) (hS : ∀ v, v ∈ S ↔ I.τ v ∈ S')
    (hT : ∀ v, v ∈ T ↔ I.τ v ∈ T') {g : D' → ℤ} (h : BKMNW.IsFlow M' u' S' T' g) :
    BKMNW.IsFlow M u S T fun d => g (I.σ d) :=
  { antisymm := I.antisymm_comp h.antisymm
    le_cap := fun d => by rw [hu]; exact h.le_cap _
    conserve := fun v hvS hvT => by
      rw [I.div_comp]; exact h.conserve _ (fun h' => hvS ((hS v).2 h'))
        (fun h' => hvT ((hT v).2 h')) }

/-- **Values are carried along.** -/
theorem val_comp (hS : ∀ v, v ∈ S ↔ I.τ v ∈ S') (g : D' → ℤ) :
    BKMNW.val M S (fun d => g (I.σ d)) = BKMNW.val M' S' g := by
  unfold BKMNW.val
  simp only [I.div_comp]
  refine Finset.sum_nbij' I.τ I.τ.symm (fun v hv => (hS v).1 hv) (fun v hv => ?_)
    (fun v _ => by simp) (fun v _ => by simp) (fun _ _ => rfl)
  rw [hS]; simpa using hv

/-- **Maximum flows are carried along.** -/
theorem isMax (hu : ∀ d, u d = u' (I.σ d)) (hS : ∀ v, v ∈ S ↔ I.τ v ∈ S')
    (hT : ∀ v, v ∈ T ↔ I.τ v ∈ T') {g : D' → ℤ} (h : BKMNW.IsMax M' u' S' T' g) :
    BKMNW.IsMax M u S T fun d => g (I.σ d) := by
  refine ⟨I.isFlow hu hS hT h.1, fun f hf => ?_⟩
  have hu' : ∀ d', u' d' = u (I.symm.σ d') := fun d' => by
    rw [hu]; simp [symm]
  have hS' : ∀ v', v' ∈ S' ↔ I.symm.τ v' ∈ S := fun v' => by rw [hS]; simp [symm]
  have hT' : ∀ v', v' ∈ T' ↔ I.symm.τ v' ∈ T := fun v' => by rw [hT]; simp [symm]
  have hf' := I.symm.isFlow hu' hS' hT' hf
  have h1 := h.2 _ hf'
  rw [I.val_comp hS]
  have h2 := I.val_comp hS (fun d' => f (I.symm.σ d'))
  have e : (fun d => f (I.symm.σ (I.σ d))) = f := funext fun d => by simp [symm]
  rw [e] at h2
  rw [h2]; exact h1

end Flows

section Matchings

variable {W : V → Prop} {W' : V' → Prop} (hW : ∀ v, W v ↔ W' (I.τ v))
include hW

/-- **Perfect matchings are carried along.** -/
theorem isPerfect [DecidableEq D] {Mt' : Finset D'} (h : BKMNW.IsPerfect M' W' Mt') :
    BKMNW.IsPerfect M W (Mt'.map I.σ.symm.toEmbedding) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  have hσ : ∀ d ∈ Mt'.map I.σ.symm.toEmbedding, I.σ d ∈ Mt' := fun d hd => by
    obtain ⟨d', hd', rfl⟩ := mem_map.1 hd; simpa using hd'
  refine ⟨⟨fun d hd => ?_, fun d hd d₁ hd₁ he => ?_, fun d hd d₁ hd₁ he => ?_⟩,
    fun v hv => ?_, fun v hv => ?_⟩
  · rw [hW, I.tail]; exact h1 _ (hσ d hd)
  · exact I.σ.injective (h2 _ (hσ d hd) _ (hσ d₁ hd₁) (by rw [← I.tail, ← I.tail, he]))
  · exact I.σ.injective (h3 _ (hσ d hd) _ (hσ d₁ hd₁) (by rw [← I.head, ← I.head, he]))
  · obtain ⟨d', hd', he⟩ := h4 (I.τ v) ((hW v).1 hv)
    refine ⟨I.σ.symm d', mem_map.2 ⟨d', hd', rfl⟩, I.τ.injective ?_⟩
    rw [I.tail]; simpa using he
  · obtain ⟨d', hd', he⟩ := h5 (I.τ v) (fun h' => hv ((hW v).2 h'))
    refine ⟨I.σ.symm d', mem_map.2 ⟨d', hd', rfl⟩, I.τ.injective ?_⟩
    rw [I.head]; simpa using he

theorem exists_isPerfect_iff [DecidableEq D] [DecidableEq D'] :
    (∃ Mt, BKMNW.IsPerfect M W Mt) ↔ ∃ Mt', BKMNW.IsPerfect M' W' Mt' := by
  refine ⟨fun ⟨Mt, h⟩ => ⟨_, I.symm.isPerfect (fun v' => ?_) h⟩,
    fun ⟨Mt', h⟩ => ⟨_, I.isPerfect hW h⟩⟩
  rw [hW]; simp [symm]

end Matchings

end MapIso

end CombMap

end PlanarFlow
