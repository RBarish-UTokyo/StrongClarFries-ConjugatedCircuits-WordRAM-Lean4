module

public import PlanarFlow.BKMNW.PmIso

/-!
# The matching network of a plane bipartite graph, as a maximum-flow input

A plane bipartite graph is given in the encoding of `PlanarFlow/Spec.lean` (`Feas`: for every
dart `tl`, `rv`, `fc`, `nx`, `cp`, for every vertex `bp`, `bn`), the colours in the supplies:
a white vertex has `bp = 1`, `bn = 0`, a black vertex `bp = 0`, `bn = 1`; every dart joins a
white and a black vertex and has capacity `bp` of its tail (`PmP.PmIn`).

`PmP.penc d` is the input of the maximum-flow program for the matching network of
`PlanarFlow/BKMNW/Matching.lean`: the same map with a pendant edge at every vertex `v`, drawn
just before the last dart leaving `v` (`PmP.eD`), the pendant neighbours of the white vertices
being the sources and those of the black vertices the sinks. The darts of the input keep their
numbers; the pendant edge of `v` has the darts `N + 2v` (from `v`) and `N + 2v + 1` (to `v`);
its far end is vertex `K + v` (`N` darts and `K` vertices in the input).

* `Feas.wf_of_equiv`, `Feas.mapIso_of_equiv`: an input whose words are those of a map up to
  bijections is well formed, and its map is isomorphic to that map.
* `PmP.penc_wf`, `PmP.pencIso`: `penc d` is well formed, and its map is isomorphic to the map of
  `d` with pendant edges (`PlanarFlow.CombMap.pendant`).
* `PmP.penc_isPlane`, `PmP.penc_rotT`, `PmP.penc_faceT`, `PmP.penc_disj`, `PmP.penc_word_le`:
  the conditions of a maximum-flow input.
* `PmP.penc_match`: **the darts from white vertices carrying one unit in a maximum flow of
  `penc d` form a maximum matching, and it is perfect iff a perfect matching exists.**
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PlanarFlow

open Finset CombMap

namespace Feas

/-! ### Inputs isomorphic to maps -/

section Equiv

variable {d : List ℕ} {D' V' F' : Type*} {M' : CombMap D' V' F'}
  (σ : D' ≃ Fin (nd d)) (τ : V' ≃ Fin (nv d)) (φ : F' ≃ Fin (nf d))
  (hrv : ∀ x, rv d (σ x) = σ (M'.rev x)) (htl : ∀ x, tl d (σ x) = τ (M'.tail x))
  (hfc : ∀ x, fc d (σ x) = φ (M'.face x)) (hnx : ∀ x, nx d (σ x) = σ (M'.next x))
include hrv htl hfc hnx

/-- **An input whose words are those of a map up to bijections is well formed.** -/
theorem wf_of_equiv : Wf d := by
  have key : ∀ i < nd d, ∃ x, (σ x : ℕ) = i := fun i hi => ⟨σ.symm ⟨i, hi⟩, by simp⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi j hj h => ?_, fun i hi => ?_, fun i hi => ?_⟩
  all_goals obtain ⟨x, rfl⟩ := key i hi
  · rw [htl]; exact Fin.isLt _
  · rw [hrv]; exact Fin.isLt _
  · rw [hrv, hrv, M'.rev_rev]
  · rw [hrv]; intro h; exact M'.rev_ne x (σ.injective (Fin.ext h))
  · rw [hfc]; exact Fin.isLt _
  · rw [hnx]; exact Fin.isLt _
  · obtain ⟨y, rfl⟩ := key j hj
    rw [hnx, hnx] at h
    rw [M'.next_injective (σ.injective (Fin.ext h))]
  · rw [hnx, hfc, hfc, M'.face_next]
  · rw [hnx, htl, hrv, htl, M'.tail_next]

/-- **The map of such an input is isomorphic to the map.** -/
def mapIso_of_equiv : MapIso (map (wf_of_equiv σ τ φ hrv htl hfc hnx)) M' where
  σ := σ.symm
  τ := τ.symm
  φ := φ.symm
  rev i := by
    apply σ.injective; apply Fin.ext
    obtain ⟨x, rfl⟩ := σ.surjective i
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact hrv x
  tail i := by
    apply τ.injective; apply Fin.ext
    obtain ⟨x, rfl⟩ := σ.surjective i
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact htl x
  face i := by
    apply φ.injective; apply Fin.ext
    obtain ⟨x, rfl⟩ := σ.surjective i
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact hfc x
  next i := by
    apply σ.injective; apply Fin.ext
    obtain ⟨x, rfl⟩ := σ.surjective i
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact hnx x

end Equiv

/-- The transitive rotations of a map in the index form of the inputs. -/
theorem rotT_of_map {d : List ℕ} (wf : Wf d) (h : (map wf).RotTrans) :
    ∀ i < nd d, ∀ j < nd d, tl d i = tl d j → ∃ k, (fun x => nx d (rv d x))^[k] i = j := by
  intro i hi j hj hij
  obtain ⟨k, hk⟩ := h ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext hij)
  refine ⟨k, ?_⟩
  have e : ∀ (k : ℕ) (x : Fin (nd d)), (((map wf).rot)^[k] x).val =
      (fun x => nx d (rv d x))^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
  exact (e k ⟨i, hi⟩).symm.trans (congrArg Fin.val hk)

/-- The transitive faces of a map in the index form of the inputs. -/
theorem faceT_of_map {d : List ℕ} (wf : Wf d) (h : (map wf).FaceTrans) :
    ∀ i < nd d, ∀ j < nd d, fc d i = fc d j → ∃ k, (nx d)^[k] i = j := by
  intro i hi j hj hij
  obtain ⟨k, hk⟩ := h ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext hij)
  refine ⟨k, ?_⟩
  have e : ∀ (k : ℕ) (x : Fin (nd d)), (((map wf).next)^[k] x).val = (nx d)^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
  exact (e k ⟨i, hi⟩).symm.trans (congrArg Fin.val hk)

/-- The transitive rotations of a map from the index form. -/
theorem map_rotTrans' {d : List ℕ} (wf : Wf d)
    (h : ∀ i < nd d, ∀ j < nd d, tl d i = tl d j → ∃ k, (fun x => nx d (rv d x))^[k] i = j) :
    (map wf).RotTrans := fun a b hab => by
  obtain ⟨k, hk⟩ := h a a.2 b b.2 (congrArg Fin.val hab)
  refine ⟨k, Fin.ext ?_⟩
  have e : ∀ (k : ℕ) (x : Fin (nd d)), (((map wf).rot)^[k] x).val =
      (fun x => nx d (rv d x))^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
  rw [e, hk]

/-- The transitive faces of a map from the index form. -/
theorem map_faceTrans' {d : List ℕ} (wf : Wf d)
    (h : ∀ i < nd d, ∀ j < nd d, fc d i = fc d j → ∃ k, (nx d)^[k] i = j) :
    (map wf).FaceTrans := fun a b hab => by
  obtain ⟨k, hk⟩ := h a a.2 b b.2 (congrArg Fin.val hab)
  refine ⟨k, Fin.ext ?_⟩
  have e : ∀ (k : ℕ) (x : Fin (nd d)), (((map wf).next)^[k] x).val = (nx d)^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
  rw [e, hk]

theorem iteT {α : Sort*} {q : Prop} [Decidable q] (h : q) {a b : α} :
    (if q then a else b) = a := by simp [h]

theorem iteF {α : Sort*} {q : Prop} [Decidable q] (h : ¬ q) {a b : α} :
    (if q then a else b) = b := by simp [h]

theorem diteF {α : Sort*} {q : Prop} [Decidable q] (h : ¬ q) {a : q → α} {b : ¬ q → α} :
    (if hq : q then a hq else b hq) = b h := by simp [h]

theorem word_map_range (f : ℕ → ℕ) {N i : ℕ} :
    word ((List.range N).map f) i = if i < N then f i else 0 := by
  unfold word
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

end Feas

namespace BKMNW

namespace PmP

open Feas

/-! ### The input: a plane bipartite graph -/

/-- The head of a dart. -/
def hdW (d : List ℕ) (i : ℕ) : ℕ := tl d (rv d i)

/-- The input describes a plane bipartite graph, coloured by the supplies, with the capacity of
every dart the supply of its tail, every vertex the tail of a dart, and no word past the
vertex part. -/
structure PmIn (d : List ℕ) : Prop where
  wf : Wf d
  plane : (map wf).IsPlane
  rotT : ∀ i < nd d, ∀ j < nd d, tl d i = tl d j → ∃ k, (fun x => nx d (rv d x))^[k] i = j
  faceT : ∀ i < nd d, ∀ j < nd d, fc d i = fc d j → ∃ k, (nx d)^[k] i = j
  color : ∀ v < nv d, (bp d v = 1 ∧ bn d v = 0) ∨ (bp d v = 0 ∧ bn d v = 1)
  bip : ∀ i < nd d, (bp d (tl d i) = 1 ↔ ¬ bp d (hdW d i) = 1)
  cap : ∀ i < nd d, cp d i = bp d (tl d i)
  dart : ∀ v < nv d, ∃ i < nd d, tl d i = v
  len : d.length = 5 * nd d + 3 + 2 * nv d

/-- The last dart leaving `v` among the first `k`. -/
def eK (d : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, v => if tl d k = v then k else eK d k v

/-- The dart before which the pendant edge of `v` is drawn: the last dart leaving `v`. -/
def eD (d : List ℕ) (v : ℕ) : ℕ := eK d (nd d) v

theorem eK_spec (d : List ℕ) (v : ℕ) :
    ∀ k, (∃ i < k, tl d i = v) → eK d k v < k ∧ tl d (eK d k v) = v := by
  intro k
  induction k with
  | zero => rintro ⟨i, hi, -⟩; omega
  | succ k ih =>
    rintro ⟨i, hi, hv⟩
    simp only [eK]
    split_ifs with h
    · exact ⟨by omega, h⟩
    · have hik : i < k := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
        · exact h'
        · exact absurd hv h
      have := ih ⟨i, hik, hv⟩; omega

/-! ### The network -/

/-- The number of darts of the network. -/
def pnd (d : List ℕ) : ℕ := nd d + 2 * nv d

/-- The next dart of an input dart in the network. -/
def nxP (d : List ℕ) (i : ℕ) : ℕ :=
  if nx d i = eD d (hdW d i) then nd d + 2 * hdW d i else nx d i

/-- Word `r` of dart `i` of the network. -/
def dW (d : List ℕ) (i r : ℕ) : ℕ :=
  if i < nd d then
    (if r = 0 then tl d i else if r = 1 then rv d i else if r = 2 then fc d i
      else if r = 3 then nxP d i else cp d i)
  else if (i - nd d) % 2 = 0 then
    (if r = 0 then (i - nd d) / 2 else if r = 1 then i + 1
      else if r = 2 then fc d (eD d ((i - nd d) / 2)) else if r = 3 then i + 1
      else bn d ((i - nd d) / 2))
  else
    (if r = 0 then nv d + (i - nd d) / 2 else if r = 1 then i - 1
      else if r = 2 then fc d (eD d ((i - nd d) / 2)) else if r = 3 then eD d ((i - nd d) / 2)
      else bp d ((i - nd d) / 2))

/-- Word `r` of vertex `v` of the network. -/
def vW (d : List ℕ) (v r : ℕ) : ℕ :=
  if v < nv d then 0 else if r = 0 then bp d (v - nv d) else bn d (v - nv d)

/-- Word `j` of the network. -/
def pw (d : List ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 2 * nv d else if j = 1 then nf d else if j = 2 then pnd d
  else if j < 3 + 5 * pnd d then dW d ((j - 3) / 5) ((j - 3) % 5)
  else vW d ((j - 3 - 5 * pnd d) / 2) ((j - 3 - 5 * pnd d) % 2)

/-- The length of the network. -/
def pLen (d : List ℕ) : ℕ := 3 + 5 * pnd d + 4 * nv d

/-- **The matching network**, as an input of the maximum-flow program. -/
def penc (d : List ℕ) : List ℕ := (List.range (pLen d)).map (pw d)

section words

variable {d : List ℕ}

theorem word_penc (j : ℕ) : word (penc d) j = if j < pLen d then pw d j else 0 :=
  word_map_range _

theorem nv_penc : nv (penc d) = 2 * nv d := by
  rw [nv, word_penc, iteT (by unfold pLen; omega), pw]; simp

theorem nf_penc : nf (penc d) = nf d := by
  rw [nf, word_penc, iteT (by unfold pLen; omega), pw]; simp

theorem nd_penc : nd (penc d) = pnd d := by
  rw [nd, word_penc, iteT (by unfold pLen; omega), pw]; simp

theorem dart_penc {i r : ℕ} (hi : i < pnd d) (hr : r < 5) :
    word (penc d) (i * 5 + 3 + r) = dW d i r := by
  rw [word_penc, iteT (by unfold pLen; omega), pw, iteF (by omega), iteF (by omega),
    iteF (by omega), iteT (by omega)]
  congr 1 <;> omega

theorem tl_penc {i : ℕ} (hi : i < pnd d) : tl (penc d) i = dW d i 0 := by
  unfold tl; simpa using dart_penc (d := d) hi (r := 0) (by omega)
theorem rv_penc {i : ℕ} (hi : i < pnd d) : rv (penc d) i = dW d i 1 := by
  unfold rv; exact dart_penc hi (r := 1) (by omega)
theorem fc_penc {i : ℕ} (hi : i < pnd d) : fc (penc d) i = dW d i 2 := by
  unfold fc; rw [show i * 5 + 3 + 1 + 1 = i * 5 + 3 + 2 by omega]; exact dart_penc hi (by omega)
theorem nx_penc {i : ℕ} (hi : i < pnd d) : nx (penc d) i = dW d i 3 := by
  unfold nx; rw [show i * 5 + 6 = i * 5 + 3 + 3 by omega]; exact dart_penc hi (by omega)
theorem cp_penc {i : ℕ} (hi : i < pnd d) : cp (penc d) i = dW d i 4 := by
  unfold cp; rw [show i * 5 + 3 + 1 + 1 + 2 = i * 5 + 3 + 4 by omega]
  exact dart_penc hi (by omega)

theorem vert_penc {v r : ℕ} (hv : v < 2 * nv d) (hr : r < 2) :
    word (penc d) (v * 2 + (nd (penc d) * 5 + 3) + r) = vW d v r := by
  rw [nd_penc, word_penc, iteT (by unfold pLen; omega), pw, iteF (by omega),
    iteF (by omega), iteF (by omega), iteF (by omega)]
  congr 1 <;> omega

theorem bp_penc {v : ℕ} (hv : v < 2 * nv d) : bp (penc d) v = vW d v 0 := by
  unfold bp; simpa using vert_penc (d := d) hv (r := 0) (by omega)

theorem bn_penc {v : ℕ} (hv : v < 2 * nv d) : bn (penc d) v = vW d v 1 := by
  unfold bn; exact vert_penc (d := d) hv (r := 1) (by omega)

end words

/-! ### The isomorphism with the map with pendant edges -/

section iso

variable {d : List ℕ} (h : PmIn d)
include h

theorem eD_spec {v : ℕ} (hv : v < nv d) : eD d v < nd d ∧ tl d (eD d v) = v :=
  eK_spec d v _ (h.dart v hv)

/-- The pendant darts. -/
def eF (v : Fin (nv d)) : Fin (nd d) := ⟨eD d v, (eD_spec h v.2).1⟩

theorem heF (v : Fin (nv d)) : (map h.wf).tail (eF h v) = v := Fin.ext (eD_spec h v.2).2

/-- The map with pendant edges. -/
abbrev pmap := (map h.wf).pendant (eF h) (heF h)

omit h in
/-- The numbering of the darts of the network. -/
def dnum : Fin (nd d) ⊕ (Fin (nv d) × Bool) → ℕ
  | .inl i => i
  | .inr (v, true) => nd d + 2 * v
  | .inr (v, false) => nd d + 2 * v + 1

omit h in
theorem dnum_lt (x : Fin (nd d) ⊕ (Fin (nv d) × Bool)) : dnum x < pnd d := by
  rcases x with i | ⟨v, _ | _⟩ <;> simp only [dnum, pnd] <;> omega

omit h in
/-- The darts of the network. -/
def dEquiv : Fin (nd d) ⊕ (Fin (nv d) × Bool) ≃ Fin (pnd d) where
  toFun x := ⟨dnum x, dnum_lt x⟩
  invFun j := if hj : (j : ℕ) < nd d then .inl ⟨j, hj⟩ else
    .inr (⟨((j : ℕ) - nd d) / 2, by have := j.2; unfold pnd at this; omega⟩,
      decide (((j : ℕ) - nd d) % 2 = 0))
  left_inv x := by
    rcases x with i | ⟨v, _ | _⟩
    · simp [dnum]
    · have h1 : ¬ (nd d + 2 * (v : ℕ) + 1 < nd d) := by omega
      have h2 : (nd d + 2 * (v : ℕ) + 1 - nd d) / 2 = v := by omega
      have h3 : ¬ (nd d + 2 * (v : ℕ) + 1 - nd d) % 2 = 0 := by omega
      simp only [dnum, h1, h2, h3, dite_false, decide_false]
    · have h1 : ¬ (nd d + 2 * (v : ℕ) < nd d) := by omega
      have h2 : (nd d + 2 * (v : ℕ) - nd d) / 2 = v := by omega
      have h3 : (nd d + 2 * (v : ℕ) - nd d) % 2 = 0 := by omega
      simp only [dnum, h1, h2, h3, dite_false, decide_true]
  right_inv j := by
    apply Fin.ext
    by_cases hj : (j : ℕ) < nd d
    · simp [hj, dnum]
    · simp only [hj, dite_false]
      by_cases h2 : ((j : ℕ) - nd d) % 2 = 0
      · simp only [h2, decide_true, dnum]; omega
      · simp only [h2, decide_false, dnum]; omega

omit h in
/-- The vertices of the network. -/
def vEquiv : Fin (nv d) ⊕ Fin (nv d) ≃ Fin (2 * nv d) :=
  finSumFinEquiv.trans (finCongr (by omega))

omit h in
theorem vEquiv_inl (v : Fin (nv d)) : ((vEquiv (.inl v) : Fin (2 * nv d)) : ℕ) = v := by
  simp [vEquiv]

omit h in
theorem vEquiv_inr (v : Fin (nv d)) :
    ((vEquiv (.inr v) : Fin (2 * nv d)) : ℕ) = nv d + v := by
  simp [vEquiv]; try omega

omit h in
theorem dW_inl (i : Fin (nd d)) (r : ℕ) :
    dW d i r = (if r = 0 then tl d i else if r = 1 then rv d i else if r = 2 then fc d i
      else if r = 3 then nxP d i else cp d i) := by
  rw [dW, iteT i.2]

omit h in
theorem dW_true (v : Fin (nv d)) (r : ℕ) :
    dW d (nd d + 2 * v) r = (if r = 0 then (v : ℕ) else if r = 1 then nd d + 2 * v + 1
      else if r = 2 then fc d (eD d v) else if r = 3 then nd d + 2 * v + 1 else bn d v) := by
  rw [dW, iteF (by omega), iteT (by omega)]
  have e : (nd d + 2 * v - nd d) / 2 = v := by omega
  rw [e]

omit h in
theorem dW_false (v : Fin (nv d)) (r : ℕ) :
    dW d (nd d + 2 * v + 1) r = (if r = 0 then nv d + v else if r = 1 then nd d + 2 * v
      else if r = 2 then fc d (eD d v) else if r = 3 then eD d v else bp d v) := by
  rw [dW, iteF (by omega), iteF (by omega)]
  have e : (nd d + 2 * v + 1 - nd d) / 2 = v := by omega
  rw [e, show nd d + 2 * v + 1 - 1 = nd d + 2 * v by omega]

omit h in
/-- The darts, as darts of the input. -/
def dE : Fin (nd d) ⊕ (Fin (nv d) × Bool) ≃ Fin (nd (penc d)) :=
  dEquiv.trans (finCongr nd_penc.symm)

omit h in
/-- The vertices, as vertices of the input. -/
def vE : Fin (nv d) ⊕ Fin (nv d) ≃ Fin (nv (penc d)) :=
  vEquiv.trans (finCongr nv_penc.symm)

omit h in
/-- The faces, as faces of the input. -/
def fE : Fin (nf d) ≃ Fin (nf (penc d)) := finCongr nf_penc.symm

omit h in
theorem dE_val (x : Fin (nd d) ⊕ (Fin (nv d) × Bool)) : ((dE x : Fin _) : ℕ) = dnum x := rfl

theorem hrvP (x : Fin (nd d) ⊕ (Fin (nv d) × Bool)) :
    rv (penc d) (dE x) = dE ((pmap h).rev x) := by
  rw [dE_val, rv_penc (dnum_lt x), dE_val]
  rcases x with i | ⟨v, _ | _⟩
  · simp only [dnum, dW_inl]; simp; rfl
  · simp only [dnum, dW_false]; simp [pRev, pendant]
  · simp only [dnum, dW_true]; simp [pRev, pendant]

theorem htlP (x : Fin (nd d) ⊕ (Fin (nv d) × Bool)) :
    tl (penc d) (dE x) = vE ((pmap h).tail x) := by
  rw [dE_val, tl_penc (dnum_lt x)]
  rcases x with i | ⟨v, _ | _⟩
  · simp only [dnum, dW_inl]; simp [vE, vEquiv_inl, pTail, pendant]; rfl
  · simp only [dnum, dW_false]; simp [vE, vEquiv, pTail, pendant]; try omega
  · simp only [dnum, dW_true]; simp [vE, vEquiv, pTail, pendant]; try omega

theorem hfcP (x : Fin (nd d) ⊕ (Fin (nv d) × Bool)) :
    fc (penc d) (dE x) = fE ((pmap h).face x) := by
  rw [dE_val, fc_penc (dnum_lt x)]
  rcases x with i | ⟨v, _ | _⟩
  · simp only [dnum, dW_inl]; simp [fE, pFace, pendant]; rfl
  · simp only [dnum, dW_false]; simp [fE, pFace, pendant]; rfl
  · simp only [dnum, dW_true]; simp [fE, pFace, pendant]; rfl

theorem hnxP (x : Fin (nd d) ⊕ (Fin (nv d) × Bool)) :
    nx (penc d) (dE x) = dE ((pmap h).next x) := by
  rw [dE_val, nx_penc (dnum_lt x), dE_val]
  rcases x with i | ⟨v, _ | _⟩
  · simp only [dnum, dW_inl]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
    show nxP d i = dnum (pNext (map h.wf) (eF h) (.inl i))
    rw [show pNext (map h.wf) (eF h) (.inl i) = if (map h.wf).next i = eF h ((map h.wf).head i)
      then .inr ((map h.wf).head i, true) else .inl ((map h.wf).next i) from rfl]
    unfold nxP
    have e : ((map h.wf).next i = eF h ((map h.wf).head i)) ↔ nx d i = eD d (hdW d i) := by
      rw [Fin.ext_iff]; rfl
    by_cases hc : nx d i = eD d (hdW d i)
    · rw [iteT hc, iteT (e.2 hc)]; rfl
    · rw [iteF hc, iteF (fun h' => hc (e.1 h'))]; rfl
  · simp only [dnum, dW_false]; simp [pNext, pendant, eF]
  · simp only [dnum, dW_true]; simp [pNext, pendant]

/-- **`penc d` is well formed.** -/
theorem penc_wf : Wf (penc d) :=
  wf_of_equiv (M' := pmap h) dE vE fE (hrvP h) (htlP h) (hfcP h) (hnxP h)

/-- **The map of `penc d` is the map of `d` with pendant edges.** -/
def pencIso : MapIso (map (penc_wf h)) (pmap h) :=
  mapIso_of_equiv (M' := pmap h) dE vE fE (hrvP h) (htlP h) (hfcP h) (hnxP h)

theorem pencIso_τ_symm (x : Fin (nv d) ⊕ Fin (nv d)) : (pencIso h).τ.symm x = vE x := rfl

/-! ### The conditions of a maximum-flow input -/

theorem penc_isPlane : (map (penc_wf h)).IsPlane :=
  (pencIso h).isPlane (pendant_isPlane (heF h) h.plane)

theorem penc_rotT : ∀ i < nd (penc d), ∀ j < nd (penc d), tl (penc d) i = tl (penc d) j →
    ∃ k, (fun x => nx (penc d) (rv (penc d) x))^[k] i = j :=
  rotT_of_map _ ((pencIso h).rotTrans (pendant_rotTrans (heF h) (map_rotTrans' h.wf h.rotT)))

theorem penc_faceT : ∀ i < nd (penc d), ∀ j < nd (penc d), fc (penc d) i = fc (penc d) j →
    ∃ k, (nx (penc d))^[k] i = j :=
  faceT_of_map _ ((pencIso h).faceTrans (pendant_faceTrans (heF h) (map_faceTrans' h.wf h.faceT)))

theorem penc_disj : ∀ v < nv (penc d), bp (penc d) v = 0 ∨ bn (penc d) v = 0 := by
  intro v hv
  rw [nv_penc] at hv
  rw [bp_penc hv, bn_penc hv]
  by_cases h1 : v < nv d
  · left; simp [vW, h1]
  · rcases h.color (v - nv d) (by omega) with h2 | h2
    · right; simp [vW, h1, h2.2]
    · left; simp [vW, h1, h2.1]

theorem bp_le (v : ℕ) : bp d v ≤ 1 := by
  by_cases hv : v < nv d
  · rcases h.color v hv with h2 | h2 <;> omega
  · -- past the vertex part: no word
    have : d.length ≤ v * 2 + (nd d * 5 + 3) := by rw [h.len]; omega
    simp only [bp, word]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]; simp

theorem bn_le (v : ℕ) : bn d v ≤ 1 := by
  by_cases hv : v < nv d
  · rcases h.color v hv with h2 | h2 <;> omega
  · have : d.length ≤ v * 2 + (nd d * 5 + 3) + 1 := by rw [h.len]; omega
    simp only [bn, word]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]; simp

theorem dW_cp_le {i : ℕ} (_hi : i < pnd d) : dW d i 4 ≤ 1 := by
  have e0 : ¬ (4 : ℕ) = 0 := by decide
  have e1 : ¬ (4 : ℕ) = 1 := by decide
  have e2 : ¬ (4 : ℕ) = 2 := by decide
  have e3 : ¬ (4 : ℕ) = 3 := by decide
  by_cases h1 : i < nd d
  · rw [dW, iteT h1, iteF e0, iteF e1, iteF e2, iteF e3, h.cap i h1]; exact bp_le h _
  · by_cases h2 : (i - nd d) % 2 = 0
    · rw [dW, iteF h1, iteT h2, iteF e0, iteF e1, iteF e2, iteF e3]; exact bn_le h _
    · rw [dW, iteF h1, iteF h2, iteF e0, iteF e1, iteF e2, iteF e3]; exact bp_le h _

theorem cp_penc_le {i : ℕ} (hi : i < nd (penc d)) : cp (penc d) i ≤ 1 := by
  rw [nd_penc] at hi; rw [cp_penc hi]; exact dW_cp_le h hi

/-- **The words of `penc d` are at most `pnd d + nf d`.** -/
theorem penc_word_le (j : ℕ) : word (penc d) j ≤ pnd d + nf d := by
  have wfP := penc_wf h
  have hp : pnd d = nd d + 2 * nv d := rfl
  rw [word_penc]
  split_ifs with hj
  swap; · omega
  simp only [pLen] at hj
  unfold pw
  split_ifs with h0 h1 h2 h3
  · unfold pnd; omega
  · omega
  · omega
  · -- a dart word
    have hi : (j - 3) / 5 < pnd d := by omega
    have hr : (j - 3) % 5 < 5 := Nat.mod_lt _ (by omega)
    have hdn := nd_penc (d := d)
    have hnv := nv_penc (d := d)
    have hnf := nf_penc (d := d)
    have e : ∀ r < 5, dW d ((j - 3) / 5) r ≤ pnd d + nf d := by
      intro r hr
      have hi' : (j - 3) / 5 < nd (penc d) := by omega
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · rw [← tl_penc hi]; have := wfP.tl_lt _ hi'; unfold pnd at *; omega
      · rw [← rv_penc hi]; have := wfP.rv_lt _ hi'; omega
      · rw [← fc_penc hi]; have := wfP.fc_lt _ hi'; omega
      · rw [← nx_penc hi]; have := wfP.nx_lt _ hi'; omega
      · have := dW_cp_le h hi; omega
    exact e _ hr
  · unfold vW
    split_ifs
    · omega
    · have := bp_le h ((j - 3 - 5 * pnd d) / 2 - nv d); omega
    · have := bn_le h ((j - 3 - 5 * pnd d) / 2 - nv d); omega

/-! ### Maximum flows and maximum matchings -/

/-- The white vertices. -/
def wht (d : List ℕ) (v : Fin (nv d)) : Prop := bp d v = 1

instance (d : List ℕ) : DecidablePred (wht d) := fun v => by unfold wht; infer_instance

theorem hbipP : ∀ i, wht d ((map h.wf).tail i) ↔ ¬ wht d ((map h.wf).head i) := fun i =>
  h.bip i i.2

/-- The capacities agree with those of the matching network. -/
theorem ucap_penc (x : Fin (nd d) ⊕ (Fin (nv d) × Bool)) :
    ucap (penc d) (dE x) = mcap (map h.wf) (wht d) x := by
  unfold ucap
  rw [dE_val, cp_penc (dnum_lt x)]
  rcases x with i | ⟨v, _ | _⟩
  · simp only [dnum, dW_inl]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff, mcap, wht]
    rw [h.cap i i.2]
    show ((bp d (tl d i) : ℕ) : ℤ) = if bp d ((map h.wf).tail i) = 1 then 1 else 0
    show ((bp d (tl d i) : ℕ) : ℤ) = if bp d (tl d i) = 1 then 1 else 0
    rcases h.color _ (h.wf.tl_lt i i.2) with h2 | h2 <;> simp [h2.1]
  · simp only [dnum, dW_false]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff, mcap, wht]
    rcases h.color _ v.2 with h2 | h2 <;> simp [h2.1]
  · simp only [dnum, dW_true]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff, mcap, wht]
    rcases h.color _ v.2 with h2 | h2 <;> simp [h2.1, h2.2]

/-- The sources of `penc d`: the vertices with `bp ≠ 0`. -/
def srcP (d : List ℕ) : Finset (Fin (nv (penc d))) := univ.filter fun v => bp (penc d) v ≠ 0

/-- The sinks of `penc d`: the vertices with `bn ≠ 0`. -/
def snkP (d : List ℕ) : Finset (Fin (nv (penc d))) := univ.filter fun v => bn (penc d) v ≠ 0

omit h in
theorem bp_vE (x : Fin (nv d) ⊕ Fin (nv d)) :
    bp (penc d) (vE x) = match x with | .inl _ => 0 | .inr v => bp d v := by
  have hlt : ((vE x : Fin _) : ℕ) < 2 * nv d := by
    have h2 := (vE x).isLt; have h3 : nv (penc d) = 2 * nv d := nv_penc; omega
  rw [bp_penc hlt]
  rcases x with v | v
  · show vW d (vEquiv (.inl v) : Fin _) 0 = 0
    rw [vEquiv_inl, vW, iteT v.2]
  · show vW d (vEquiv (.inr v) : Fin _) 0 = bp d v
    rw [vEquiv_inr, vW, iteF (by omega)]; simp

omit h in
theorem bn_vE (x : Fin (nv d) ⊕ Fin (nv d)) :
    bn (penc d) (vE x) = match x with | .inl _ => 0 | .inr v => bn d v := by
  have hlt : ((vE x : Fin _) : ℕ) < 2 * nv d := by
    have h2 := (vE x).isLt; have h3 : nv (penc d) = 2 * nv d := nv_penc; omega
  rw [bn_penc hlt]
  rcases x with v | v
  · show vW d (vEquiv (.inl v) : Fin _) 1 = 0
    rw [vEquiv_inl, vW, iteT v.2]
  · show vW d (vEquiv (.inr v) : Fin _) 1 = bn d v
    rw [vEquiv_inr, vW, iteF (by omega)]; simp

theorem srcP_iff (x : Fin (nv d) ⊕ Fin (nv d)) :
    (pencIso h).τ.symm x ∈ srcP d ↔ x ∈ mS (wht d) := by
  rw [pencIso_τ_symm]
  simp only [srcP, mem_filter, mem_univ, true_and, bp_vE, mS, mem_image]
  rcases x with v | v
  · simp
  · simp only [Sum.inr.injEq, exists_eq_right, wht]
    rcases h.color _ v.2 with h2 | h2 <;> simp [h2.1]

theorem snkP_iff (x : Fin (nv d) ⊕ Fin (nv d)) :
    (pencIso h).τ.symm x ∈ snkP d ↔ x ∈ mT (wht d) := by
  rw [pencIso_τ_symm]
  simp only [snkP, mem_filter, mem_univ, true_and, bn_vE, mT, mem_image]
  rcases x with v | v
  · simp
  · simp only [Sum.inr.injEq, exists_eq_right, wht]
    rcases h.color _ v.2 with h2 | h2 <;> simp [h2.1, h2.2]

/-- The matching of a flow on `penc d`: the darts of `d` from white vertices carrying one
unit. -/
def mt (f : Fin (nd (penc d)) → ℤ) : Finset (Fin (nd d)) :=
  univ.filter fun i => wht d ((map h.wf).tail i) ∧ f (dE (.inl i)) = 1

/-- **A maximum flow of `penc d` gives a maximum matching, perfect iff a perfect matching
exists.** -/
theorem penc_match {f : Fin (nd (penc d)) → ℤ}
    (hf : IsFlow (map (penc_wf h)) (ucap (penc d)) (srcP d) (snkP d) f)
    (hmax : ∀ g, IsFlow (map (penc_wf h)) (ucap (penc d)) (srcP d) (snkP d) g →
      val (map (penc_wf h)) (srcP d) g ≤ val (map (penc_wf h)) (srcP d) f) :
    IsMatching (map h.wf) (wht d) (mt h f) ∧
      (∀ Mt, IsMatching (map h.wf) (wht d) Mt → Mt.card ≤ (mt h f).card) ∧
      ((∃ Mt, IsPerfect (map h.wf) (wht d) Mt) ↔ IsPerfect (map h.wf) (wht d) (mt h f)) := by
  classical
  have I := (pencIso h).symm
  have hu : ∀ x, mcap (map h.wf) (wht d) x = ucap (penc d) ((pencIso h).symm.σ x) := fun x =>
    (ucap_penc h x).symm
  have hS : ∀ x, x ∈ mS (wht d) ↔ (pencIso h).symm.τ x ∈ srcP d := fun x => (srcP_iff h x).symm
  have hT : ∀ x, x ∈ mT (wht d) ↔ (pencIso h).symm.τ x ∈ snkP d := fun x => (snkP_iff h x).symm
  have hM : IsMax (pmap h) (mcap (map h.wf) (wht d)) (mS (wht d)) (mT (wht d))
      (fun x => f ((pencIso h).symm.σ x)) := (pencIso h).symm.isMax hu hS hT ⟨hf, hmax⟩
  have hmt : matchOf (map h.wf) (wht d) (fun x => f ((pencIso h).symm.σ x)) = mt h f := rfl
  obtain ⟨hm, hcard⟩ := matchOf_max (heF h) (hbipP h) hM
  rw [hmt] at hm hcard
  refine ⟨hm, hcard, fun ⟨Mt, hMt⟩ => ?_, fun hp => ⟨_, hp⟩⟩
  have hpf := (exists_perfect_iff (heF h) (hbipP h) hM).1 ⟨Mt, hMt⟩
  rw [hmt] at hpf
  obtain ⟨h1, h2⟩ := hpf
  obtain ⟨-, -, s1, s2⟩ := hm.card_le (hbipP h)
  obtain ⟨e1, e2, -, -⟩ := hm.card_le (hbipP h)
  refine ⟨hm, fun v hv => ?_, fun v hv => ?_⟩
  · have : (mt h f).image (map h.wf).tail = univ.filter (wht d) :=
      eq_of_subset_of_card_le s1 (by omega)
    have hv' : v ∈ (mt h f).image (map h.wf).tail := by rw [this]; simpa using hv
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv'
    exact ⟨i, hi, rfl⟩
  · have : (mt h f).image (map h.wf).head = univ.filter fun v => ¬ wht d v :=
      eq_of_subset_of_card_le s2 (by omega)
    have hv' : v ∈ (mt h f).image (map h.wf).head := by rw [this]; simpa using hv
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv'
    exact ⟨i, hi, rfl⟩

end iso

end PmP

end BKMNW

end PlanarFlow
