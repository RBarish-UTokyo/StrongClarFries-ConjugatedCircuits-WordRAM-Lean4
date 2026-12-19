module

public import Kasteleyn.Machine.OrientBridge
public import Kasteleyn.Machine.Ray

/-!
# Running the path program on a rotation system

The input of `Orient.ray` for a rotation system `M`, a root face `f₀` and a target face `t` is
the encoding `Orient.rotEnc` followed by the index of `t`. The program `Orient.orient` runs on the
same input. The slots printed by `ray` are the slots of a walk of darts `FacePath` from `t` to
`f₀`: each dart lies on the current face and leads to the face on the other side of its edge.

## Main results

* `Kasteleyn.Orient.OEnc.append`: appending a word to a well-formed input keeps it well formed.
* `Kasteleyn.Orient.ray_rotationSystem`: the path from a face to the root face, in linear time.
* `Kasteleyn.Orient.orient_rotationSystem'`: the orientation program on the same input.
-/

@[expose] public section

namespace Kasteleyn

namespace Orient

open Finset SimpleGraph WordRAM WordRAM.Machine WordRAM.Machine.Stmt

/-! ### Appending a word -/

section append
variable {d : List ℕ} {W t : ℕ}

theorem word_append_lt {j : ℕ} (hj : j < d.length) : word (d ++ [t]) j = word d j := by
  simp [word, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem word_append_len : word (d ++ [t]) d.length = t := by
  simp [word, List.getD_eq_getElem?_getD]

theorem word_append_gt {j : ℕ} (hj : d.length < j) : word (d ++ [t]) j = 0 := by
  simp only [word, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by simp; omega)]; rfl

variable (hl : d.length = 4 + nf d + 3 * nd d)
include hl

theorem nf_append : nf (d ++ [t]) = nf d := word_append_lt (by omega)
theorem nd_append : nd (d ++ [t]) = nd d := word_append_lt (by omega)
theorem root_append : root (d ++ [t]) = root d := word_append_lt (by omega)
theorem off_append {u : ℕ} (hu : u ≤ nf d) : off (d ++ [t]) u = off d u :=
  word_append_lt (by omega)
theorem tg_append {i : ℕ} (hi : i < nd d) : tg (d ++ [t]) i = tg d i := by
  unfold tg; rw [nf_append hl]; exact word_append_lt (by omega)
theorem rv_append {i : ℕ} (hi : i < nd d) : rv (d ++ [t]) i = rv d i := by
  unfold rv; rw [nf_append hl]; exact word_append_lt (by omega)
theorem ini_append {i : ℕ} (hi : i < nd d) : ini (d ++ [t]) i = ini d i := by
  unfold ini; rw [nf_append hl]; exact word_append_lt (by omega)
theorem target_append : target (d ++ [t]) = t := by
  unfold target; rw [nf_append hl, nd_append hl, ← hl]; exact word_append_len

theorem inFace_append {u i : ℕ} (hu : u < nf d) : InFace (d ++ [t]) u i ↔ InFace d u i := by
  unfold InFace; rw [off_append hl hu.le, off_append hl hu]

/-- **Appending a word** to a well-formed input of the right length keeps it well formed. -/
theorem OEnc.append (he : OEnc d W) (ht : t ≤ W) : OEnc (d ++ [t]) W := by
  have hF := nf_append (t := t) hl
  have hS := nd_append (t := t) hl
  have hinS : ∀ {u i}, u < nf d → InFace d u i → i < nd d := fun hu h => inFace_lt he hu h
  refine ⟨fun j => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy j d.length with h | h | h
    · rw [word_append_lt h]; exact he.word_le j
    · rw [h, word_append_len]; exact ht
    · rw [word_append_gt h]; exact Nat.zero_le _
  · rw [hF, hS]; exact he.size
  · rw [off_append hl (Nat.zero_le _)]; exact he.off_zero
  · rw [hF, hS, off_append hl le_rfl]; exact he.off_last
  · intro u hu; rw [hF] at hu
    rw [off_append hl hu.le, off_append hl hu]; exact he.off_mono u hu
  · rw [root_append hl, hF]; exact he.root_lt
  · intro i hi; rw [hS] at hi; rw [tg_append hl hi, hF]; exact he.tg_lt i hi
  · intro i hi; rw [hS] at hi; rw [rv_append hl hi, hS]; exact he.rv_lt i hi
  · intro u hu i h; rw [hF] at hu; rw [inFace_append hl hu] at h
    have hi := hinS hu h
    rw [tg_append hl hi, rv_append hl hi, inFace_append hl (he.tg_lt i hi)]
    exact he.rv_face u hu i h
  · intro u hu i h; rw [hF] at hu; rw [inFace_append hl hu] at h
    have hi := hinS hu h
    rw [rv_append hl hi, tg_append hl (he.rv_lt i hi)]
    exact he.tg_rv u hu i h
  · intro i hi; rw [hS] at hi
    rw [rv_append hl hi, rv_append hl (he.rv_lt i hi)]; exact he.rv_rv i hi
  · intro i hi; rw [hS] at hi; rw [ini_append hl hi]; exact he.ini_le i hi
  · intro i hi; rw [hS] at hi
    rw [rv_append hl hi, ini_append hl hi, ini_append hl (he.rv_lt i hi)]; exact he.ini_rv i hi
  · intro v hv; rw [hF] at hv
    rw [root_append hl]
    have hc := he.conn v hv
    induction hc with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨ha, i, hi, rfl⟩ := h
      refine (ih ha).tail ⟨by rw [hF]; exact ha, i, (inFace_append hl ha).2 hi, ?_⟩
      exact tg_append hl (hinS ha hi)

end append

/-! ### Walks of darts across faces -/

section rot

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {M : RotationSystem G} {eF : M.Face ≃ Fin (Fintype.card M.Face)}
  {eD : G.Dart ≃ Fin (Fintype.card G.Dart)}

/-- A walk of darts from face `f` to face `g`: each dart lies on the current face, and the walk
continues on the face of its reverse. -/
def FacePath (M : RotationSystem G) : M.Face → List G.Dart → M.Face → Prop
  | f, [], g => f = g
  | f, x :: L, g => M.face x = f ∧ FacePath M (M.face x.symm) L g

theorem rotEnc_length (f₀ : M.Face) :
    (rotEnc M eF eD f₀).length =
      4 + nf (rotEnc M eF eD f₀) + 3 * nd (rotEnc M eF eD f₀) := by
  have hnf : nf (rotEnc M eF eD f₀) = Fintype.card M.Face := nf_enc
  have hnd : nd (rotEnc M eF eD f₀) = Fintype.card G.Dart := nd_enc
  rw [hnf, hnd]; exact length_enc

/-- A walk of slots between faces decodes to a walk of darts. -/
theorem facePath_of_sPath (f₀ : M.Face) :
    ∀ (L : List ℕ) (f g : M.Face),
      SPath (rotEnc M eF eD f₀) (eF f) L (eF g) →
      ∃ Ld : List G.Dart, FacePath M f Ld g ∧ Ld.map (pos M eF eD) = L
  | [], f, g, h => ⟨[], eF.injective (Fin.ext h), rfl⟩
  | i :: L, f, g, ⟨hi, hL⟩ => by
    have hiS : i < Fintype.card G.Dart := by
      have := hi.2; unfold rotEnc at this; rw [off_enc (eF f).2] at this
      exact this.trans_le (ofs_le _)
    obtain ⟨x, rfl⟩ := exists_pos (M := M) (eF := eF) (eD := eD) hiS
    have hxf : M.face x = f :=
      eF.injective (Fin.ext ((inFace_iff (eD := eD) f₀ x (eF f).2).1 hi))
    rw [tg_pos] at hL
    obtain ⟨Ld, hLd, hmap⟩ := facePath_of_sPath f₀ L (M.face x.symm) g hL
    exact ⟨x :: Ld, ⟨hxf, hLd⟩, by simp [hmap]⟩

/-- **The path from a face to the root face, in linear time.** The program `ray` halts within
`26 F + 37 S + 34` steps and prints, for every slot, how often a walk of darts from `t` to `f₀`
uses the dart in that slot. -/
theorem ray_rotationSystem (hG : G.Connected) (f₀ t : M.Face) :
    ∃ Ld : List G.Dart, FacePath M t Ld f₀ ∧ Ld.length ≤ Fintype.card M.Face ∧
      RunsWithin (compile ray 0 ++ [Instr.halt]) (inp (rotEnc M eF eD f₀ ++ [(eF t : ℕ)])) (rotW M)
        (26 * Fintype.card M.Face + 37 * Fintype.card G.Dart + 34)
        ((List.range (Fintype.card G.Dart)).map ((Ld.map (pos M eF eD)).count ·)) := by
  have hl := rotEnc_length (eF := eF) (eD := eD) f₀
  have he := (oEnc_rotEnc (eF := eF) (eD := eD) hG f₀).append hl
    (t := eF t) (by unfold rotW; have := (eF t).2; omega)
  have hnf : nf (rotEnc M eF eD f₀) = Fintype.card M.Face := nf_enc
  have hnd : nd (rotEnc M eF eD f₀) = Fintype.card G.Dart := nd_enc
  have htg := target_append (t := (eF t : ℕ)) hl
  obtain ⟨L, hL, hlen, hR⟩ := ray_runsWithin he (by rw [htg, nf_append hl, hnf]; exact (eF t).2)
  rw [nf_append hl, nd_append hl, hnf, hnd] at hR
  rw [htg, root_append hl] at hL
  have hroot : root (rotEnc M eF eD f₀) = eF f₀ := root_enc
  rw [hroot] at hL
  have hL' : SPath (rotEnc M eF eD f₀) (eF t) L (eF f₀) := by
    -- the walk only uses slots of the original input
    clear hR
    revert hL
    suffices ∀ (L : List ℕ) (u : ℕ), u < Fintype.card M.Face →
        SPath (rotEnc M eF eD f₀ ++ [(eF t : ℕ)]) u L (eF f₀) →
        SPath (rotEnc M eF eD f₀) u L (eF f₀) from this L _ (eF t).2
    intro L
    induction L with
    | nil => intro u _ h; exact h
    | cons i L ih =>
      intro u hu h
      obtain ⟨hi, hL⟩ := h
      have hu' : u < nf (rotEnc M eF eD f₀) := by rw [hnf]; exact hu
      rw [inFace_append hl hu'] at hi
      have hiS := inFace_lt (oEnc_rotEnc (eF := eF) (eD := eD) hG f₀) hu' hi
      rw [tg_append hl hiS] at hL
      have htF := (oEnc_rotEnc (eF := eF) (eD := eD) hG f₀).tg_lt i hiS
      rw [hnf] at htF
      exact ⟨hi, ih _ htF hL⟩
  obtain ⟨Ld, hLd, hmap⟩ := facePath_of_sPath f₀ L t f₀ hL'
  refine ⟨Ld, hLd, ?_, by rw [hmap]; exact hR⟩
  rw [nf_append hl, hnf] at hlen
  have := congrArg List.length hmap
  rw [List.length_map] at this
  omega

/-- The orientation program on the input of `ray`: the extra word is not read. -/
theorem orient_rotationSystem' (hG : G.Connected) (f₀ t : M.Face) :
    ∃ o : ℕ → ℕ, M.IsKasteleyn (fun x => decide (o (pos M eF eD x) = 1)) f₀ ∧
      RunsWithin (compile orient 0 ++ [Instr.halt]) (inp (rotEnc M eF eD f₀ ++ [(eF t : ℕ)])) (rotW M)
        (36 * Fintype.card M.Face + 39 * Fintype.card G.Dart + 27)
        ((List.range (Fintype.card G.Dart)).map o) := by
  have hl := rotEnc_length (eF := eF) (eD := eD) f₀
  have he := (oEnc_rotEnc (eF := eF) (eD := eD) hG f₀).append hl
    (t := eF t) (by unfold rotW; have := (eF t).2; omega)
  have hnf : nf (rotEnc M eF eD f₀) = Fintype.card M.Face := nf_enc
  have hnd : nd (rotEnc M eF eD f₀) = Fintype.card G.Dart := nd_enc
  obtain ⟨o, hO, hR⟩ := orient_runsWithin he
  rw [nf_append hl, nd_append hl, hnf, hnd] at hR
  refine ⟨o, ?_, hR⟩
  -- the orientation conditions only read the original input
  obtain ⟨hb, ha, hodd⟩ := hO
  rw [nd_append hl, hnd] at hb ha
  rw [nf_append hl, hnf] at hodd
  refine isKasteleyn_of_isOrient ⟨fun i hi => hb i (by rw [hnd] at hi; exact hi),
    fun i hi => ?_, fun u hu hne => ?_⟩
  · rw [hnd] at hi
    have := ha i hi
    rwa [rv_append hl (by rw [hnd]; exact hi)] at this
  · rw [hnf] at hu
    have := hodd u hu (by rw [root_append hl]; exact hne)
    unfold count at this ⊢
    rwa [off_append hl (by rw [hnf]; exact hu.le), off_append hl (by rw [hnf]; exact hu)] at this

end rot

end Orient

end Kasteleyn
