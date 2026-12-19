module

public import ClarFries.Plane.Short

/-!
# Two benzene-like hexagons share at most one bond

Let hexagons `s ≠ t` be benzene-like in `N` and share two bonds `x` and `y = next² x` (the shared
bonds are double). If they also share `next⁴ x`, every atom of `s` has its three bonds on `s` or
`t`, so the skeleton has six atoms and nine bonds, and Euler's formula leaves five faces for
eighteen darts, too few (`Skeleton.not_three_shared`). Otherwise the bonds on exactly one of `s`
and `t` form two 4-cycles; for `N^{s}` and `N^{t}` the darts that do not reach the outer face
include `s` and `t`, and by exactness (the 4-cycle beyond `next x` is closed) the darts across one
of the two 4-cycles do not reach either; so that region has at most four boundary darts, against
`Skeleton.six_le_boundary` (`Skeleton.not_two_shared`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace ClarFries

open Finset HexSystem

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem iff_aux (D P Q : Prop) : ((D ↔ ¬ P) ↔ (D ↔ ¬ Q)) ↔ (P ↔ Q) := by
  by_cases hD : D <;> by_cases hP : P <;> by_cases hQ : Q <;> simp [hD, hP, hQ]

theorem perm_pow_succ_apply {D : Type*} (σ : Equiv.Perm D) (i : ℕ) (d : D) :
    (σ ^ (i + 1)) d = σ ((σ ^ i) d) := by
  rw [pow_succ', Equiv.Perm.mul_apply]

namespace Skeleton

variable (X : Skeleton G)

theorem next_pow_succ_fst (i : ℕ) (d : G.Dart) :
    ((X.next ^ (i + 1)) d).fst = ((X.next ^ i) d).snd := by
  rw [perm_pow_succ_apply, X.next_fst]

theorem pow_mem {H : Finset G.Dart} (hH : H ∈ X.hexes) {x : G.Dart} (hx : x ∈ H) (i : ℕ) :
    (X.next ^ i) x ∈ H := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [perm_pow_succ_apply]; exact X.toHexSystem.next_mem X.hexesAreFaces hH ih

theorem period_six {H : Finset G.Dart} (hH : H ∈ X.hexes) {x : G.Dart} (hx : x ∈ H) :
    period X.next x = 6 := by
  show period (faceNext X.rot) x = 6
  rw [← card_orbitOf, ← faceOf_eq_orbitOf, X.hexesAreFaces H hH x hx]
  exact (X.hexagon H hH).1

theorem pow_six {H : Finset G.Dart} (hH : H ∈ X.hexes) {x : G.Dart} (hx : x ∈ H) :
    (X.next ^ 6) x = x := by
  rw [← X.period_six hH hx]; exact pow_period _ x

theorem pow_inj {H : Finset G.Dart} (hH : H ∈ X.hexes) {x : G.Dart} (hx : x ∈ H) {i j : ℕ}
    (hi : i < 6) (hj : j < 6) (h : (X.next ^ i) x = (X.next ^ j) x) : i = j :=
  pow_injOn X.next x (by rw [X.period_six hH hx]; exact hi) (by rw [X.period_six hH hx]; exact hj) h

theorem exists_pow {H : Finset G.Dart} (hH : H ∈ X.hexes) {x d : G.Dart} (hx : x ∈ H)
    (hd : d ∈ H) : ∃ i < 6, (X.next ^ i) x = d := by
  have := hex_eq_image X.coreHyp hH hx
  rw [this] at hd
  simp only [mem_image, mem_range] at hd
  exact hd

theorem dbl_pow {N : G.Subgraph} {H : Finset G.Dart} (hH : H ∈ X.hexes)
    (halt : X.IsAlternating N H) {x : G.Dart} (hx : x ∈ H) (hd : Dbl N x) (i : ℕ) :
    Dbl N ((X.next ^ i) x) ↔ Even i := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [perm_pow_succ_apply, Nat.even_add_one, ← ih]
    have := halt _ (X.pow_mem hH hx i)
    exact ⟨fun h h' => (this.1 h') h, fun h => by by_contra h'; exact h (this.2 h')⟩

theorem disjoint_hexes {s t : Finset G.Dart} (hs : s ∈ X.hexes) (ht : t ∈ X.hexes) (hne : s ≠ t)
    {d : G.Dart} (hd : d ∈ s) : d ∉ t :=
  fun h => hne (hex_eq_of_mem X.hexesAreFaces hs ht hd h)

theorem face_ge_three {f : Finset G.Dart} (hf : f ∈ faces X.rot) : 3 ≤ f.card := by
  rw [faces, mem_image] at hf
  obtain ⟨d, -, rfl⟩ := hf
  rw [faceOf_eq_orbitOf, card_orbitOf]
  have hp := period_pos (faceNext X.rot) d
  have h1 : period (faceNext X.rot) d ≠ 1 := by
    intro h
    have := pow_period (faceNext X.rot) d
    rw [h, pow_one] at this
    have e := X.next_fst d
    change (faceNext X.rot d).fst = d.snd at e
    rw [this] at e
    exact G.ne_of_adj d.adj e
  have h2 : period (faceNext X.rot) d ≠ 2 := by
    intro h
    have := pow_period (faceNext X.rot) d
    rw [h, pow_two, Equiv.Perm.mul_apply] at this
    set e := faceNext X.rot d with he
    have e1 : e.fst = d.snd := X.next_fst d
    have e2 : e.snd = d.fst := by
      have := X.next_fst e
      change (faceNext X.rot e).fst = e.snd at this
      rw [← this, ‹faceNext X.rot e = d›]
    have : e = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext e1 e2)
    apply X.rot_ne d.symm
    rw [← X.next_eq]
    exact this
  omega

variable {M F : G.Subgraph}

theorem reaches_of_pow (i : ℕ) {a : G.Dart} (hb : X.Reaches M F ((X.next ^ i) a)) :
    X.Reaches M F a := by
  induction i with
  | zero => simpa using hb
  | succ i ih =>
    rw [perm_pow_succ_apply] at hb
    exact ih (Reaches.head (Or.inl rfl) hb)

theorem reaches_next_iff (x : G.Dart) : X.Reaches M F (X.next x) ↔ X.Reaches M F x := by
  constructor
  · exact fun h => Reaches.head (Or.inl rfl) h
  · intro h
    obtain ⟨i, -, hi⟩ := (sameCycle_iff_exists_pow_lt X.next (X.next x)).1
      ((Equiv.Perm.SameCycle.refl X.next x).apply_left)
    exact X.reaches_of_pow i (by rw [hi]; exact h)

/-- `1` at `e`, `-1` at its reverse. -/
noncomputable def fl (e d : G.Dart) : ℚ := (if d = e then 1 else 0) - (if d = e.symm then 1 else 0)

theorem fl_self (e : G.Dart) : fl e e = 1 := by
  simp [fl, e.symm_ne.symm]

theorem fl_ne {e d : G.Dart} (h1 : d ≠ e) (h2 : d ≠ e.symm) : fl e d = 0 := by
  simp [fl, h1, h2]

theorem fl_symm (e d : G.Dart) : fl e d.symm = - fl e d := by
  have e1 : (d.symm = e) ↔ (d = e.symm) := by
    rw [eq_comm, symm_eq_iff, eq_comm]
  have e2 : (d.symm = e.symm) ↔ (d = e) := by
    constructor
    · intro h; simpa using congrArg SimpleGraph.Dart.symm h
    · rintro rfl; rfl
  simp only [fl, e1, e2]; ring

theorem sum_fl (e : G.Dart) (v : V) :
    ∑ d ∈ (univ.filter fun d : G.Dart => d.fst = v), fl e d =
      (if e.fst = v then 1 else 0) - (if e.snd = v then 1 else 0) := by
  simp only [fl, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_filter, mem_univ, true_and]
  rfl

/-- **Three shared bonds** are impossible: the skeleton would be `K_{3,3}`. -/
theorem not_three_shared {N : G.Subgraph} (hN : N.IsPerfectMatching) {s t : Finset G.Dart}
    (hs : s ∈ X.hexes) (ht : t ∈ X.hexes) (hne : s ≠ t) (halts : X.IsAlternating N s)
    (haltt : X.IsAlternating N t) {x : G.Dart} (hx : x ∈ s) (hxt : x.symm ∈ t)
    (hy2 : (X.next ^ 2) x.symm = ((X.next ^ 2) x).symm)
    (hzt : ((X.next ^ 4) x).symm ∈ t) : False := by
  classical
  have hc := X.coreHyp
  have hdx := alt_touch_dbl hc hN hs ht halts haltt hx hxt
  have hdxs : Dbl N x.symm := (dbl_symm N x).2 hdx
  -- the position of the third shared bond in `t`
  have hy4 : (X.next ^ 4) x.symm = ((X.next ^ 4) x).symm := by
    obtain ⟨j, hj, hjz⟩ := X.exists_pow ht hxt hzt
    have hdz : Dbl N ((X.next ^ 4) x).symm :=
      (dbl_symm N _).2 ((X.dbl_pow hs halts hx hdx 4).2 (by decide))
    have hje : Even j := (X.dbl_pow ht haltt hxt hdxs j).1 (hjz ▸ hdz)
    interval_cases j
    · exfalso
      have : (X.next ^ 4) x = x := by
        have := congrArg SimpleGraph.Dart.symm hjz
        simpa using this.symm
      have := X.pow_inj hs hx (i := 4) (j := 0) (by decide) (by decide) (by simpa using this)
      omega
    · exact absurd hje (by decide)
    · exfalso
      rw [hy2] at hjz
      have : (X.next ^ 2) x = (X.next ^ 4) x := by
        have := congrArg SimpleGraph.Dart.symm hjz
        simpa using this
      have := X.pow_inj hs hx (by decide) (by decide) this
      omega
    · exact absurd hje (by decide)
    · exact hjz
    · exact absurd hje (by decide)
  set As := s.image fun d : G.Dart => d.fst with hAs
  have hAs6 : As.card = 6 := (X.hexagon s hs).2
  have hsAs : ∀ d ∈ s, d.fst ∈ As := fun d hd => mem_image_of_mem _ hd
  have hsnd : ∀ d ∈ s, d.snd ∈ As := by
    intro d hd
    rw [← X.next_fst]; exact hsAs _ (X.toHexSystem.next_mem X.hexesAreFaces hs hd)
  -- the atoms of `t` are those of `s`
  have hTat : ∀ d ∈ t, d.fst ∈ As := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := X.exists_pow ht hxt hd
    have h0 : ∀ i, ((X.next ^ i) x) ∈ s := X.pow_mem hs hx
    interval_cases j
    · simpa using hsnd x hx
    · rw [X.next_pow_succ_fst]; simpa using hsAs x hx
    · rw [hy2]; exact hsnd _ (h0 2)
    · rw [X.next_pow_succ_fst, hy2]; exact hsAs _ (h0 2)
    · rw [hy4]; exact hsnd _ (h0 4)
    · rw [X.next_pow_succ_fst, hy4]; exact hsAs _ (h0 4)
  have hAt : t.image (fun d : G.Dart => d.fst) = As := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hv; exact hTat d hd
    · rw [hAs6, (X.hexagon t ht).2]
  have htsnd : ∀ d ∈ t, d.snd ∈ As := by
    intro d hd
    rw [← X.next_fst]; exact hTat _ (X.toHexSystem.next_mem X.hexesAreFaces ht hd)
  -- at every atom, every dart points to an atom, and there are three darts
  have hloc : ∀ v ∈ As, (∀ d : G.Dart, d.fst = v → d.snd ∈ As) ∧ 3 ≤ G.degree v := by
    intro v hv
    obtain ⟨ds, hds, rfl⟩ := mem_image.1 hv
    obtain ⟨dt, hdt, hdtv⟩ := mem_image.1 (hAt ▸ hv : ds.fst ∈ t.image fun d : G.Dart => d.fst)
    set ps := (X.prev ds).symm with hps
    set pt := (X.prev dt).symm with hpt
    have hps' : ps = X.rot.symm ds := by simp [hps, prev]
    have hpt' : pt = X.rot.symm dt := by simp [hpt, prev]
    let C : Finset G.Dart := {ds, ps, dt, pt}
    have hCf : ∀ d ∈ C, d.fst = ds.fst := by
      intro d hd
      simp only [C, mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rfl
      · exact X.toHexSystem.prev_symm_fst ds
      · exact hdtv
      · rw [hpt, X.toHexSystem.prev_symm_fst, hdtv]
    have hCs : ∀ d ∈ C, d.snd ∈ As := by
      intro d hd
      simp only [C, mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hsnd _ hds
      · exact hsAs _ (prev_mem X.hexesAreFaces hs hds)
      · exact htsnd _ hdt
      · exact hTat _ (prev_mem X.hexesAreFaces ht hdt)
    have hne1 : ds ≠ dt := fun h => X.disjoint_hexes hs ht hne hds (h ▸ hdt)
    have hne2 : ps ≠ ds := by
      intro h; apply X.rot_ne ds; conv_lhs => rw [← h]
      rw [hps']; exact Equiv.apply_symm_apply _ _
    have hne3 : pt ≠ dt := by
      intro h; apply X.rot_ne dt; conv_lhs => rw [← h]
      rw [hpt']; exact Equiv.apply_symm_apply _ _
    have hC3 : 2 < C.card := by
      rw [Finset.two_lt_card]
      by_cases h1 : ps = dt
      · by_cases h2 : pt = ds
        · exfalso
          have r1 : X.rot dt = ds := by rw [← h1, hps']; exact Equiv.apply_symm_apply _ _
          have r2 : X.rot ds = dt := by rw [← h2, hpt']; exact Equiv.apply_symm_apply _ _
          rcases hc.sectors s hs t ht hne ds hds dt hdt hdtv.symm with ⟨-, h⟩ | ⟨-, h⟩
          · exact h r1.symm
          · exact h r2.symm
        · exact ⟨ds, by simp [C], dt, by simp [C], pt, by simp [C], hne1, Ne.symm h2,
            Ne.symm hne3⟩
      · exact ⟨ds, by simp [C], ps, by simp [C], dt, by simp [C], Ne.symm hne2, hne1, h1⟩
    have hFC : C ⊆ univ.filter fun d : G.Dart => d.fst = ds.fst := by
      intro d hd; rw [mem_filter]; exact ⟨mem_univ _, hCf d hd⟩
    have hdeg := G.dart_fst_fiber_card_eq_degree ds.fst
    have hle : G.degree ds.fst ≤ 3 := by
      rcases X.degree_two_or_three ds.fst with h | h <;> omega
    have hCeq := Finset.eq_of_subset_of_card_le hFC (by
      rw [hdeg]; omega)
    refine ⟨fun d hd => hCs d ?_, ?_⟩
    · rw [hCeq]; rw [mem_filter]; exact ⟨mem_univ _, hd⟩
    · have := card_le_card hFC
      rw [hdeg] at this; omega
  -- every atom is an atom of `s`
  have hall : ∀ v : V, v ∈ As := by
    intro v
    have hwalk : ∀ {u w : V} (p : G.Walk u w), u ∈ As → w ∈ As := by
      intro u w p
      induction p with
      | nil => exact id
      | @cons a b c hadj p ih =>
        intro ha
        exact ih ((hloc a ha).1 ⟨(a, b), hadj⟩ rfl)
    obtain ⟨p⟩ := X.connected.preconnected x.fst v
    exact hwalk p (hsAs x hx)
  have hV : Fintype.card V = 6 := by
    rw [← hAs6, ← Finset.card_univ]
    congr 1
    ext v; simp [hall v]
  have hdeg3 : ∀ v : V, G.degree v = 3 := by
    intro v
    have := (hloc v (hall v)).2
    rcases X.degree_two_or_three v with h | h <;> omega
  have hE : G.edgeFinset.card = 9 := by
    have := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg3, Finset.sum_const, Finset.card_univ, hV, smul_eq_mul] at this
    omega
  have hF : (faces X.rot).card = 5 := by
    have := X.euler
    omega
  have hD : ∑ f ∈ faces X.rot, f.card = 18 := by
    have h1 := sum_orbits_sum (faceNext X.rot) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h1
    have h2 : faces X.rot = orbits (faceNext X.rot) := by
      rw [← X.toHexSystem.cmap_faces]; rfl
    rw [h2, h1, G.dart_card_eq_twice_card_edges, hE]
  have hsF : s ∈ faces X.rot := X.hexes_sub_faces hs
  have htF : t ∈ faces X.rot := X.hexes_sub_faces ht
  have hsub : ({s, t} : Finset (Finset G.Dart)) ⊆ faces X.rot := by
    intro f hf; simp only [mem_insert, mem_singleton] at hf; rcases hf with rfl | rfl <;> assumption
  have h1 : ∑ f ∈ ({s, t} : Finset (Finset G.Dart)), (f.card - 3) ≤
      ∑ f ∈ faces X.rot, (f.card - 3) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne, (X.hexagon s hs).1, (X.hexagon t ht).1] at h1
  have h2 : ∑ f ∈ faces X.rot, f.card = ∑ f ∈ faces X.rot, (f.card - 3) + 3 * (faces X.rot).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f hf => ?_
    have := X.face_ge_three hf
    omega
  rw [hD, hF] at h2
  omega

/-- **Two shared bonds** are impossible when no conjugated circuit encloses a defect. -/
theorem not_two_shared (hU : X.Unenclosed) {N : G.Subgraph} (hN : N.IsPerfectMatching)
    {s t : Finset G.Dart} (hs : s ∈ X.hexes) (ht : t ∈ X.hexes) (hne : s ≠ t)
    (halts : X.IsAlternating N s) (haltt : X.IsAlternating N t) {x : G.Dart} (hx : x ∈ s)
    (hxt : x.symm ∈ t) (hy2 : (X.next ^ 2) x.symm = ((X.next ^ 2) x).symm)
    (hz : ((X.next ^ 4) x).symm ∉ t) : False := by
  classical
  have hc := X.coreHyp
  have hdx := alt_touch_dbl hc hN hs ht halts haltt hx hxt
  have hdxs : Dbl N x.symm := (dbl_symm N x).2 hdx
  set S : ℕ → G.Dart := fun i => (X.next ^ i) x with hSdef
  set T : ℕ → G.Dart := fun i => (X.next ^ i) x.symm with hTdef
  have hS : ∀ i, S i ∈ s := X.pow_mem hs hx
  have hT : ∀ i, T i ∈ t := X.pow_mem ht hxt
  have hSd : ∀ i, Dbl N (S i) ↔ Even i := X.dbl_pow hs halts hx hdx
  have hTd : ∀ i, Dbl N (T i) ↔ Even i := X.dbl_pow ht haltt hxt hdxs
  have hSinj : ∀ {i j}, i < 6 → j < 6 → S i = S j → i = j := fun hi hj h =>
    X.pow_inj hs hx hi hj h
  have hTinj : ∀ {i j}, i < 6 → j < 6 → T i = T j → i = j := fun hi hj h =>
    X.pow_inj ht hxt hi hj h
  have hsucc : ∀ (d : G.Dart) i, ((X.next ^ (i + 1)) d).fst = ((X.next ^ i) d).snd :=
    fun d i => X.next_pow_succ_fst i d
  have hdisj : ∀ {d}, d ∈ s → d ∉ t := X.disjoint_hexes hs ht hne
  have hdisj' : ∀ {d}, d ∈ t → d ∉ s := X.disjoint_hexes ht hs hne.symm
  have hsn : ∀ {d}, d ∈ s → d.symm ∉ s := symm_not_mem hc.faces hc.rot_ne hs
  have htn : ∀ {d}, d ∈ t → d.symm ∉ t := symm_not_mem hc.faces hc.rot_ne ht
  have hsh : ∀ {d}, d ∈ s → d.symm ∈ t → Dbl N d := fun h1 h2 =>
    alt_touch_dbl hc hN hs ht halts haltt h1 h2
  have hsh' : ∀ {d}, d ∈ t → d.symm ∈ s → Dbl N d := fun h1 h2 =>
    alt_touch_dbl hc hN ht hs haltt halts h1 h2
  have odd1 : ¬ Even 1 := by decide
  have odd3 : ¬ Even 3 := by decide
  have odd5 : ¬ Even 5 := by decide
  -- the bonds on one hexagon only
  have w1 : (S 1).symm ∉ t := fun h => odd1 ((hSd 1).1 (hsh (hS 1) h))
  have w3 : (S 3).symm ∉ t := fun h => odd3 ((hSd 3).1 (hsh (hS 3) h))
  have w5 : (S 5).symm ∉ t := fun h => odd5 ((hSd 5).1 (hsh (hS 5) h))
  have w4 : (S 4).symm ∉ t := hz
  have v1 : (T 1).symm ∉ s := fun h => odd1 ((hTd 1).1 (hsh' (hT 1) h))
  have v3 : (T 3).symm ∉ s := fun h => odd3 ((hTd 3).1 (hsh' (hT 3) h))
  have v5 : (T 5).symm ∉ s := fun h => odd5 ((hTd 5).1 (hsh' (hT 5) h))
  have v4 : (T 4).symm ∉ s := by
    intro h
    obtain ⟨i, hi, hiT⟩ := X.exists_pow hs hx h
    have hd : Dbl N (T 4).symm := (dbl_symm N _).2 ((hTd 4).2 (by decide))
    have hie : Even i := (hSd i).1 (by rw [show S i = (T 4).symm from hiT]; exact hd)
    have hT4 : T 4 = (S i).symm := by
      rw [show S i = (X.next ^ i) x from rfl, hiT, SimpleGraph.Dart.symm_symm]
    interval_cases i
    · have : T 4 = T 0 := by rw [hT4]; simp [S, T]
      exact absurd (hTinj (by decide) (by decide) this) (by decide)
    · exact odd1 hie
    · have : T 4 = T 2 := by rw [hT4]; exact hy2.symm
      exact absurd (hTinj (by decide) (by decide) this) (by decide)
    · exact odd3 hie
    · exact hz (hT4 ▸ hT 4)
    · exact odd5 hie
  -- the two Kekulé structures
  have hsS : ({s} : Finset (Finset G.Dart)) ⊆ X.hexes := by simpa using hs
  have htS : ({t} : Finset (Finset G.Dart)) ⊆ X.hexes := by simpa using ht
  have hdS : ∀ r, PairwiseDisjoint ({r} : Finset (Finset G.Dart)) := by
    intro r H hH H' hH' hne'
    simp only [mem_singleton] at hH hH'
    exact absurd (hH.trans hH'.symm) hne'
  set N₁ := flip N {s}
  set N₂ := flip N {t}
  have hN₁ : N₁.IsPerfectMatching := flip_isPerfectMatching hc hN hsS (hdS s)
    (by intro H hH; simp only [mem_singleton] at hH; subst hH; exact halts)
  have hN₂ : N₂.IsPerfectMatching := flip_isPerfectMatching hc hN htS (hdS t)
    (by intro H hH; simp only [mem_singleton] at hH; subst hH; exact haltt)
  have hagree : ∀ d : G.Dart, (N₁.Adj d.fst d.snd ↔ N₂.Adj d.fst d.snd) ↔
      ((d ∈ s ∨ d.symm ∈ s) ↔ (d ∈ t ∨ d.symm ∈ t)) := by
    intro d
    have h1 := dbl_flip N {s} d
    have h2 := dbl_flip N {t} d
    rw [onBoundary_iff hc] at h1 h2
    simp only [mem_singleton, exists_eq_left] at h1 h2
    change (Dbl N₁ d ↔ Dbl N₂ d) ↔ _
    rw [h1, h2]
    exact iff_aux _ _ _
  have hwall : ∀ d : G.Dart, ¬ ((d ∈ s ∨ d.symm ∈ s) ↔ (d ∈ t ∨ d.symm ∈ t)) →
      ∀ a : G.Dart, (N₁.Adj a.fst a.snd ↔ N₂.Adj a.fst a.snd) → a ≠ d ∧ a ≠ d.symm := by
    intro d hd a ha
    rw [hagree] at ha
    constructor
    · rintro rfl; exact hd ha
    · rintro rfl
      apply hd
      simp only [SimpleGraph.Dart.symm_symm] at ha
      exact ⟨fun h => (ha.1 h.symm).symm, fun h => (ha.2 h.symm).symm⟩
  have ws1 : ¬ ((S 1 ∈ s ∨ (S 1).symm ∈ s) ↔ (S 1 ∈ t ∨ (S 1).symm ∈ t)) :=
    fun h => (h.1 (Or.inl (hS 1))).elim (hdisj (hS 1)) w1
  have wt : ∀ i, (T i).symm ∉ s → ¬ ((T i ∈ s ∨ (T i).symm ∈ s) ↔ (T i ∈ t ∨ (T i).symm ∈ t)) := by
    intro i hi h; exact (h.2 (Or.inl (hT i))).elim (hdisj' (hT i)) hi
  -- darts that do not reach the outer face
  set R := univ.filter fun d : G.Dart => ¬ X.Reaches N₁ N₂ d with hR
  have mR : ∀ d, d ∈ R ↔ ¬ X.Reaches N₁ N₂ d := fun d => by simp [hR]
  have hclose : ∀ d e, Relation.ReflTransGen (X.Step N₁ N₂) d e → (d ∈ s ∨ d ∈ t) →
      (e ∈ s ∨ e ∈ t) := by
    intro d e hde
    induction hde with
    | refl => exact id
    | @tail b c _ hbc ih =>
      intro hd
      rcases ih hd with hb | hb
      · rcases hbc with rfl | ⟨rfl, hag⟩
        · exact Or.inl (X.toHexSystem.next_mem X.hexesAreFaces hs hb)
        · rw [hagree] at hag
          rcases hag.1 (Or.inl hb) with h | h
          · exact absurd h (hdisj hb)
          · exact Or.inr h
      · rcases hbc with rfl | ⟨rfl, hag⟩
        · exact Or.inr (X.toHexSystem.next_mem X.hexesAreFaces ht hb)
        · rw [hagree] at hag
          rcases hag.2 (Or.inl hb) with h | h
          · exact absurd h (hdisj' hb)
          · exact Or.inl h
  have hstR : ∀ d, d ∈ s ∨ d ∈ t → ¬ X.Reaches N₁ N₂ d := by
    rintro d hd ⟨e, he, hde⟩
    rcases hclose d e hde hd with h | h
    · exact X.not_mem_hex_of_mem_outer he s hs h
    · exact X.not_mem_hex_of_mem_outer he t ht h
  -- boundary darts lie across the bonds on one hexagon only
  let Z₁ : Finset G.Dart := [S 3, S 4, S 5, T 1].toFinset
  let Z₂ : Finset G.Dart := [S 1, T 3, T 4, T 5].toFinset
  have hbd : ∀ b, X.Reaches N₁ N₂ b → ¬ X.Reaches N₁ N₂ b.symm → b.symm ∈ Z₁ ∨ b.symm ∈ Z₂ := by
    intro b hb hbs
    have hdis : ¬ ((b.symm ∈ s ∨ b ∈ s) ↔ (b.symm ∈ t ∨ b ∈ t)) := by
      intro h
      apply hbs
      refine Reaches.head (Or.inr ⟨(SimpleGraph.Dart.symm_symm b).symm, ?_⟩) hb
      rw [hagree, SimpleGraph.Dart.symm_symm]; exact h
    have hbs' : b ∉ s := fun h => hstR b (Or.inl h) hb
    have hbt' : b ∉ t := fun h => hstR b (Or.inr h) hb
    simp only [Z₁, Z₂, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h1 : b.symm ∈ s
    · obtain ⟨i, hi, hiS⟩ := X.exists_pow hs hx h1
      have hb' : b = (S i).symm := by rw [show S i = _ from hiS, SimpleGraph.Dart.symm_symm]
      have hSi : S i = b.symm := hiS
      interval_cases i
      · exact absurd (by rw [hb']; simpa [S] using hxt) hbt'
      · right; left; exact hSi.symm
      · exact absurd (by rw [hb', ← hy2]; exact hT 2) hbt'
      · left; left; exact hSi.symm
      · left; right; left; exact hSi.symm
      · left; right; right; left; exact hSi.symm
    · have h2 : b.symm ∈ t := by
        by_contra h2
        exact hdis ⟨fun h => (h.elim h1 hbs').elim, fun h => (h.elim h2 hbt').elim⟩
      obtain ⟨j, hj, hjT⟩ := X.exists_pow ht hxt h2
      have hb' : b = (T j).symm := by rw [show T j = _ from hjT, SimpleGraph.Dart.symm_symm]
      have hTj : T j = b.symm := hjT
      interval_cases j
      · exact absurd (by rw [hb']; simpa [T] using hx) hbs'
      · left; right; right; right; exact hTj.symm
      · exact absurd (by rw [hb']; show ((X.next ^ 2) x.symm).symm ∈ s; rw [hy2]; simpa using hS 2)
          hbs'
      · right; right; left; exact hTj.symm
      · right; right; right; left; exact hTj.symm
      · right; right; right; right; exact hTj.symm
  -- the closed cochain of the 4-cycle `Z₂`
  let c : G.Dart → ℚ := fun d => fl (S 1) d + fl (T 3) d + fl (T 4) d + fl (T 5) d
  have hcl : X.cmap.IsClosed c := by
    refine ⟨fun d => ?_, fun d => ?_⟩
    · simp only [c, X.cmap_rev, fl_symm]; ring
    · rw [X.cmap_vert]
      simp only [c, Finset.sum_add_distrib, sum_fl]
      have e1 : (S 1).snd = (T 3).fst := by
        rw [hsucc, show (X.next ^ 2) x.symm = T 2 from rfl]
        rw [show T 2 = (S 2).symm from hy2]
        rw [show (S 2).symm.snd = (S 2).fst from rfl, show S 2 = (X.next ^ (1 + 1)) x from rfl,
          hsucc]
      have e2 : (T 3).snd = (T 4).fst := (hsucc _ 3).symm
      have e3 : (T 4).snd = (T 5).fst := (hsucc _ 4).symm
      have e4 : (T 5).snd = (S 1).fst := by
        rw [← hsucc, show (X.next ^ (5 + 1)) x.symm = x.symm from X.pow_six ht hxt,
          show S 1 = (X.next ^ (0 + 1)) x from rfl, hsucc]
        simp
      rw [e1, e2, e3, e4]; ring
  obtain ⟨h, hh⟩ := X.exact hcl
  have hf : ∀ d d' : G.Dart, X.cmap.face d = X.cmap.face d' →
      h ⟨X.cmap.face d, X.cmap.face_mem _⟩ = h ⟨X.cmap.face d', X.cmap.face_mem _⟩ :=
    fun d d' e => congrArg h (Subtype.ext e)
  have hcob : ∀ d, h ⟨X.cmap.face d, X.cmap.face_mem _⟩ - h ⟨X.cmap.face d.symm, X.cmap.face_mem _⟩
      = c d := fun d => by rw [← hh, CMap.cob_apply]; rfl
  have hinv : ∀ a b, X.Step N₁ N₂ a b →
      h ⟨X.cmap.face b, X.cmap.face_mem _⟩ = h ⟨X.cmap.face a, X.cmap.face_mem _⟩ := by
    intro a b hab
    rcases hab with rfl | ⟨rfl, hag⟩
    · exact hf _ _ (X.cmap.face_faceNext a)
    · have q1 := hwall _ ws1 a hag
      have q3 := hwall _ (wt 3 v3) a hag
      have q4 := hwall _ (wt 4 v4) a hag
      have q5 := hwall _ (wt 5 v5) a hag
      have h0 : c a = 0 := by
        simp only [c, fl_ne q1.1 q1.2, fl_ne q3.1 q3.2, fl_ne q4.1 q4.2, fl_ne q5.1 q5.2]; ring
      have := hcob a
      rw [h0] at this
      linarith
  obtain ⟨e₀, he₀⟩ := X.outer_nonempty
  have hreach : ∀ a, X.Reaches N₁ N₂ a →
      h ⟨X.cmap.face a, X.cmap.face_mem _⟩ = h ⟨X.cmap.face e₀, X.cmap.face_mem _⟩ := by
    rintro a ⟨e, he, hae⟩
    have key : ∀ e', Relation.ReflTransGen (X.Step N₁ N₂) a e' →
        h ⟨X.cmap.face a, X.cmap.face_mem _⟩ = h ⟨X.cmap.face e', X.cmap.face_mem _⟩ := by
      intro e' hae'
      induction hae' with
      | refl => rfl
      | tail _ hbc ih => rw [ih, hinv _ _ hbc]
    rw [key e hae]
    apply hf
    rw [X.cmap_face, X.cmap_face, X.faceOf_eq_of_mem_faces X.outer_mem he,
      X.faceOf_eq_of_mem_faces X.outer_mem he₀]
  -- the values of `h`
  have hfs : ∀ d ∈ s, h ⟨X.cmap.face d, X.cmap.face_mem _⟩ = h ⟨X.cmap.face x, X.cmap.face_mem _⟩ :=
    fun d hd => hf _ _ (by rw [X.cmap_face, X.cmap_face, X.hexesAreFaces s hs d hd,
      X.hexesAreFaces s hs x hx])
  have hft : ∀ d ∈ t, h ⟨X.cmap.face d, X.cmap.face_mem _⟩ = h ⟨X.cmap.face x.symm, X.cmap.face_mem _⟩ :=
    fun d hd => hf _ _ (by rw [X.cmap_face, X.cmap_face, X.hexesAreFaces t ht d hd,
      X.hexesAreFaces t ht _ hxt])
  have hne_st : ∀ {a b}, a ∈ s → b ∈ t → a ≠ b := fun ha hb e => hdisj ha (e ▸ hb)
  have hcx : c x = 0 := by
    have hx0 : x = S 0 := by simp [S]
    simp only [c]
    rw [fl_ne (by rw [hx0]; exact fun e => absurd (hSinj (by decide) (by decide) e) (by decide))
        (fun e => hsn (hS 1) (e ▸ hx)),
      fl_ne (hne_st hx (hT 3)) (fun e => v3 (e ▸ hx)),
      fl_ne (hne_st hx (hT 4)) (fun e => v4 (e ▸ hx)),
      fl_ne (hne_st hx (hT 5)) (fun e => v5 (e ▸ hx))]
    ring
  have hst : h ⟨X.cmap.face x.symm, X.cmap.face_mem _⟩ = h ⟨X.cmap.face x, X.cmap.face_mem _⟩ := by
    have := hcob x; rw [hcx] at this; linarith
  have hTne : ∀ {i j}, i < 6 → j < 6 → i ≠ j → T i ≠ T j := fun hi hj hij e => hij (hTinj hi hj e)
  have hSne : ∀ {i j}, i < 6 → j < 6 → i ≠ j → S i ≠ S j := fun hi hj hij e => hij (hSinj hi hj e)
  -- across `Z₂` the value drops by one; across `Z₁` it stays
  have hZ₂ : ∀ e ∈ Z₂, h ⟨X.cmap.face e.symm, X.cmap.face_mem _⟩ =
      h ⟨X.cmap.face x, X.cmap.face_mem _⟩ - 1 := by
    intro e he
    simp only [Z₂, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
    have hce : c e = 1 := by
      rcases he with rfl | rfl | rfl | rfl
      · simp only [c]
        rw [fl_self, fl_ne (hne_st (hS 1) (hT 3)) (fun e => v3 (e ▸ hS 1)),
          fl_ne (hne_st (hS 1) (hT 4)) (fun e => v4 (e ▸ hS 1)),
          fl_ne (hne_st (hS 1) (hT 5)) (fun e => v5 (e ▸ hS 1))]; ring
      · simp only [c]
        rw [fl_ne (hne_st (hS 1) (hT 3)).symm (fun e => w1 (e ▸ hT 3)), fl_self,
          fl_ne (hTne (by decide) (by decide) (by decide)) (fun e => htn (hT 4) (e ▸ hT 3)),
          fl_ne (hTne (by decide) (by decide) (by decide)) (fun e => htn (hT 5) (e ▸ hT 3))]; ring
      · simp only [c]
        rw [fl_ne (hne_st (hS 1) (hT 4)).symm (fun e => w1 (e ▸ hT 4)),
          fl_ne (hTne (by decide) (by decide) (by decide)) (fun e => htn (hT 3) (e ▸ hT 4)), fl_self,
          fl_ne (hTne (by decide) (by decide) (by decide)) (fun e => htn (hT 5) (e ▸ hT 4))]; ring
      · simp only [c]
        rw [fl_ne (hne_st (hS 1) (hT 5)).symm (fun e => w1 (e ▸ hT 5)),
          fl_ne (hTne (by decide) (by decide) (by decide)) (fun e => htn (hT 3) (e ▸ hT 5)),
          fl_ne (hTne (by decide) (by decide) (by decide)) (fun e => htn (hT 4) (e ▸ hT 5)),
          fl_self]; ring
    have hfe : h ⟨X.cmap.face e, X.cmap.face_mem _⟩ = h ⟨X.cmap.face x, X.cmap.face_mem _⟩ := by
      rcases he with rfl | rfl | rfl | rfl
      · exact hfs _ (hS 1)
      all_goals rw [hft _ (hT _), hst]
    have := hcob e
    rw [hce, hfe] at this
    linarith
  have hZ₁ : ∀ e ∈ Z₁, h ⟨X.cmap.face e.symm, X.cmap.face_mem _⟩ =
      h ⟨X.cmap.face x, X.cmap.face_mem _⟩ := by
    intro e he
    simp only [Z₁, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
    have hce : c e = 0 := by
      have hs1 : ∀ i, i < 6 → i ≠ 1 → c (S i) = 0 := by
        intro i hi hi1
        simp only [c]
        rw [fl_ne (hSne hi (by decide) hi1) (fun e => hsn (hS 1) (e ▸ hS i)),
          fl_ne (hne_st (hS i) (hT 3)) (fun e => v3 (e ▸ hS i)),
          fl_ne (hne_st (hS i) (hT 4)) (fun e => v4 (e ▸ hS i)),
          fl_ne (hne_st (hS i) (hT 5)) (fun e => v5 (e ▸ hS i))]; ring
      rcases he with rfl | rfl | rfl | rfl
      · exact hs1 3 (by decide) (by decide)
      · exact hs1 4 (by decide) (by decide)
      · exact hs1 5 (by decide) (by decide)
      · simp only [c]
        rw [fl_ne (hne_st (hS 1) (hT 1)).symm (fun e => w1 (e ▸ hT 1)),
          fl_ne (hTne (by decide) (by decide) (by decide)) (fun e => htn (hT 3) (e ▸ hT 1)),
          fl_ne (hTne (by decide) (by decide) (by decide)) (fun e => htn (hT 4) (e ▸ hT 1)),
          fl_ne (hTne (by decide) (by decide) (by decide)) (fun e => htn (hT 5) (e ▸ hT 1))]; ring
    have hfe : h ⟨X.cmap.face e, X.cmap.face_mem _⟩ = h ⟨X.cmap.face x, X.cmap.face_mem _⟩ := by
      rcases he with rfl | rfl | rfl | rfl
      · exact hfs _ (hS 3)
      · exact hfs _ (hS 4)
      · exact hfs _ (hS 5)
      · rw [hft _ (hT 1), hst]
    have := hcob e
    rw [hce, hfe] at this
    linarith
  -- one of the two 4-cycles is cut off from the outer face
  have hcut : (∀ e ∈ Z₂, ¬ X.Reaches N₁ N₂ e.symm) ∨ (∀ e ∈ Z₁, ¬ X.Reaches N₁ N₂ e.symm) := by
    by_contra hno
    push Not at hno
    obtain ⟨⟨e, he, hre⟩, ⟨e', he', hre'⟩⟩ := hno
    have a1 := hreach _ hre
    have a2 := hreach _ hre'
    rw [hZ₂ e he] at a1
    rw [hZ₁ e' he'] at a2
    linarith
  -- so `R` has at most four boundary darts
  have hnextR : ∀ d, X.next d ∈ R ↔ d ∈ R := fun d => by
    rw [mR, mR, X.reaches_next_iff]
  have hRne : R.Nonempty := ⟨x, (mR x).2 (hstR x (Or.inl hx))⟩
  have hhex : ∀ d ∈ R, ∃ H ∈ X.hexes, d ∈ H := fun d hd =>
    (reaches_or_hex hU hN₁ hN₂ d).resolve_left ((mR d).1 hd)
  have h6 := six_le_boundary X hnextR hRne hhex
  have hsub : ∀ Z : Finset G.Dart, Z.card ≤ 4 → (∀ b, X.Reaches N₁ N₂ b →
      ¬ X.Reaches N₁ N₂ b.symm → b.symm ∈ Z) →
      (univ.filter fun y : G.Dart => y ∉ R ∧ y.symm ∈ R).card ≤ 4 := by
    intro Z hZ hmem
    refine (card_le_card (t := Z.image SimpleGraph.Dart.symm) fun b hb => ?_).trans
      (card_image_le.trans hZ)
    rw [mem_filter, mR, mR, not_not] at hb
    exact mem_image.2 ⟨b.symm, hmem b hb.2.1 hb.2.2, SimpleGraph.Dart.symm_symm b⟩
  have hZ1c : Z₁.card ≤ 4 := List.toFinset_card_le _
  have hZ2c : Z₂.card ≤ 4 := List.toFinset_card_le _
  rcases hcut with hc2 | hc1
  · have := hsub Z₁ hZ1c fun b hb hbs => by
      rcases hbd b hb hbs with h1 | h2
      · exact h1
      · exact absurd (by simpa using hc2 _ h2) (not_not.2 hb)
    omega
  · have := hsub Z₂ hZ2c fun b hb hbs => by
      rcases hbd b hb hbs with h1 | h2
      · exact absurd (by simpa using hc1 _ h1) (not_not.2 hb)
      · exact h2
    omega

/-- **At most one shared bond, for skeletons**: two benzene-like hexagons of one Kekulé structure
share at most one bond, when no conjugated circuit encloses a defect. -/
theorem altProper (hU : X.Unenclosed) : X.AltProper := by
  intro N hN s hs t ht halts haltt x hx y hy hxt hyt
  by_contra hxy
  have hc := X.coreHyp
  have hne : s ≠ t := touch_ne hc hs ⟨x, hx, hxt⟩
  have hdx := alt_touch_dbl hc hN hs ht halts haltt hx hxt
  have hdy := alt_touch_dbl hc hN hs ht halts haltt hy hyt
  -- with `y = next² x`
  have key : ∀ x' ∈ s, x'.symm ∈ t → Dbl N x' → ((X.next ^ 2) x').symm ∈ t → False := by
    intro x' hx' hxt' hdx' hyt'
    have hdxs : Dbl N x'.symm := (dbl_symm N x').2 hdx'
    have hdys : Dbl N ((X.next ^ 2) x').symm :=
      (dbl_symm N _).2 ((X.dbl_pow hs halts hx' hdx' 2).2 (by decide))
    obtain ⟨j, hj, hjy⟩ := X.exists_pow ht hxt' hyt'
    have hje : Even j := (X.dbl_pow ht haltt hxt' hdxs j).1 (hjy ▸ hdys)
    interval_cases j
    · have : (X.next ^ 2) x' = (X.next ^ 0) x' := by
        have := congrArg SimpleGraph.Dart.symm hjy
        simpa using this.symm
      exact absurd (X.pow_inj hs hx' (by decide) (by decide) this) (by decide)
    · exact absurd hje (by decide)
    · by_cases hz : ((X.next ^ 4) x').symm ∈ t
      · exact X.not_three_shared hN hs ht hne halts haltt hx' hxt' hjy hz
      · exact X.not_two_shared hU hN hs ht hne halts haltt hx' hxt' hjy hz
    · exact absurd hje (by decide)
    · -- `next (next² x').symm` would be the reverse of `next x'`, a single bond
      have e : X.next ((X.next ^ 2) x').symm = (X.next x').symm := by
        apply SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
        · show (X.next ((X.next ^ 2) x').symm).fst = (X.next x').snd
          rw [X.next_fst]
          show ((X.next ^ (1 + 1)) x').fst = (X.next x').snd
          rw [X.next_pow_succ_fst]
          simp
        · show (X.next ((X.next ^ 2) x').symm).snd = (X.next x').fst
          rw [← X.next_fst (X.next ((X.next ^ 2) x').symm), ← hjy, ← perm_pow_succ_apply,
            ← perm_pow_succ_apply, X.pow_six ht hxt', X.next_fst]
          rfl
      have hm : (X.next x').symm ∈ t := by
        rw [← e, ← hjy, ← perm_pow_succ_apply]; exact X.pow_mem ht hxt' 5
      have := alt_touch_dbl hc hN hs ht halts haltt (X.toHexSystem.next_mem X.hexesAreFaces hs hx') hm
      exact absurd ((X.dbl_pow hs halts hx' hdx' 1).1 (by simpa using this)) (by decide)
    · exact absurd hje (by decide)
  obtain ⟨i, hi, hiy⟩ := X.exists_pow hs hx hy
  have hie : Even i := (X.dbl_pow hs halts hx hdx i).1 (hiy ▸ hdy)
  interval_cases i
  · exact hxy (by simpa using hiy)
  · exact absurd hie (by decide)
  · exact key x hx hxt hdx (hiy ▸ hyt)
  · exact absurd hie (by decide)
  · apply key y hy hyt hdy
    have : (X.next ^ 2) y = x := by
      rw [← hiy, ← Equiv.Perm.mul_apply, ← pow_add]; exact X.pow_six hs hx
    rw [this]; exact hxt
  · exact absurd hie (by decide)

end Skeleton

end ClarFries
