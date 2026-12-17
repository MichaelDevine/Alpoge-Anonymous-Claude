import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.IntermediateField.IntermediateFieldMatrixRingHomEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.MatrixRingHomNs4
open aux_sym_6671 Matrix aux_sym_4729.AuxNs924 aux_sym_6671.L aux_sym_6671.Top.U
open aux_sym_6671.LT.M (AuxStruct41 aux_sym_96 aux_sym_2956 aux_sym_2678 matrix_complex_eq_zero_of_ring_hom_lem matrix_complex_eq_zero_lem_11 intermediate_field_complex_iff_lem aux_sym_5903 sum_eq_lem_186 aux_lem_14912 aux_eq_lem_8107 sum_of_matrix_lem_15 aux_sym_10937)
open aux_sym_6671.Lie (aux_sym_3590)
open aux_sym_6671.Top (aux_sym_6424)
open aux_sym_4729.K.AuxNs366 (aux_sym_8548)
variable {F G : Sc} {R n : ℕ} {σ τ ι K : Type} [Fintype ι] [DecidableEq ι] {E : aux_sym_6424} {L : MatrixSumStruct n}

theorem of_complex_lem_33 (s : aux_sym_5908) {x : ℂ} (h : aux_sym_1701 R x) : aux_sym_1701 R (s x) := aux_sym_2284 s.toRingHom h
theorem of_matrix_lem_228 [CommRing K] {a : Matrix σ σ K} {b : Matrix σ τ K} {c : Matrix τ σ K} {d : Matrix τ τ K} (p : aux_sym_10453 R a) (q : aux_sym_10453 R b)
    (r : aux_sym_10453 R c) (s : aux_sym_10453 R d) : aux_sym_10453 R (fromBlocks a b c d) := by
  rintro (i | i) (j | j)
  exacts [p i j, q i j, r i j, s i j]
omit [Fintype ι] in
theorem aux_lem_18221 [CommRing K] (b : aux_sym_6058 R) {d : ι → K} (h : aux_sym_8288 R d) : aux_sym_10453 R (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, aux_sym_738 (aux_sym_6691 b)]
section
variable (g : AuxStruct114 F) (b : aux_sym_6058 R)
include g b
theorem of_complex_lem_432 {z : ℂ} (h : aux_sym_1701 R z) : aux_sym_1701 (F R) z.re := aux_sym_8505 ((aux_sym_8548.2.2 R z b).1 h (0 : Fin 2)) (aux_sym_5572 g R)
theorem of_complex_lem_969 {z : ℂ} (h : aux_sym_1701 R z) : aux_sym_1701 (F R) z.im := aux_sym_8505 ((aux_sym_8548.2.2 R z b).1 h (1 : Fin 2)) (aux_sym_5572 g R)
theorem of_matrix_card_lem_4 [Field K] (c : Fintype.card ι ≤ R) {M : Matrix ι ι K} (h : aux_sym_10453 R M) : aux_sym_10453 (F (F R)) M⁻¹ := fun i j => by
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
  exact aux_lem_2683 (F := F) g (aux_sym_8675 (F := F) g b) (aux_lem_4805 (det_lem_22 (F := F) g b c h)) (det_lem_22 (F := F) g b c fun p q => by
    rw [updateRow_apply]; split_ifs; exacts [aux_lem_11772 b _ _, h p q])
theorem of_matrix_lem_212 {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ} (h : aux_sym_10453 R (J ι ℝ * X.map (Rat.cast : ℚ → ℝ))) : AuxNs4330 (F R) X := by
  have e : ∀ (Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) i j, (J ι ℝ * Y) (.inr i) j = Y (.inl i) j ∧ -(J ι ℝ * Y) (.inl i) j = Y (.inr i) j :=
    fun Y i j => by simp [J, mul_apply, one_apply]
  rintro (i | i) j <;> refine aux_sym_7484 (Rat.castHom ℝ) Rat.cast_injective ?_
  · have := aux_sym_8505 (h (.inr i) j) (aux_sym_4613 (F := F) g R)
    rwa [(e _ i j).1] at this
  · have := aux_lem_2588 (F := F) g b (h (.inl i) j)
    rwa [(e _ i j).2] at this
theorem of_matrix_complex_lem_2 (K : AuxStruct41 E) (k : K.d ≤ R) (c : Fintype.card ι ≤ R) {m : ℕ} {β : Matrix ι (Fin m ⊕ Fin m) ℂ} {d N X} (p : aux_sym_10453 R β)
    (q : aux_sym_8288 R d) (r : aux_sym_10453 R N) (e : aux_sym_2678 K β d N X) : AuxNs4330 (F^[6] R) X := by
  refine of_matrix_lem_212 (F := F) g (aux_sym_3013 g b 5) ?_
  rw [e]
  exact fun i j => of_complex_lem_432 (F := F) g (aux_sym_3013 g b 4) (sum_mem_of_matrix_finset_lem (F := F) g (aux_sym_3013 g b 3) (((Finset.card_fin _).trans_le k).trans (up g R 0 3)) (fun t _ =>
    aux_lem_2140 (F := F) g (aux_sym_3013 g b 2) (c.trans (up g R 0 2)) (aux_lem_2140 (F := F) g (aux_sym_3013 g b 1) (c.trans (up g R 0 1))
      (fun i j => aux_sym_8505 (aux_sym_2284 (starRingEnd ℂ) (of_complex_lem_33 (K.s t) (p j i))) (up g R 0 1))
      (aux_lem_2140 (F := F) g b c (aux_lem_18221 b fun i => of_complex_lem_33 (K.s t) (q i)) fun i j => of_complex_lem_33 (K.s t) (r i j)))
      fun i j => aux_sym_8505 (of_complex_lem_33 (K.s t) (p i j)) (up g R 0 2)) i j)
theorem aux_sym_8055 [Nonempty ι] {J : aux_sym_3583 n ℝ} (Q : aux_sym_96 L J E ι) (cm : aux_sym_3590 E) {E' : aux_sym_6424} (hF : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) (K : AuxStruct41 E')
    (aux_sym_5336 : K.d ≤ R) (aux_sym_5555 : aux_sym_8288 R K.a) (aux_sym_3657 : aux_sym_8288 R K.b) {δ : ℂ} (d1 : δ ∈ E) (d2 : star δ = -δ) (d3 : δ ≠ 0) (aux_sym_5663 : aux_sym_1701 R δ)
    (sg : ∀ w : Fin K.d → ℝ, (∀ t, ∀ x ∈ E', (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E', aux_sym_1701 R x ∧ ∀ t, 0 < w t * (K.s t x).re)
    (hn : n ≤ R) (aux_sym_5952 : aux_sym_8288 R J) (s : aux_sym_4890 R Q) : ∃ g ≤ F^[9] R, ∃ m ≤ F^[9] R, ∃ c : aux_sym_2281.aux_sym_280 L J g m,
      (∀ i, AuxNs4330 (F^[9] R) (c.ρ i)) ∧ (∀ i, AuxNs4330 (F^[9] R) (c.z i)) ∧ aux_sym_8288 (F^[9] R) c.t := by
  obtain ⟨m, ρ, z, t, ⟨hm, γ, h_step_37974, β, h_step_39726, h_step_6302, h_step_31205, u, w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩, a, b', c, d, e⟩ := matrix_complex_eq_zero_of_ring_hom_lem K hF cm.2.2
    (B := fun k => Q.ρ (Pi.single k 1)) (y := J) d1 d2 d3 sg Q.aux_sym_6188
    (fun p => (hF _).2 (Q.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using Q.aux_sym_3752 (Pi.single k 1)) fun σ => by
      simpa only [aux_lem_14912 Q.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, aux_sym_135] using Q.aux_sym_4448 σ
  obtain ⟨τ, p, q⟩ := aux_sym_5903 (e _ rfl).1 (e _ rfl).2
  have sd : aux_sym_8288 (F^[2] R) fun p => δ * γ * Q.h p := fun p => aux_lem_2683 (F := F) g (aux_sym_8675 (F := F) g b) (aux_lem_2683 (F := F) g b aux_sym_5663 h_step_37974) (aux_sym_8505 (s.2.1 p) (aux_sym_4613 (F := F) g R))
  have sβ : aux_sym_10453 (F^[3] R) β := fun p j => by
    rcases h_step_39726 p j with x | ⟨k, x⟩ | ⟨k, q, x⟩ <;> rw [x]
    · exact aux_sym_738 (aux_sym_6691 (aux_sym_3013 g b 3))
    · exact aux_sym_8505 (aux_sym_5555 k) (up g R 0 3)
    · rw [div_eq_mul_inv]
      exact aux_lem_2683 (F := F) g (aux_sym_3013 g b 2) (aux_sym_8505 (aux_lem_2588 (F := F) g b (aux_sym_3657 k)) (up g R 1 2)) (aux_lem_4805 (sd q))
  have sz := fun N X (r : aux_sym_10453 (F^[1] R) N) => of_matrix_complex_lem_2 g (aux_sym_3013 g b 3) K (aux_sym_5336.trans (up g R 0 3)) (s.1.trans (up g R 0 3)) (N := N) (X := X) sβ
    (sd.mono (up g R 2 3)) (r.mono (up g R 1 3))
  refine ⟨m, ?_, _, aux_sym_5336.trans (up g R 0 9), ⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u =>
    congrFun (Q.eq_zero_of_complex_lem_115 ((sum_eq_lem_186 _ _).trans ((a c).1 u))), fun i j => (a _).2 i j (by
      rw [← Q.lie, sum_eq_lem_186]; simp only [aux_eq_lem_8107, Rat.cast_intCast]), b', c, d, p, q⟩, fun i => sz _ _ ((s.2.2 i).mono (aux_sym_4613 (F := F) g R)) (h_step_6302 i),
    fun i => sz _ _ (aux_lem_18221 (aux_sym_8675 (F := F) g b) fun _ => aux_lem_2683 (F := F) g b aux_sym_5663 (aux_sym_5555 i)) (h_step_31205 i), fun k => ?_⟩
  · rw [hm, Fintype.card_prod, Fintype.card_fin]
    exact ((Nat.mul_le_mul s.1 aux_sym_5336).trans (show _ ≤ aux_sym_9569 R by nlinarith [aux_le_lem_4 R])).trans ((aux_le_lem_6280 g b (k := 1)).trans (up g R 1 9))
  have aux_sym_6786 : aux_sym_8288 (F^[4] R) u := fun v => by
    obtain ⟨ε, x, y⟩ := aux_sym_2416 v (Classical.arbitrary ι)
    have y' := congrArg Complex.im y
    have l : aux_sym_1701 (F^[2] R) (((2 : ℂ) • ∑ k, (J k : ℂ) • (Q.ρ (Pi.single k 1)).map (K.s v)) (Classical.arbitrary ι) (Classical.arbitrary ι)) := by
      rw [Matrix.smul_apply, Matrix.sum_apply, two_smul]
      have := sum_mem_of_finset_lem_21 (F := F) g b (s := Finset.univ) ((Finset.card_fin n).trans_le hn) (fun k => aux_sym_2284 Complex.ofRealHom (aux_sym_5952 k))
        fun k => of_complex_lem_33 (K.s v) (s.2.2 k (Classical.arbitrary ι) (Classical.arbitrary ι))
      exact aux_lem_11234 (F := F) g (aux_sym_8675 (F := F) g b) this this
    have o : aux_sym_1701 (F^[3] R) ε := by
      rcases x with rfl | rfl
      exacts [aux_lem_14744 (aux_sym_3013 g b 3), aux_lem_2588 (F := F) g (aux_sym_3013 g b 2) (aux_lem_14744 (aux_sym_3013 g b 2))]
    have := aux_lem_21782 (F := F) g (aux_sym_3013 g b 3) (of_complex_lem_969 (F := F) g (aux_sym_3013 g b 2) l) o
    rw [y'] at this
    simpa using this
  have aux_sym_2220 : aux_sym_8288 (F R) w := fun v => by
    have := of_complex_lem_969 (F := F) g b (of_complex_lem_33 (K.s v) aux_sym_5663)
    rw [aux_sym_3055] at this
    simpa using this
  show aux_sym_1701 _ (t k)
  rw [aux_sym_9490]
  exact aux_sym_8505 (of_complex_lem_432 (F := F) g (aux_sym_3013 g b 7) (sum_mem_of_finset_lem_21 (F := F) g (aux_sym_3013 g b 6) (((Finset.card_fin _).trans_le aux_sym_5336).trans (up g R 0 6))
    (fun v => aux_sym_8505 (of_complex_lem_33 (K.s v) (aux_sym_3657 k)) (up g R 0 6)) fun v => aux_sym_2284 Complex.ofRealHom (x := -u v / w v) (div_eq_mul_inv (-u v) (w v) ▸
      aux_lem_2683 (F := F) g (aux_sym_3013 g b 5) (aux_lem_2588 (F := F) g (aux_sym_3013 g b 4) (aux_sym_6786 v)) (aux_lem_4805 (aux_sym_8505 (aux_sym_2220 v) (up g R 1 5)))))) (up g R 8 9)
omit b
theorem aux_sym_1588 (l : aux_sym_9112 R L) (h : 0 ∈ aux_sym_8060 L) : ∃ c : aux_sym_2281.aux_sym_280 L 0 n 1,
    (∀ i, AuxNs4330 (F^[7] R) (c.ρ i)) ∧ (∀ i, AuxNs4330 (F^[7] R) (c.z i)) ∧ aux_sym_8288 (F^[7] R) c.t := by
  obtain ⟨z, T, e, a, b, c, d⟩ := matrix_complex_eq_zero_lem_11 (Q := -aux_sym_9261 L ℚ) (by
    have := h.2
    rw [aux_eq_zero_lem_1359, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [aux_sym_9261])
  have s : ∀ x : aux_sym_3583 n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [sum_eq_of_finset_lem_161, aux_sym_8511]
  have o : aux_sym_10453 (F^[7] R) (0 : aux_sym_5046 n ℚ) := fun _ _ => aux_sym_738 (aux_sym_6691 (aux_sym_3013 g l.1 7))
  have k : aux_sym_10453 (F^[4] R) (-aux_sym_9261 L ℚ) := fun i j => aux_lem_2588 (F := F) g (aux_sym_3013 g l.1 3) (aux_lem_4616 g l i j)
  refine ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (aux_eq_zero_lem_300 h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => sum_of_matrix_lem_15 (by rw [← aux_eq_lem_5927, s]; simp only [aux_eq_lem_8107]), fun i => aux_sym_10937 _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, aux_eq_zero_lem_1453, neg_zero]), fun _ => rfl⟩, c, by simpa [aux_sym_9078.auxDef_6068] using d⟩, fun i =>
    of_matrix_lem_228 ((aux_sym_8405 (F := F) g l (aux_lem_11772 l.1 i)).mono (up g R 1 7)) o o fun p q =>
      aux_sym_8505 (aux_lem_2588 (F := F) g (aux_sym_8675 (F := F) g l.1) (aux_sym_8405 (F := F) g l (aux_lem_11772 l.1 i) q p)) (up g R 2 7), fun _ => ?_, fun _ => aux_lem_14744 (aux_sym_3013 g l.1 7)⟩
  · simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)
  · show aux_sym_10453 _ z
    rw [e]
    exact of_matrix_lem_228 o (fun p q => aux_lem_2588 (F := F) g (aux_sym_3013 g l.1 6) (of_matrix_card_lem_4 (F := F) g (aux_sym_3013 g l.1 4) (((Fintype.card_fin n).trans_le l.2.1).trans (up g R 0 4)) k p q))
      (k.mono (up g R 4 7)) o
end

theorem aux_sym_5928 (h : aux_sym_10637 F G) (aux_sym_6199 : auxDef_10206 F) (aux_sym_5381 : aux_sym_10158 F) : auxDef_10081 G := fun D E r A P R sd cm sp o => by
  have g := h.1
  have b := sd.1
  obtain ⟨l, y⟩ := aux_iff_lem_965.1 sd
  rcases o with o | o
  · have m : D.y₀ ∈ aux_sym_8060 D.L := D.mem
    generalize D.y₀ = J at o m
    subst o
    obtain ⟨c, p, q, s⟩ := aux_sym_1588 g l m
    exact ⟨_, l.2.1.trans (h.aux_sym_333 R 0), _, (aux_sym_6691 b).trans (h.aux_sym_333 R 0), c, fun i => aux_sym_10453.mono (h.aux_sym_333 R 7) (p i), fun i => aux_sym_10453.mono (h.aux_sym_333 R 7) (q i),
      s.mono (h.aux_sym_333 R 7)⟩
  obtain ⟨s, ne, Q, q⟩ := aux_sym_5381 D E r A P R sd cm sp o
  have := ne.to_subtype
  have := cm.1
  obtain ⟨E', -, hF⟩ := intermediate_field_complex_iff_lem E
  obtain ⟨sF, ⟨α, h_step_17806, h_step_17987, h_step_33222, h_step_28352⟩, -⟩ := (aux_sym_6199 R E b sp.1).2.2.2.2 cm
  obtain ⟨-, -, ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩, sg, -⟩ := aux_sym_6199 (F R) E' (aux_sym_8675 (F := F) g b) (sF E' hF)
  have u := up g R 1 2
  obtain ⟨m, m1, k, aux_sym_1112, c, p1, p2, aux_sym_838⟩ := aux_sym_8055 g (aux_sym_3013 g b 2) Q cm hF K aux_sym_5336 aux_sym_5555 aux_sym_3657 h_step_17806 h_step_33222 (fun z => by
    obtain ⟨a, a1, a2⟩ := cm.2.1
    exact a2 (Complex.conj_eq_iff_im.1 (h_step_28352 starRingAut (RingEquiv.refl ℂ) (by rw [z, map_zero, map_zero]) a a1))) (aux_sym_8505 h_step_17987 u) (sg K)
    (l.2.1.trans (up g R 0 2)) (y.mono (up g R 0 2)) ⟨q.1.trans u, q.2.1.mono u, fun k => (q.2.2 k).mono u⟩
  have v : F^[9] (F^[2] R) ≤ G R := h.aux_sym_333 R 11
  exact ⟨m, m1.trans v, k, aux_sym_1112.trans v, c, fun i => aux_sym_10453.mono v (p1 i), fun i => aux_sym_10453.mono v (p2 i), aux_sym_838.mono v⟩
end aux_sym_4729.aux_sym_5021.MatrixRingHomNs4
