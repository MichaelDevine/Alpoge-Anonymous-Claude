import Mathlib
import Proofs.Matrix.MatrixDetLinIndep4
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma aux_iff_lem_130 (A : AuxNs196 g ℚ) : A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ ↔ aux_sym_2941 A := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, aux_sym_2941, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

private lemma of_ring_hom_lem_6 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : AuxNs196 g R}
    (h : aux_sym_2941 a) : aux_sym_2941 (a.map f) := by
  have aux_sym_5952 : (Matrix.J (Fin g) R).map f = Matrix.J (Fin g) S := by
    simp [Matrix.J, Matrix.fromBlocks_map, Matrix.map_neg, Matrix.map_one]
  unfold aux_sym_2941 at h ⊢
  rw [← aux_sym_5952, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add f), h,
    Matrix.map_zero _ (map_zero f)]

private lemma aux_lem_5395 {R : Type} [CommRing R] {a b : AuxNs196 g R} (ha : aux_sym_2941 a) (hb : aux_sym_2941 b) :
    aux_sym_2941 (a - b) := by
  unfold aux_sym_2941 at ha hb ⊢
  rw [transpose_sub, sub_mul, Matrix.mul_sub, sub_add_sub_comm, ha, hb, sub_zero]

private lemma aux_lem_1338 {R : Type} [CommRing R] {a b : AuxNs196 g R} (ha : aux_sym_2941 a) (hb : aux_sym_2941 b) :
    aux_sym_2941 (a * b - b * a) := by
  unfold aux_sym_2941 at ha hb ⊢
  have ha' : aᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have hb' : bᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * b) := eq_neg_of_add_eq_zero_left hb
  rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ha', hb']
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hb', ha', Matrix.neg_mul, neg_neg, Matrix.mul_sub]
  abel

private lemma aux_lem_21497 {a : AuxNs196 g ℝ} (h : a ∈ aux_sym_4713 (LieAlgebra.Symplectic.sp (Fin g) ℚ)) :
    aux_sym_2941 a := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact of_ring_hom_lem_6 (Rat.castHom ℝ) ((aux_iff_lem_130 A).1 hA)
  | zero => simp [aux_sym_2941]
  | add x y _ _ hx hy =>
    unfold aux_sym_2941 at hx hy ⊢
    rw [transpose_add, add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold aux_sym_2941 at hx ⊢
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma aux_mem_lem_860 (aux_sym_9344 : auxDef_7933) (aux_sym_5580 : auxDef_5172) {a : AuxNs196 g ℝ} (h : aux_sym_2941 a) :
    a ∈ aux_sym_4713 (LieAlgebra.Symplectic.sp (Fin g) ℚ) :=
  (aux_sym_9344 g _ a).2 fun l => Submodule.subset_span ((aux_iff_lem_130 _).2 ((aux_sym_5580 g ⊥ a l).2 h))

private lemma of_complex_lem_754 {τ : aux_sym_3628 g} (hτ : τ.IsSymm) {a : AuxNs196 g ℂ} (ha : aux_sym_2941 a) : (ev τ a).IsSymm := by
  have hP : fromCols (1 : aux_sym_3628 g) (-τ) = (fromRows τ (1 : aux_sym_3628 g))ᵀ * Matrix.J (Fin g) ℂ := by
    rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, hτ]
    simp
  have ha' : aᵀ * Matrix.J (Fin g) ℂ = -(Matrix.J (Fin g) ℂ * a) := eq_neg_of_add_eq_zero_left ha
  unfold ev Matrix.IsSymm
  rw [hP, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc aᵀ, ha']
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

private lemma aux_eq_lem_10294 {M : aux_sym_3628 g} (hM : M.IsSymm) : sym (aux_sym_1184 M) = M := by
  ext i j
  simp only [sym, aux_sym_1184, of_apply]
  split_ifs
  · rfl
  · exact hM.apply i j

private def linearMapDef_78 (g : ℕ) : complexDef_360 g →ₗ[ℂ] aux_sym_3628 g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c v := by ext i j; simp only [sym, of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

theorem aux_lem_11432 : auxDef_7624 := by
  intro aux_sym_7167 _ aux_sym_9344 aux_sym_5580 aux_sym_9149 g τ hτ
  have aux_sym_5952 : ∀ τ' ∈ aux_sym_5808 g, aux_sym_2941 (aux_sym_822 τ') := fun τ' h => (aux_sym_7167 g τ' h).2.1.2.1
  refine ⟨LieAlgebra.Symplectic.sp (Fin g) ℚ, ⟨hτ, fun A hA => (aux_iff_lem_130 A).1 hA, fun A hA => ?_⟩,
    ?_, ?_⟩
  · exact aux_mem_lem_860 aux_sym_9344 aux_sym_5580 (aux_lem_1338 (aux_sym_5952 τ hτ) (of_ring_hom_lem_6 (Rat.castHom ℝ) ((aux_iff_lem_130 A).1 hA)))
  · ext τ'
    exact ⟨fun h => h.1, fun h => ⟨h, aux_mem_lem_860 aux_sym_9344 aux_sym_5580 (aux_lem_5395 (aux_sym_5952 τ' h) (aux_sym_5952 τ hτ))⟩⟩
  · have hL : aux_sym_4713 (LieAlgebra.Symplectic.sp (Fin g) ℚ) ⊓ aux_sym_19 τ ≤ pp (aux_sym_5531 τ) := fun a ha => by
      have h2 := ha.2
      simp only [aux_sym_19, pp, LinearMap.mem_ker, LinearMap.add_apply] at h2 ⊢
      rw [add_comm]
      exact h2
    have hE := aux_sym_9149 g τ hτ _ (LinearMap.range (linearMapDef_78 g)) hL fun a ha =>
      ⟨aux_sym_1184 (ev τ (a.map ofReal)), aux_eq_lem_10294 (of_complex_lem_754 hτ.1
        (of_ring_hom_lem_6 Complex.ofRealHom (aux_lem_21497 ha.1)))⟩
    have hr : Module.finrank ℂ (LinearMap.range (linearMapDef_78 g)) ≤ Fintype.card (aux_sym_6959 g) :=
      (LinearMap.finrank_range_le _).trans (by simp)
    unfold aux_sym_5355
    omega

end aux_sym_9078.aux_sym_5475
