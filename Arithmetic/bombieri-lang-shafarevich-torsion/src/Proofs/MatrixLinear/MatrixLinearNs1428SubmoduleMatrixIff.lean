import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma submodule_matrix_iff_lem_8 (A : AbelianHeightsNs14 g ℚ) : A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ ↔ PolynomialRingsNs660 A := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, PolynomialRingsNs660, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

private lemma matrix_linear_prop_lem_54 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : AbelianHeightsNs14 g R}
    (h : PolynomialRingsNs660 a) : PolynomialRingsNs660 (a.map f) := by
  have matrix_eq_zero_lem_168 : (Matrix.J (Fin g) R).map f = Matrix.J (Fin g) S := by
    simp [Matrix.J, Matrix.fromBlocks_map, Matrix.map_neg, Matrix.map_one]
  unfold PolynomialRingsNs660 at h ⊢
  rw [← matrix_eq_zero_lem_168, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add f), h,
    Matrix.map_zero _ (map_zero f)]

private lemma matrix_linear_prop_lem_388 {R : Type} [CommRing R] {a b : AbelianHeightsNs14 g R} (ha : PolynomialRingsNs660 a) (hb : PolynomialRingsNs660 b) :
    PolynomialRingsNs660 (a - b) := by
  unfold PolynomialRingsNs660 at ha hb ⊢
  rw [transpose_sub, sub_mul, Matrix.mul_sub, sub_add_sub_comm, ha, hb, sub_zero]

private lemma matrix_linear_prop_lem_108 {R : Type} [CommRing R] {a b : AbelianHeightsNs14 g R} (ha : PolynomialRingsNs660 a) (hb : PolynomialRingsNs660 b) :
    PolynomialRingsNs660 (a * b - b * a) := by
  unfold PolynomialRingsNs660 at ha hb ⊢
  have ha' : aᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have hb' : bᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * b) := eq_neg_of_add_eq_zero_left hb
  rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ha', hb']
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hb', ha', Matrix.neg_mul, neg_neg, Matrix.mul_sub]
  abel

private lemma submodule_abs_eq_lem_20 {a : AbelianHeightsNs14 g ℝ} (h : a ∈ matrixLinearDef_666 (LieAlgebra.Symplectic.sp (Fin g) ℚ)) :
    PolynomialRingsNs660 a := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact matrix_linear_prop_lem_54 (Rat.castHom ℝ) ((submodule_matrix_iff_lem_8 A).1 hA)
  | zero => simp [PolynomialRingsNs660]
  | add x y _ _ hx hy =>
    unfold PolynomialRingsNs660 at hx hy ⊢
    rw [transpose_add, add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold PolynomialRingsNs660 at hx ⊢
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma matrix_linear_mem_lem_860 (val_fld_5704 : IsDiffOnDiffCompactExistsPred2) (val_fld_3308 : IsDiffOnDiffCompactExistsPred) {a : AbelianHeightsNs14 g ℝ} (h : PolynomialRingsNs660 a) :
    a ∈ matrixLinearDef_666 (LieAlgebra.Symplectic.sp (Fin g) ℚ) :=
  (val_fld_5704 g _ a).2 fun l => Submodule.subset_span ((submodule_matrix_iff_lem_8 _).2 ((val_fld_3308 g ⊥ a l).2 h))

private lemma matrix_eq_lem_2426 {τ : ArtinGaloisNs1088 g} (hτ : τ.IsSymm) {a : AbelianHeightsNs14 g ℂ} (ha : PolynomialRingsNs660 a) : (ev τ a).IsSymm := by
  have hP : fromCols (1 : ArtinGaloisNs1088 g) (-τ) = (fromRows τ (1 : ArtinGaloisNs1088 g))ᵀ * Matrix.J (Fin g) ℂ := by
    rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, hτ]
    simp
  have ha' : aᵀ * Matrix.J (Fin g) ℂ = -(Matrix.J (Fin g) ℂ * a) := eq_neg_of_add_eq_zero_left ha
  unfold ev Matrix.IsSymm
  rw [hP, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc aᵀ, ha']
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

private lemma matrix_linear_eq_lem_8768 {M : ArtinGaloisNs1088 g} (hM : M.IsSymm) : sym (mvpolyPolySuppDef_10 M) = M := by
  ext i j
  simp only [sym, mvpolyPolySuppDef_10, of_apply]
  split_ifs
  · rfl
  · exact hM.apply i j

private def matrixLinearDef_920 (g : ℕ) : complexAnalyticDef_90 g →ₗ[ℂ] ArtinGaloisNs1088 g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c v := by ext i j; simp only [sym, of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

theorem matrix_linear_mem_lem_944 : IsComplexAnalyticEqPred186 := by
  intro mvpolyPolyDef_950 _ val_fld_5704 val_fld_3308 val_fld_5562 g τ hτ
  have matrix_eq_zero_lem_168 : ∀ τ' ∈ absDef_314 g, PolynomialRingsNs660 (artinGaloisDef_132 τ') := fun τ' h => (mvpolyPolyDef_950 g τ' h).2.1.2.1
  refine ⟨LieAlgebra.Symplectic.sp (Fin g) ℚ, ⟨hτ, fun A hA => (submodule_matrix_iff_lem_8 A).1 hA, fun A hA => ?_⟩,
    ?_, ?_⟩
  · exact matrix_linear_mem_lem_860 val_fld_5704 val_fld_3308 (matrix_linear_prop_lem_108 (matrix_eq_zero_lem_168 τ hτ) (matrix_linear_prop_lem_54 (Rat.castHom ℝ) ((submodule_matrix_iff_lem_8 A).1 hA)))
  · ext τ'
    exact ⟨fun h => h.1, fun h => ⟨h, matrix_linear_mem_lem_860 val_fld_5704 val_fld_3308 (matrix_linear_prop_lem_388 (matrix_eq_zero_lem_168 τ' h) (matrix_eq_zero_lem_168 τ hτ))⟩⟩
  · have hL : matrixLinearDef_666 (LieAlgebra.Symplectic.sp (Fin g) ℚ) ⊓ norm_sum_le_lem τ ≤ pp (MatrixLinearNs1444 τ) := fun a ha => by
      have h2 := ha.2
      simp only [norm_sum_le_lem, pp, LinearMap.mem_ker, LinearMap.add_apply] at h2 ⊢
      rw [add_comm]
      exact h2
    have hE := val_fld_5562 g τ hτ _ (LinearMap.range (matrixLinearDef_920 g)) hL fun a ha =>
      ⟨mvpolyPolySuppDef_10 (ev τ (a.map ofReal)), matrix_linear_eq_lem_8768 (matrix_eq_lem_2426 hτ.1
        (matrix_linear_prop_lem_54 Complex.ofRealHom (submodule_abs_eq_lem_20 ha.1)))⟩
    have hr : Module.finrank ℂ (LinearMap.range (matrixLinearDef_920 g)) ≤ Fintype.card (complexAnalyticDef_106 g) :=
      (LinearMap.finrank_range_le _).trans (by simp)
    unfold finrankDef_12
    omega

end MatrixLinearNs2372.MatrixLinearNs1428
