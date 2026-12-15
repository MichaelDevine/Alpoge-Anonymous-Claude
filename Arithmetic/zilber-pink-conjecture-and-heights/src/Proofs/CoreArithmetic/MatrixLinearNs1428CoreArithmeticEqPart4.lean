import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.MatrixLinearNs1428

private lemma core_arithmetic_eq_lem_256 {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (M : AbelianHeightsNs14 g ℝ) (N : AbelianHeightsNs14 g ℚ) :
    (M * N.map (Rat.cast : ℚ → ℝ)).map l = M.map l * N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma core_arithmetic_eq_lem_8578 {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (N : AbelianHeightsNs14 g ℚ) (M : AbelianHeightsNs14 g ℝ) :
    (N.map (Rat.cast : ℚ → ℝ) * M).map l = N * M.map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

private lemma core_arithmetic_eq_lem_6478 {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (N : AbelianHeightsNs14 g ℚ) :
    (r • N.map (Rat.cast : ℚ → ℝ)).map l = l r • N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma core_arithmetic_eq_lem_14668 {g : ℕ} (γ : IsMultiplicativeSpectrumPoint g) :
    complexAnalyticDef_30 ℝ γ = (complexAnalyticDef_30 ℚ γ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [complexAnalyticDef_30]

private lemma core_arithmetic_eq_lem_24214 {g : ℕ} (γ : IsMultiplicativeSpectrumPoint g) (b : AbelianHeightsNs14 g ℚ) :
    complexAnalyticDef_136 ℝ γ (b.map (Rat.cast : ℚ → ℝ)) = (complexAnalyticDef_136 ℚ γ b).map (Rat.cast : ℚ → ℝ) := by
  have h : ∀ X Y : AbelianHeightsNs14 g ℚ, (X * Y).map (Rat.cast : ℚ → ℝ) =
      X.map (Rat.cast : ℚ → ℝ) * Y.map (Rat.cast : ℚ → ℝ) :=
    fun X Y => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [complexAnalyticDef_136, complexAnalyticDef_136, core_arithmetic_eq_lem_14668, core_arithmetic_eq_lem_14668, h, h]

private lemma core_arithmetic_eq_lem_7364 {g : ℕ} (γ : IsMultiplicativeSpectrumPoint g) (b : AbelianHeightsNs14 g ℚ) :
    complexAnalyticDef_136 ℝ γ (b.map (Rat.cast : ℚ → ℝ)) - b.map (Rat.cast : ℚ → ℝ) =
      (complexAnalyticDef_136 ℚ γ b - b).map (Rat.cast : ℚ → ℝ) := by
  rw [core_arithmetic_eq_lem_24214]
  ext i j
  simp

private lemma matrix_eq_lem_1440 {g : ℕ} (R : Type) [CommRing R] (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_136 R γ 1 = 1 := by
  have h : ∀ X Y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (X * Y).map (Int.cast : ℤ → R) = X.map (Int.cast : ℤ → R) * Y.map (Int.cast : ℤ → R) :=
    fun X Y => Matrix.map_mul (f := Int.castRingHom R)
  have hγ : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  rw [complexAnalyticDef_136, Matrix.mul_one, complexAnalyticDef_30, complexAnalyticDef_30, ← h, hγ]
  ext i j
  simp [Matrix.one_apply]

private lemma matrix_eq_lem_254 (g : ℕ) :
    Matrix.J (Fin g) ℝ = (Matrix.J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem submodule_sum_exists_lem_4 : IsDiffOnDiffCompactExistsPred := by
  intro g Γ a l
  refine ⟨fun ⟨s, c, hs, h⟩ => ⟨s, fun γ => l (c γ), hs, fun b => ?_⟩, fun ha => ?_⟩
  ·
    have hsum : (∑ γ ∈ s, c γ) • (1 : AbelianHeightsNs14 g ℝ) = 0 := by
      have h1 := h 1
      simp only [Matrix.mul_one, Matrix.one_mul, sub_self, matrix_eq_lem_1440] at h1
      rw [Finset.sum_smul, ← h1]
    have key : ∀ B : AbelianHeightsNs14 g ℝ, a * B - B * a = ∑ γ ∈ s, c γ • (complexAnalyticDef_136 ℝ γ B - B) := by
      intro B
      have hB : ∑ γ ∈ s, c γ • B = 0 := by
        rw [← Finset.sum_smul, ← Matrix.mul_one B, ← Matrix.mul_smul, hsum, Matrix.mul_zero]
      simp only [smul_sub, Finset.sum_sub_distrib, hB, sub_zero]
      exact h B
    have hb := congrArg (fun M : AbelianHeightsNs14 g ℝ => M.map l) (key (b.map (Rat.cast : ℚ → ℝ)))
    simp only [core_arithmetic_eq_lem_7364] at hb
    have mvpoly_poly_coeff_eq_lem_106 : ∀ M N : AbelianHeightsNs14 g ℝ, (M - N).map l = M.map l - N.map l := fun M N => by
      ext i j; simp
    have h_step_hyp_23452 : ∀ F : IsMultiplicativeSpectrumPoint g → AbelianHeightsNs14 g ℝ, (∑ γ ∈ s, F γ).map l = ∑ γ ∈ s, (F γ).map l :=
      fun F => by ext i j; simp [Matrix.sum_apply]
    rw [mvpoly_poly_coeff_eq_lem_106, core_arithmetic_eq_lem_256, core_arithmetic_eq_lem_8578, h_step_hyp_23452] at hb
    simp only [core_arithmetic_eq_lem_6478] at hb
    have coreArithmeticDef_2274 : ∀ M : AbelianHeightsNs14 g ℚ, M.map (Rat.cast : ℚ → ℚ) = M := fun M => by ext i j; simp
    simpa [coreArithmeticDef_2274] using hb
  ·
    unfold IsMatrixMatrixEqZeroPred2 at ha ⊢
    have h0 := congrArg (fun M : AbelianHeightsNs14 g ℝ => M.map l) ha
    rw [matrix_eq_lem_254] at h0
    have mvpoly_poly_coeff_eq_lem_106 : ∀ M N : AbelianHeightsNs14 g ℝ, (M + N).map l = M.map l + N.map l := fun M N => by
      ext i j; simp
    rw [mvpoly_poly_coeff_eq_lem_106, core_arithmetic_eq_lem_256, core_arithmetic_eq_lem_8578, Matrix.transpose_map] at h0
    rw [h0]
    exact Matrix.map_zero _ (map_zero l)

end MatrixLinearNs2372.MatrixLinearNs1428
