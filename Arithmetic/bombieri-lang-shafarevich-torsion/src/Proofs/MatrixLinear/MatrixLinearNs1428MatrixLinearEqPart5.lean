import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.MatrixLinearNs1428

private lemma matrix_linear_eq_zero_lem_888 (hJ1 : ConvexMeasureNs1344) {g : ℕ} {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g)
    {a : AbelianHeightsNs14 g ℝ} (ha : a ∈ pp (MatrixLinearNs1444 τ)) (matrix_linear_eq_of_mvpoly_poly_lem_12 : ev τ (a.map ofReal) = 0) : a = 0 := by
  obtain ⟨hcx, -, hinj⟩ := hJ1 g τ hτ
  apply hinj
  set P : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ := fromRows τ (1 : ArtinGaloisNs1088 g) with hP
  set M := a.map ofReal * P with h_step_hyp_22732
  have hanti : a * MatrixLinearNs1444 τ + MatrixLinearNs1444 τ * a = 0 := by simpa [pp] using ha
  have h_eq_hyp_6616 : (MatrixLinearNs1444 τ).map ofReal * a.map ofReal = -(a.map ofReal * (MatrixLinearNs1444 τ).map ofReal) := by
    have h := congrArg ofRealHom.mapMatrix hanti
    rw [map_add, map_mul, map_mul, map_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have htop : M.toRows₁ = τ * M.toRows₂ := by
    have h : fromCols (1 : ArtinGaloisNs1088 g) (-τ) * fromRows M.toRows₁ M.toRows₂ = 0 := by
      rw [fromRows_toRows, h_step_hyp_22732, ← Matrix.mul_assoc]
      exact matrix_linear_eq_of_mvpoly_poly_lem_12
    rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul] at h
    exact sub_eq_zero.mp h
  have hM : M = P * M.toRows₂ := by
    conv_lhs => rw [← fromRows_toRows M, htop]
    rw [hP, fromRows_mul, Matrix.one_mul]
  have h1 : (MatrixLinearNs1444 τ).map ofReal * M = -(I • M) := by
    rw [h_step_hyp_22732, ← Matrix.mul_assoc, h_eq_hyp_6616, Matrix.neg_mul, Matrix.mul_assoc, hcx, Matrix.mul_smul]
  have h2 : (MatrixLinearNs1444 τ).map ofReal * M = I • M := by
    calc (MatrixLinearNs1444 τ).map ofReal * M = (MatrixLinearNs1444 τ).map ofReal * (P * M.toRows₂) := by rw [← hM]
      _ = I • (P * M.toRows₂) := by rw [← Matrix.mul_assoc, hcx, Matrix.smul_mul]
      _ = I • M := by rw [← hM]
  have h3 : (2 * I) • M = 0 := by
    rw [mul_smul, two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  exact (smul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)

theorem matrix_linear_eq_lem_9322 : IsComplexAnalyticEqPred222 := by
  intro hJ1 g τ hτ L E hL hE
  let φ : L →ₗ[ℝ] E :=
    { toFun := fun a => ⟨ev τ ((a : AbelianHeightsNs14 g ℝ).map ofReal), hE a a.2⟩
      map_add' := fun a b => by
        ext1
        simp [ev, Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by
        ext1
        have mvpoly_poly_coeff_eq_lem_106 : ((c • (a : AbelianHeightsNs14 g ℝ)).map ofReal) = (c : ℂ) • (a : AbelianHeightsNs14 g ℝ).map ofReal := by
          ext i j
          simp
        show ev τ (((c • a : L) : AbelianHeightsNs14 g ℝ).map ofReal) = c • ev τ ((a : AbelianHeightsNs14 g ℝ).map ofReal)
        rw [Submodule.coe_smul, mvpoly_poly_coeff_eq_lem_106, ev, ev, Matrix.mul_smul, Matrix.smul_mul, Complex.coe_smul] }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev τ ((a : AbelianHeightsNs14 g ℝ).map ofReal) = 0 := congrArg Subtype.val ha
    exact Subtype.ext (matrix_linear_eq_zero_lem_888 hJ1 hτ (hL a.2) matrix_linear_eq_of_mvpoly_poly_lem_12)
  calc Module.finrank ℝ L ≤ Module.finrank ℝ E := LinearMap.finrank_le_finrank_of_injective hφ
    _ = Module.finrank ℝ ℂ * Module.finrank ℂ E := (Module.finrank_mul_finrank ℝ ℂ E).symm
    _ = 2 * Module.finrank ℂ E := by rw [Complex.finrank_real_complex]

end MatrixLinearNs2372.MatrixLinearNs1428
