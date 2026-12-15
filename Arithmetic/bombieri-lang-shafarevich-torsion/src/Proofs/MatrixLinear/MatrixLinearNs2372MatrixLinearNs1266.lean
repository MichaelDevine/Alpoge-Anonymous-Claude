import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def MatrixLinearNs1266 (𝔩 : Lie g) (w : AbelianHeightsNs14 g ℝ) : Prop := ∀ A ∈ 𝔩, w * toR A = toR A * w

private lemma MatrixLinearNs1266.matrix_linear_eq_lem_8956 {𝔩 : Lie g} {w : AbelianHeightsNs14 g ℝ} (hw : MatrixLinearNs1266 𝔩 w) :
    ∀ Y ∈ matrixLinearDef_666 𝔩, w * Y = Y * w := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨A, hA, rfl⟩ := hY
    exact hw A hA
  | zero => simp
  | add Y Z _ _ hY IsConvexMeasureExistsPred82 => rw [mul_add, add_mul, hY, IsConvexMeasureExistsPred82]
  | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc, hY]

private lemma MatrixLinearNs1266.add {𝔩 : Lie g} {v w : AbelianHeightsNs14 g ℝ} (core_arithmetic_eq_lem_15176 : MatrixLinearNs1266 𝔩 v) (hw : MatrixLinearNs1266 𝔩 w) :
    MatrixLinearNs1266 𝔩 (v + w) := fun A hA => by rw [add_mul, mul_add, core_arithmetic_eq_lem_15176 A hA, hw A hA]

private lemma MatrixLinearNs1266.mvpoly_poly_eq_lem_14 {𝔩 : Lie g} {w : AbelianHeightsNs14 g ℝ} (hw : MatrixLinearNs1266 𝔩 w) : MatrixLinearNs1266 𝔩 (-w) :=
  fun A hA => by rw [neg_mul, mul_neg, hw A hA]

private lemma MatrixLinearNs1266.smul {𝔩 : Lie g} {w : AbelianHeightsNs14 g ℝ} (c : ℝ) (hw : MatrixLinearNs1266 𝔩 w) : MatrixLinearNs1266 𝔩 (c • w) :=
  fun A hA => by rw [smul_mul_assoc, mul_smul_comm, hw A hA]

private lemma MatrixLinearNs1266.abelianHeightsDef_2 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ) {w : AbelianHeightsNs14 g ℝ} (hw : MatrixLinearNs1266 𝔩 w) :
    MatrixLinearNs1266 𝔩 (artinGaloisDef_132 τ * w - w * artinGaloisDef_132 τ) := by
  intro A hA
  have h := hw.matrix_linear_eq_lem_8956 _ (hN.2.2 A hA)
  have hA' := hw A hA
  calc (artinGaloisDef_132 τ * w - w * artinGaloisDef_132 τ) * toR A
      = artinGaloisDef_132 τ * (w * toR A) - w * (artinGaloisDef_132 τ * toR A - toR A * artinGaloisDef_132 τ) - w * toR A * artinGaloisDef_132 τ := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = toR A * (artinGaloisDef_132 τ * w - w * artinGaloisDef_132 τ) := by
        rw [h, hA']; simp only [mul_sub, sub_mul, mul_assoc]; abel

private lemma matrix_abs_lt_lem_42 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [toR, Matrix.J, Matrix.one_apply, apply_ite]

private lemma matrix_linear_eq_lem_6468 {A : AbelianHeightsNs14 g ℚ} (hA : PolynomialRingsNs660 A) :
    J (Fin g) ℝ * toR A = -((toR A)ᵀ * J (Fin g) ℝ) := by
  have e : ∀ M : AbelianHeightsNs14 g ℚ, (Rat.castHom ℝ).mapMatrix M = toR M := fun _ => rfl
  have measurableDef_2 : toR Aᵀ = (toR A)ᵀ := rfl
  have h := congrArg (Rat.castHom ℝ).mapMatrix hA
  rw [map_add, map_mul, map_mul, map_zero] at h
  simp only [e, matrix_abs_lt_lem_42, measurableDef_2] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma matrix_linear_eq_lem_11040 {A : AbelianHeightsNs14 g ℚ} (hA : PolynomialRingsNs660 A) :
    toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
  have h2 := matrix_linear_eq_lem_6468 hA
  have matrix_eq_zero_lem_168 := J_squared (Fin g) ℝ
  calc toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * J (Fin g) ℝ) * toR A * J (Fin g) ℝ := by
        rw [matrix_eq_zero_lem_168, neg_neg, one_mul]
    _ = -(J (Fin g) ℝ * (J (Fin g) ℝ * toR A) * J (Fin g) ℝ) := by
        simp only [neg_mul, mul_assoc]
    _ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
        rw [h2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc, matrix_eq_zero_lem_168, mul_one]

private lemma MatrixLinearNs1266.matrix_linear_eventually_lem_2 {𝔩 : Lie g} (mvpoly_poly_submodule_exists_lem_6 : IsMatrixMatrixEqZeroPred2 𝔩) {z : AbelianHeightsNs14 g ℝ} (hz : MatrixLinearNs1266 𝔩 z) :
    MatrixLinearNs1266 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
  intro A hA
  have ha := matrix_linear_eq_lem_11040 (mvpoly_poly_submodule_exists_lem_6 A hA)
  have hT : (toR A)ᵀ * zᵀ = zᵀ * (toR A)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hz A hA]
  have hb := matrix_linear_eq_lem_6468 (mvpoly_poly_submodule_exists_lem_6 A hA)
  calc J (Fin g) ℝ * zᵀ * J (Fin g) ℝ * toR A
      = -(J (Fin g) ℝ * ((toR A)ᵀ * zᵀ) * J (Fin g) ℝ) := by
        rw [hT]; simp only [mul_assoc, hb, mul_neg]
    _ = toR A * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
        rw [← mul_assoc (J (Fin g) ℝ) (toR A)ᵀ, ← neg_neg (J (Fin g) ℝ * (toR A)ᵀ), ← ha]
        simp only [mul_assoc, neg_mul, neg_neg]

private lemma matrix_linear_eq_lem_3092 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (z : AbelianHeightsNs14 g ℝ) :
    (matrixMatrixDef_250 τ)⁻¹ * zᵀ * matrixMatrixDef_250 τ = artinGaloisDef_132 τ * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) * artinGaloisDef_132 τ := by
  have hc := ((matrix_linear_eq_lem_7998 g).1 τ hτ).1
  have hω := J_squared (Fin g) ℝ
  have hinv : (matrixMatrixDef_250 τ)⁻¹ = -(artinGaloisDef_132 τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_left_inv
    calc -(artinGaloisDef_132 τ * J (Fin g) ℝ) * matrixMatrixDef_250 τ = artinGaloisDef_132 τ * (J (Fin g) ℝ * J (Fin g) ℝ) * artinGaloisDef_132 τ := by
          simp only [matrixMatrixDef_250, neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = 1 := by rw [hω, mul_neg_one, neg_mul, hc, neg_neg]
  rw [hinv]
  simp only [matrixMatrixDef_250, neg_mul, mul_neg, neg_neg, mul_assoc]

private lemma matrix_linear_eq_lem_2402 {J u : AbelianHeightsNs14 g ℝ} (matrix_eq_zero_lem_168 : J * J = -1) :
    J * u * J = (1 / 2 : ℝ) • (-(2 : ℝ) • u - (J * (J * u - u * J) - (J * u - u * J) * J)) := by
  have h1 : J * (J * u) = -u := by rw [← mul_assoc, matrix_eq_zero_lem_168, neg_one_mul]
  have h2 : u * J * J = -u := by rw [mul_assoc, matrix_eq_zero_lem_168, mul_neg_one]
  rw [mul_sub, sub_mul, h1, h2]
  simp only [mul_assoc]
  module

theorem matrix_linear_eq_lem_3324 : ArtinGaloisNs3142 := by
  intro g 𝔩 τ₀ z hN hz
  have hu : MatrixLinearNs1266 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := MatrixLinearNs1266.matrix_linear_eventually_lem_2 hN.2.1 hz
  set u := J (Fin g) ℝ * zᵀ * J (Fin g) ℝ
  have hJ₀ := ((matrix_linear_eq_lem_7998 g).1 τ₀ hN.1).1
  have hD : MatrixLinearNs1266 𝔩 (artinGaloisDef_132 τ₀ * u - u * artinGaloisDef_132 τ₀) := hu.abelianHeightsDef_2 hN
  have h_eq_hyp_594 := hD.abelianHeightsDef_2 hN
  refine ⟨fun A hA => ?_, fun τ hτ => ?_⟩
  · rw [matrix_linear_eq_lem_3092 hN.1, matrix_linear_eq_lem_2402 hJ₀]
    have h := ((hu.smul (-(2 : ℝ))).add h_eq_hyp_594.mvpoly_poly_eq_lem_14).smul (1 / 2 : ℝ)
    rw [← sub_eq_add_neg] at h
    exact h A hA
  · obtain ⟨h_mem_hyp_4058, hL⟩ := hτ
    have matrix_eq_zero_lem_168 := ((matrix_linear_eq_lem_7998 g).1 τ h_mem_hyp_4058).1
    have h_le_hyp_8424 : ∀ w, MatrixLinearNs1266 𝔩 w → artinGaloisDef_132 τ * w - w * artinGaloisDef_132 τ = artinGaloisDef_132 τ₀ * w - w * artinGaloisDef_132 τ₀ := by
      intro w hw
      have := hw.matrix_linear_eq_lem_8956 _ hL
      rw [mul_sub, sub_mul] at this
      rw [← sub_eq_zero]
      calc artinGaloisDef_132 τ * w - w * artinGaloisDef_132 τ - (artinGaloisDef_132 τ₀ * w - w * artinGaloisDef_132 τ₀)
          = -(w * artinGaloisDef_132 τ - w * artinGaloisDef_132 τ₀ - (artinGaloisDef_132 τ * w - artinGaloisDef_132 τ₀ * w)) := by abel
        _ = 0 := by rw [this, sub_self, neg_zero]
    rw [matrix_linear_eq_lem_3092 h_mem_hyp_4058, matrix_linear_eq_lem_3092 hN.1, matrix_linear_eq_lem_2402 matrix_eq_zero_lem_168, matrix_linear_eq_lem_2402 hJ₀, h_le_hyp_8424 u hu, h_le_hyp_8424 _ hD]

end MatrixLinearNs2372
