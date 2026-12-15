module
public import Proofs.ArtinGalois.ArtinGaloisNs66MatrixLinearExpansion
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs66CombinatoricsGraphLe
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart4
public import Proofs.CombinatoricsGraph.ArtinGaloisNs66CombinatoricsGraphCard
public import Proofs.ArtinGalois.ArtinGaloisNs66WittSubspaceEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.CoreArithmetic.PolynomialRingsNs2332MatrixLinearLt
public import Proofs.CoreArithmetic.PolynomialRingsNs2332Swap
public import Proofs.CoreArithmetic.PolynomialRingsNs2332WittSubspace534

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abelian_heights_eq_lem_24 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] (N : ℕ) [NeZero N]
    (AlgebraicNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ArtinGaloisStruct10 w.toExt)
    (p : CoreArithmeticNs226 L) (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p) (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S),
    tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef (Q.us Q.D.c₀)) ≤
      tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u') + K * Q.MvpolyPolyStruct30 ^ K * (Q.val_fld_6330 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  obtain ⟨K₁, hK₁, h₁⟩ := artin_galois_le_lem_2430 (L := L)
  obtain ⟨K₂, hK₂, h₂⟩ := exp_le_lem_258 (L := L)
  obtain ⟨K₃, hK₃, h₃⟩ := exp_le_lem_240 (L := L)
  refine ⟨K₁ + K₂ + K₃, by linarith, ?_⟩
  intro w sc g c σ₀ core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 h_step_hyp_47426 h_step_hyp_44734 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 core_arithmetic_le_lem_5848 N core_arithmetic_le_lem_5370 AlgebraicNumbers core_arithmetic_le_lem_5186 C core_arithmetic_le_lem_2266 core_arithmetic_le_lem_6098 cp p S Q
  have hj := h₁ w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C cp p S Q
  set e : ℝ := (Q.val_fld_6330 + sc.T⁻¹) ^ ((1 : ℝ) / 8) with he
  have hT : 0 ≤ sc.T⁻¹ := inv_nonneg.2 (by linarith [sc.artin_galois_le_lem_1846])
  have he0 : 0 ≤ e := Real.rpow_nonneg (by linarith [Q.prop_fld_2312]) _
  have IsConvexMeasureExistsPred82 : ∀ k : ℝ, k ≤ K₁ + K₂ + K₃ → Q.MvpolyPolyStruct30 ^ k ≤ Q.MvpolyPolyStruct30 ^ (K₁ + K₂ + K₃) := fun k hk =>
    Real.rpow_le_rpow_of_exponent_le Q.prop_fld_1400 hk
  have h_diff_hyp : 0 ≤ Q.MvpolyPolyStruct30 ^ (K₁ + K₂ + K₃) := Real.rpow_nonneg (by linarith [Q.prop_fld_1400]) _
  have hb₁ : K₁ * Q.MvpolyPolyStruct30 ^ K₁ * e ≤ K₁ * Q.MvpolyPolyStruct30 ^ (K₁ + K₂ + K₃) * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (IsConvexMeasureExistsPred82 _ (by linarith)) (by linarith)) he0
  have hs : tensorLiouvilleDef_126 Q.artinGaloisDef_196 Q.IsArtinGaloisExistsPred100 ≤ tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u') + (K₂ + K₃) * Q.MvpolyPolyStruct30 ^ (K₁ + K₂ + K₃) * e := by
    rcases Q.IsMatrixLePred24 with ha | ha
    · have h := h₂ w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C cp p S Q ha
      have hb : K₂ * Q.MvpolyPolyStruct30 ^ K₂ * e ≤ K₂ * Q.MvpolyPolyStruct30 ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (IsConvexMeasureExistsPred82 _ (by linarith)) (by linarith)) he0
      have h3 : 0 ≤ K₃ * Q.MvpolyPolyStruct30 ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) h_diff_hyp) he0
      nlinarith
    · have h := h₃ w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C cp p S Q ha
      have hb : K₃ * Q.MvpolyPolyStruct30 ^ K₃ * e ≤ K₃ * Q.MvpolyPolyStruct30 ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (IsConvexMeasureExistsPred82 _ (by linarith)) (by linarith)) he0
      have h2 : 0 ≤ K₂ * Q.MvpolyPolyStruct30 ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) h_diff_hyp) he0
      nlinarith
  nlinarith

end ArtinDedekindLSeries.ArtinGaloisNs66
