module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart89
public import Proofs.MatrixLinear.AnalyticZeroFreeMatrixLinearLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {convexMeasureDef_462 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → towerBound → 𝓞 L}
  {cN : Fin k → ℤ} {D : ConvexMeasureNs2026.Data2 w.W.M k}

open Classical in
theorem artin_galois_prop_of_exp_card_lem_2 (hI : ArtinGaloisStruct308 w ω n T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B j convexMeasureDef_462 b k V cN D)
    (h3 : 3 * τ ≤ h_step_hyp_28944)
    {t : ℝ} (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : t ≤ MatrixLinearNs540) {Θ : Type} [Fintype Θ] (Z : towerBound → Θ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : card_abs_prod_le_lem (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ h_step_hyp_28944 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_hyp_84 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsConvexMeasureEqPred184 (V (some γ)) Z) :
    ∃ y : w.W.M.F, ConvexMeasureNs836 y (IsLogCardNeZeroPred MatrixLinearNs540 T) ∧ dist y (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3 ∧
      k * artinGaloisDef_1034 n b j convexMeasureDef_462 A₀ t - 2 * coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.matrixLinearDef_38.matrixDef_630 (ConvexMeasureNs2026.matrixDef_26 (OnePoint.infty : OnePoint L)) y (IsLogCardNeZeroPred MatrixLinearNs540 T) := by
  obtain ⟨y, hyI, h_step_hyp_37684, h_step_hyp_18182, h_eq_hyp_1620⟩ := ArtinGaloisNs1024.core_arithmetic_prop_of_prime_zmod_lem hI h3 core_arithmetic_eq_lem_1284 ht Z IsConvexMeasureExistsPred82 hΘ κ hκ A₀ h_inj_hyp_84 hA
  refine ⟨y, hyI, h_step_hyp_37684, ?_⟩
  have hap : ∀ v, D.g v 0 0 * ConvexMeasureNs2026.matrixDef_26 (OnePoint.infty : OnePoint L) 0 1 ≠
      D.g v 0 1 * ConvexMeasureNs2026.matrixDef_26 (OnePoint.infty : OnePoint L) 0 0 := by
    intro v
    simp [hI.hg v, toF, coreArithmeticDef_198, ConvexMeasureNs2026.matrixDef_26, Matrix.map_apply]
  let h_step_hyp_7600 : ConvexMeasureNs2026.Data2 w.W.M (k + 1) :=
    { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (ConvexMeasureNs2026.matrixDef_26 OnePoint.infty)
      det := fun v => by
        induction v using Fin.lastCases with
        | last => simp [ConvexMeasureNs2026.matrixDef_26, Matrix.det_fin_two]
        | cast v => simpa using D.det v
      IsMatrixLePred24 := fun v u hvu => by
        induction v using Fin.lastCases with
        | last =>
          induction u using Fin.lastCases with
          | last => exact absurd rfl hvu
          | cast u =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro h
            exact hap u (by linear_combination -h)
        | cast v =>
          induction u using Fin.lastCases with
          | last => simpa using hap v
          | cast u =>
            simp only [Fin.snoc_castSucc]
            exact D.IsMatrixLePred24 fun h => hvu (by rw [h])
      z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
      R := Fin.snoc (α := fun _ => ℕ) D.R (IsLogCardNeZeroPred MatrixLinearNs540 T)
      int := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyI
        | cast v => simpa using D.int v }
  have hp : ((0 : L), (1 : L)) ≠ 0 := by simp
  have hci := matrix_linear_le_lem_2238 D h_step_hyp_7600 (fun v => by simp [h_step_hyp_7600]) (fun v => by simp [h_step_hyp_7600])
    (fun v => by simp [h_step_hyp_7600]) hp
  have hg := h_eq_hyp_1620 h_step_hyp_7600 (fun v => by simp [h_step_hyp_7600]) (fun v => by simp [h_step_hyp_7600]) (fun v => by simp [h_step_hyp_7600])
    (by simp [h_step_hyp_7600]) (by simp [h_step_hyp_7600]) (by simp [h_step_hyp_7600])
  have hgl : h_step_hyp_7600.g (Fin.last k) = ConvexMeasureNs2026.matrixDef_26 OnePoint.infty := by simp [h_step_hyp_7600]
  have h_log_height_finrank_le_hyp : h_step_hyp_7600.z (Fin.last k) = y := by simp [h_step_hyp_7600]
  have h_step_hyp_27298 : h_step_hyp_7600.R (Fin.last k) = IsLogCardNeZeroPred MatrixLinearNs540 T := by simp [h_step_hyp_7600]
  rw [hgl, h_log_height_finrank_le_hyp, h_step_hyp_27298] at hci
  have hy0 : 0 ≤ norm_integral_eq_of_measurable_lem y ^ 2 := sq_nonneg _
  linarith

end AnalyticZeroFree.Field.Quantitative
