module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart30
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart5
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPrimePart3
import Proofs.ArtinGalois.CombinatoricsGraphNs618LogPrimeInj
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjLeCard
import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeLeLog
import Proofs.MatrixLinear.AnalyticZeroFreeMatrixLinearLePart2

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
theorem artin_galois_prop_of_log_exp_lem (hI : ArtinGaloisStruct308 w ω n T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B j convexMeasureDef_462 b k V cN D)
    (h3 : 3 * τ ≤ h_step_hyp_28944) (u : 𝓞 L)
    (hu : ∀ v, convexMeasureDef_462 • u ≠ ((cN v : ℤ) : 𝓞 L)) (h_step_hyp_4510 : Real.log (1 + NumberField.house (u : L)) ≤ T ^ 2)
    {t : ℝ} (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : t ≤ MatrixLinearNs540) {Θ : Type} [Fintype Θ] (Z : towerBound → Θ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : card_abs_prod_le_lem (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ h_step_hyp_28944 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_hyp_84 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsConvexMeasureEqPred184 (V (some γ)) Z) :
    ∃ y : w.W.M.F, ConvexMeasureNs836 y (IsLogCardNeZeroPred MatrixLinearNs540 T) ∧ dist y (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3 ∧
      k * artinGaloisDef_1034 n b j convexMeasureDef_462 A₀ t - 2 * coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.matrixLinearDef_38.matrixDef_630 (toF (coreArithmeticDef_198 (convexMeasureDef_462 • u))) y (IsLogCardNeZeroPred MatrixLinearNs540 T) := by
  have hT := hI.hT
  have hk := hI.hk
  have prop_fld_806 := hI.prop_fld_806
  have core_arithmetic_exists_lem_758 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have val_fld_2864 : (0 : ℝ) < T := by linarith only [hT]
  have hR1 : 1 ≤ R := by nlinarith only [hI.prop_fld_186, sq_nonneg (MatrixLinearNs540 * T)]
  have hB0 : 0 ≤ B := le_trans (w.sum_le_lem_770 (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have h_mem_hyp_2236 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have h_card_le_hyp_84 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_step_hyp_41072 : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, h_mem_hyp_2236, h_card_le_hyp_84]
  have h_mem_hyp_2262 : PlacedTensorLiouville.MatrixLinearNs370.H Z ≤ 2 * T := by
    rw [IsConvexMeasureExistsPred82.H]
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · have h1 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast h0
      calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log h1 hΘ
        _ = 2 * T := Real.log_exp _
  have det_eq_lem_132 : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith only [hT])
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith only [det_eq_lem_132, hs0, hT]
  have h_sum_hyp_338 : √(2 * T) ≤ T := by nlinarith only [det_eq_lem_132, hs0, hT]
  have h_lt_hyp_1960 : PlacedTensorLiouville.MatrixLinearNs370.H Z ≤ √(2 * T) ^ 2 := by rw [det_eq_lem_132]; exact h_mem_hyp_2262
  have h_lt_hyp_1076 : 0 < √(2 * T) * t := by positivity
  have diff_on_diff_exists_lem_8 : Real.log (√(2 * T) * t) ≤ √(2 * T) * t - 1 := Real.log_le_sub_one_of_pos h_lt_hyp_1076
  have hceil : MatrixLinearNs540 ^ 2 * T ^ 2 ≤ (IsLogCardNeZeroPred MatrixLinearNs540 T : ℝ) := Nat.le_ceil _
  have h_lt_hyp_784 : (IsLogCardNeZeroPred MatrixLinearNs540 T : ℝ) ≤ R := by
    have := Nat.ceil_lt_add_one (show 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 by positivity)
    unfold IsLogCardNeZeroPred
    linarith only [this, hI.prop_fld_186]
  have hR₀ : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) + 3 ≤ (IsLogCardNeZeroPred MatrixLinearNs540 T : ℝ) := by
    have h1 : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) ≤ t * 20 * √(2 * T) * (√(2 * T) * t) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [diff_on_diff_exists_lem_8])
      positivity
    have h2 : t * 20 * √(2 * T) * (√(2 * T) * t) = 40 * t ^ 2 * T := by nlinarith only [det_eq_lem_132]
    have h3 : t ^ 2 ≤ MatrixLinearNs540 ^ 2 := by nlinarith only [ht, core_arithmetic_eq_lem_1284]
    have h4 : 40 * MatrixLinearNs540 ^ 2 * T + 3 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := by
      have h_step_hyp_26376 : 40 * T + 1 ≤ T ^ 2 := by nlinarith only [hT]
      have val_fld_2436 : 3 ≤ MatrixLinearNs540 ^ 2 := by nlinarith only [prop_fld_806]
      have := mul_le_mul_of_nonneg_left h_step_hyp_26376 (sq_nonneg MatrixLinearNs540)
      nlinarith only [this, val_fld_2436]
    nlinarith only [h1, h2, h3, h4, hceil, hT]
  obtain ⟨y, hyf, hyI, hyh, h_step_hyp_37684, -, h_step_hyp_56252⟩ := prime_le_of_log_lem_4 w IsConvexMeasureExistsPred82.1 hσ h_lt_hyp_1960 core_arithmetic_eq_lem_1284 hR₀
  have h_le_hyp_4266 : w.height_2 y ≤ R := by
    have h_step_hyp_61424 : 0 ≤ t * √(2 * T) + t + 1 := by positivity
    have h1 : w.artinGaloisDef_1328 * (t * √(2 * T) + t + 1) ≤ T * (t * √(2 * T) + t + 1) :=
      mul_le_mul_of_nonneg_right hI.prop_fld_2202 h_step_hyp_61424
    have h2 : t * √(2 * T) ≤ MatrixLinearNs540 * T := mul_le_mul ht h_sum_hyp_338 hs0 (by linarith only [prop_fld_806])
    have h3 : T * (t * √(2 * T) + t + 1) ≤ T * (MatrixLinearNs540 * T + MatrixLinearNs540 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, ht]) val_fld_2864.le
    have h4 : T * (MatrixLinearNs540 * T + MatrixLinearNs540 + 1) ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := by
      have h_le_hyp_5460 : 0 ≤ MatrixLinearNs540 * T := by nlinarith only [hT, prop_fld_806]
      have ha := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ MatrixLinearNs540 by linarith only [prop_fld_806]) h_le_hyp_5460
      have hb : MatrixLinearNs540 ≤ MatrixLinearNs540 * T := by nlinarith only [hT, prop_fld_806]
      have hc : 1 ≤ MatrixLinearNs540 * T := by nlinarith only [hT, prop_fld_806]
      have h_step_hyp_50878 : MatrixLinearNs540 * T + MatrixLinearNs540 + 1 ≤ MatrixLinearNs540 ^ 2 * T := by nlinarith only [ha, hb, hc]
      have := mul_le_mul_of_nonneg_left h_step_hyp_50878 val_fld_2864.le
      nlinarith only [this]
    linarith only [hyh, h1, h3, h4, hI.prop_fld_186]
  have h_step_hyp_7268 := ArtinGaloisNs158.artin_galois_eq_lem_9250 convexMeasureDef_462 u
  obtain ⟨E₁, h_ne_zero_hyp_186, hlast, hz, h_supp_mem_hyp_58, h_log_height_finrank_le_hyp, h_step_hyp_27298, h_step_hyp_41356⟩ := ArtinGaloisNs158.artin_galois_prop_of_log_card_lem_34 w cN D hI.hg hI.hfin hT hk hR1 hB0
    hI.hR hI.hD hI.diff_on_diff_exists_lem_8 hI.prop_fld_2202 h_step_hyp_41072 hI.hΛ (convexMeasureDef_462 • u) hu (by rw [h_step_hyp_7268]; exact h_step_hyp_4510) y hyf hyI h_lt_hyp_784 h_le_hyp_4266
  have h_log_hyp_208 : ∀ v, Real.log (1 + NumberField.house (((convexMeasureDef_462 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤ 2 * T ^ 2 := by
    intro v
    have infPlaceFinPlaceDiscrDef := NumberField.house_nonneg ((u : L))
    have hc0 : 0 ≤ |(cN v : ℝ)| := abs_nonneg _
    have hle : NumberField.house (((convexMeasureDef_462 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        NumberField.house (u : L) + |(cN v : ℝ)| := by
      have e : (((convexMeasureDef_462 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((convexMeasureDef_462 • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast, Int.cast_neg]
        ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans (le_of_eq ?_)
      rw [h_step_hyp_7268, NumberField.house_intCast]
      push_cast
      rw [abs_neg]
    have hpos : 0 < 1 + NumberField.house (((convexMeasureDef_462 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) := by
      have := NumberField.house_nonneg (((convexMeasureDef_462 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)
      linarith only [this]
    have h1 : 1 + NumberField.house (((convexMeasureDef_462 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        (1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|) := by nlinarith only [hle, infPlaceFinPlaceDiscrDef, hc0]
    calc Real.log (1 + NumberField.house (((convexMeasureDef_462 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
        ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) := Real.log_le_log hpos h1
      _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * T ^ 2 := by linarith only [h_step_hyp_4510, hI.diff_on_diff_exists_lem_8 v]
  have hcol := ω.matrix_linear_mem_lem_1724 (Finset.univ : Finset (Fin k))
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ) _ fun v _ =>
      card_ne_zero_of_log_lem w hI.hω (sub_ne_zero.2 (hu v)) (by positivity) (h_log_hyp_208 v)
  have h_eq_hyp_9230 := ω.matrix_linear_mem_lem_1724 (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.val_fld_5684 v
  have h_sum_hyp_102 : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ ≤ 1 / 8 := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
    have hΛ := hI.hΛ
    rw [← hX] at hΛ
    have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
    have h_le_hyp_1638 : 500 ≤ X := by rw [hX]; nlinarith only [core_arithmetic_exists_lem_758, hS]
    have h_le_hyp_286 : T ≤ X := by rw [hX]; nlinarith only [core_arithmetic_exists_lem_758, hS, hR1, hB0, hT]
    have h_step_hyp_880 : (k : ℝ) ≤ X := by rw [hX]; nlinarith only [core_arithmetic_exists_lem_758, hS]
    have hs : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ =
        (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) / ω.Λ := by
      simp [mul_div_assoc]
    rw [hs, div_le_iff₀ ω.val_fld_550]
    have h1 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) ≤ X * (2 * X * (3 * X ^ 2)) := by
      have val_fld_6406 : 2 * T ^ 2 + 1 ≤ 3 * X ^ 2 := by nlinarith only [h_le_hyp_286, hT]
      have hA : 2 * (Fintype.card w.D : ℝ) ≤ 2 * X := by linarith only [h_step_hyp_41072, h_le_hyp_286]
      have hB : 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) ≤ 2 * X * (3 * X ^ 2) :=
        mul_le_mul hA val_fld_6406 (by positivity) (by positivity)
      exact mul_le_mul h_step_hyp_880 hB (by positivity) (by positivity)
    have h2 : 8 * (X * (2 * X * (3 * X ^ 2))) ≤ X ^ 90 := by
      have e : 8 * (X * (2 * X * (3 * X ^ 2))) = 48 * X ^ 4 := by ring
      have h5 : X ^ 5 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_le_hyp_1638]) (by norm_num)
      have h4 : 0 ≤ X ^ 4 := by positivity
      have matrix_linear_eq_lem_8308 : X ^ 5 = X * X ^ 4 := by ring
      rw [e]
      nlinarith only [h5, h4, matrix_linear_eq_lem_8308, h_le_hyp_1638]
    linarith only [h1, h2, hΛ]
  have h_step_hyp_34028 : ε + ∑ _v : Fin k, ε + ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ +
      2 * (Fintype.card w.D : ℝ) * IsLogPrimeInjEqZeroPred w E₁ / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, h_step_hyp_41356, h0, h_sum_hyp_102]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, h_step_hyp_41356, h0, h_sum_hyp_102]
  obtain ⟨P, h_step_hyp_36616, ⟨⟨hinj, h_step_hyp_37070⟩, h_step_hyp_4562⟩, h_step_hyp_4520⟩ :=
    ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω hI.prop_fld_2334 h_eq_hyp_9230) hcol)
      (AnalyticZeroFree.Field.Quantitative.prime_inj_ne_zero_lem w ω hI.hω E₁).2) h_step_hyp_34028
  obtain ⟨h_mvpoly_poly_hyp_118, h_ideal_hyp_78⟩ := hI.prop_fld_166 P h_step_hyp_36616
  have h_le_hyp_7030 : 0 ≤ e₁ := le_trans dist_nonneg (h_step_hyp_37070 ⟨0, by omega⟩ (Finset.mem_univ _) h_mvpoly_poly_hyp_118 h_ideal_hyp_78)
  have h_eq_hyp_1620 := ArtinGaloisNs158.artin_galois_prop_of_prime_inj_lem_2 hI h3 h_step_hyp_36616 h_mvpoly_poly_hyp_118 h_ideal_hyp_78 hinj (fun v => h_step_hyp_37070 v (Finset.mem_univ _) h_mvpoly_poly_hyp_118 h_ideal_hyp_78) u
    (fun v => h_step_hyp_4562 v (Finset.mem_univ _)) core_arithmetic_eq_lem_1284 ht Z IsConvexMeasureExistsPred82 hΘ κ hκ A₀ h_inj_hyp_84 hA E₁ h_ne_zero_hyp_186 hlast hz
    (by rw [h_log_height_finrank_le_hyp]; exact h_step_hyp_56252 P (hI.hω h_step_hyp_36616)) h_step_hyp_4520
  have h_le_hyp_1368 : ∀ v : Fin k, E₁.g v.castSucc = D.g v := fun v => by rw [E₁.cast, h_ne_zero_hyp_186, hI.hg]
  have hnc := AnalyticZeroFree.matrix_linear_le_lem_2238 D E₁.toData2 h_le_hyp_1368 hz h_supp_mem_hyp_58 (p := ((0 : L), (1 : L))) (by simp)
  have hgl : E₁.g (Fin.last k) = toF (coreArithmeticDef_198 (convexMeasureDef_462 • u)) := by rw [E₁.cast, hlast]
  rw [hgl, h_log_height_finrank_le_hyp, h_step_hyp_27298] at hnc
  have hny : norm_integral_eq_of_measurable_lem y ≤ 3 + MatrixLinearNs540 * √(2 * T) := by
    have hF0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _
    have hF : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ^ 2 = PlacedTensorLiouville.MatrixLinearNs370.H Z := convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82.1
    have hFs : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ √(2 * T) := by
      rw [← Real.sqrt_sq hF0]
      exact Real.sqrt_le_sqrt (by rw [hF]; exact h_mem_hyp_2262)
    have matrix_linear_exists_lem_1318 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith only [core_arithmetic_eq_lem_1284])
    have hn : norm_integral_eq_of_measurable_lem (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ MatrixLinearNs540 * √(2 * T) := by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, matrix_linear_exists_lem_1318]
      exact mul_le_mul ht hFs hF0 (by linarith only [prop_fld_806])
    have h_eq_hyp_6180 := dist_triangle y (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) 0
    simp only [norm_integral_eq_of_measurable_lem] at h_eq_hyp_6180 hn ⊢
    linarith only [h_eq_hyp_6180, hn, h_step_hyp_37684]
  have h_eq_hyp_786 : 0 ≤ norm_integral_eq_of_measurable_lem y := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _
  have h_le_hyp_15308 : norm_integral_eq_of_measurable_lem y ^ 2 ≤ 18 + 4 * MatrixLinearNs540 ^ 2 * T := by
    have h1 : norm_integral_eq_of_measurable_lem y ^ 2 ≤ (3 + MatrixLinearNs540 * √(2 * T)) ^ 2 := pow_le_pow_left₀ h_eq_hyp_786 hny 2
    have h2 : (3 + MatrixLinearNs540 * √(2 * T)) ^ 2 ≤ 2 * 9 + 2 * (MatrixLinearNs540 ^ 2 * √(2 * T) ^ 2) := by
      nlinarith only [sq_nonneg (3 - MatrixLinearNs540 * √(2 * T))]
    rw [det_eq_lem_132] at h2
    linarith only [h1, h2]
  have h_le_hyp_6338 : 0 ≤ coreArithmeticDef_1238 MatrixLinearNs540 T h_step_hyp_28944 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold coreArithmeticDef_1238 coreArithmeticDef_620
    positivity
  have h_step_hyp_59776 : 10 * MatrixLinearNs540 ^ 2 * T + 1 ≤ coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold coreArithmeticDef_1628
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [h_le_hyp_7030]
      have : 0 ≤ MatrixLinearNs540 := by linarith only [prop_fld_806]
      positivity
    linarith only [h_le_hyp_6338, this]
  have h_le_hyp_9770 : 10 ^ 6 ≤ MatrixLinearNs540 ^ 2 * T := by nlinarith only [prop_fld_806, hT]
  have hD : norm_integral_eq_of_measurable_lem ((E₁.h w.W.mass).convex_measure_eq_lem_120 ((0 : L), (1 : L))) ^ 2 = norm_integral_eq_of_measurable_lem (E₁.toData2.matrixLinearDef_38.convex_measure_eq_lem_120 ((0 : L), (1 : L))) ^ 2 := rfl
  rw [← hD] at hnc
  have hA : (norm_integral_eq_of_measurable_lem ((E₁.h w.W.mass).convex_measure_eq_lem_120 ((0 : L), (1 : L))) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((0 : L), (1 : L))) ^ 2) / 2 -
      norm_integral_eq_of_measurable_lem y ^ 2 ≤ D.matrixLinearDef_38.matrixDef_630 (toF (coreArithmeticDef_198 (convexMeasureDef_462 • u))) y (IsLogCardNeZeroPred MatrixLinearNs540 T) := hnc
  have hG : 2 * k * artinGaloisDef_1034 n b j convexMeasureDef_462 A₀ t - coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      norm_integral_eq_of_measurable_lem ((E₁.h w.W.mass).convex_measure_eq_lem_120 ((0 : L), (1 : L))) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((0 : L), (1 : L))) ^ 2 := h_eq_hyp_1620
  refine ⟨y, hyI, h_step_hyp_37684, ?_⟩
  linarith only [hG, hA, h_le_hyp_15308, h_step_hyp_59776, h_le_hyp_9770]

end AnalyticZeroFree.Field.Quantitative
