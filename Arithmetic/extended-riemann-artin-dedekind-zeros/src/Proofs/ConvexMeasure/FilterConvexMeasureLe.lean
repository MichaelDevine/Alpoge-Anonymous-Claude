module

public import Proofs.CoreArithmetic.CoreArithmeticNs2460CoreArithmeticEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2460MatrixLinearEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2460ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2460SqrtLeLog
public import Proofs.ConvexMeasure.FilterExpSumZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs194ConvexMeasure146
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_le_of_log_inj_lem_8 (hH : IsExpGaloisExistsPred) (hR : IsPrimeCardExistsPred2) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : CoreArithmeticNs3364) (g' : CoreArithmeticNs2422), 4 * IsMatrixLinearNePred4 * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n → ConvexMeasureNs1330 c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, ConvexMeasureNs1216 ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, IsMatrixLinearNePred4 * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) →
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.absDef_114 j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) →
    ∀ J : ∀ i, w.ConvexMeasureNs1206 sc' (2 ^ k i) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
    ∀ δ₀ : ℝ, Le (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : MatrixLinearNs1586 κ m => (J α.2).toArtinGaloisNs814.toConvexMeasureNs1988))
        (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R) δ₀ →
      Le (fun (A : MatrixLinearNs1586 κ m → ZMod (2 ^ sc'.n)) (x : MatrixLinearNs2330 𝓔 N) =>
          fun α => A α + ((convexMeasureDef_790 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
        (ConvexMeasureNs1988.coreArithmeticDef_2316 (5 * m : ℝ≥0)) (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R) (δ₀ + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) := by
  obtain ⟨CoreArithmeticNs3552, matrix_linear_le_lem_368, hTop⟩ := exp_sum_zmod_le_lem hH hR
  refine ⟨CoreArithmeticNs3552 + 10, matrix_linear_le_lem_368 + 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N h_step_hyp_62912 ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 R hR1 h_le_hyp_668 sc' g' hn' h_exp_le_hyp_114 hω hT' hG hβ
    he1 matrix_linear_eq_lem_6442 k h_eq_hyp_7536 h_step_hyp_19672 h_le_hyp_14672 matrix_linear_eq_lem_14132 h_step_hyp_58398 h_eq_hyp_7156 J δ₀ hle
  obtain ⟨⟨-, -⟩, -, -, h_step_hyp_55652, -⟩ := h_exp_le_hyp_114.exp_eventually_lem_18
  obtain ⟨h_le_hyp_264, -, -⟩ := h_exp_le_hyp_114.polynomial_rings_exists_lem_300
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc'.T := sc'.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) h_le_hyp_13692
  have h_le_hyp_2972 : 1 ≤ g'.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_le_hyp_5008 : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_card_lt_hyp : ConvexMeasureNs326 matrix_linear_le_lem_368 sc' g' := ConvexMeasureNs326.mono (by omega) h_exp_le_hyp_114.exp_eventually_lem_18
  have hrp : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have val_fld_2864 : (0 : ℝ) ≤ sc'.T := le_trans (by norm_num) val_fld_5822
  have h_le_hyp_15008 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864 _
  have h_log_le_hyp_1096 : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by
    rw [hT']; exact h_step_hyp_19672 i
  have htop : ∀ i, ∀ B : towerBound → ZMod (2 ^ k i), MatrixLinearNs1134 B →
      dist (absDef_484 (fun o => ((B o).val : ZMod (2 ^ sc'.n)))
          ((J i).Y B ⊞₂ (sc'.T ^ 2).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (B o).val / 2 ^ sc'.n))
        (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => ((B o).val : ZMod (2 ^ sc'.n))) ^ 2 ≤ CoreArithmeticNs3552 * sc'.n / sc'.T := by
    intro i B hB
    have hY : sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (matrix_linear_le_lem_368 * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := by
      have hmono : (g'.β * sc'.T) ^ (matrix_linear_le_lem_368 * (sc'.n + 1)) ≤ (g'.β * sc'.T) ^ ((matrix_linear_le_lem_368 + 3000) * (sc'.n + 1)) :=
        pow_le_pow_right₀ h_le_hyp_5008 (Nat.mul_le_mul_right (sc'.n + 1) (by omega : matrix_linear_le_lem_368 ≤ matrix_linear_le_lem_368 + 3000))
      rcases le_total (sc'.Y ^ sc'.n) 0 with hy | hy
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hy (by positivity)) (by positivity)
      · exact le_trans (mul_le_mul_of_nonneg_left hmono hy) (h_step_hyp_58398 i)
    have matrix_linear_eq_lem_5150 : (2 : ℝ) ^ k i ≤ Real.exp sc'.T := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ k i)]
      exact Real.exp_le_exp.2 (by linarith only [h_log_le_hyp_1096 i, hrp, h_le_hyp_15008])
    have h1 := hTop w sc' g' h_card_lt_hyp (by rw [hT']; exact he1) (by rw [hT']; exact matrix_linear_eq_lem_6442) (k i) (matrix_linear_eq_lem_14132 i) hY matrix_linear_eq_lem_5150
    rw [h_eq_hyp_7156] at h1
    exact h1 (J i) B hB
  clear hTop
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
    simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
  have hν : (sc'.n : ℝ) * Real.log 2 ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    have h0 : (sc'.n : ℝ) ≤ k 0 := by exact_mod_cast matrix_linear_eq_lem_14132 0
    calc (sc'.n : ℝ) * Real.log 2 ≤ k 0 * Real.log 2 :=
          mul_le_mul_of_nonneg_right h0 (Real.log_nonneg (by norm_num))
      _ = Real.log ((2 : ℝ) ^ k 0) := (Real.log_pow _ _).symm
      _ ≤ _ := h_log_le_hyp_1096 0
  have h_log_hyp_64 : ∀ α : MatrixLinearNs1586 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    push_cast; exact h_log_le_hyp_1096 α.2
  have h_log_le_hyp_76 : ∀ α : MatrixLinearNs1586 κ m, 0 ≤ Real.log ((2 ^ k α.2 : ℕ) : ℝ) := fun α =>
    Real.log_nonneg (by push_cast; exact one_le_pow₀ (by norm_num))
  obtain ⟨hσ, h_le_hyp_8702, hτ1, hnum⟩ := CoreArithmeticNs2460.sqrt_le_of_log_lem (T := sc'.T) (Θ := Θ) (θ := ((5 * m : ℝ≥0) : ℝ))
    (I := (Fintype.card (MatrixLinearNs1586 κ m) : ℝ)) (R := max IsMatrixLinearNePred4 0) (P := (2 : ℝ) ^ sc'.n)
    (S := ∑ α : MatrixLinearNs1586 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ)) (ν := (sc'.n : ℝ)) (C := (CoreArithmeticNs3552 : ℝ))
    h_le_hyp_264 hS.core_arithmetic_le_lem_686
    (by rw [hT']; exact le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) hS.prop_fld_538)
    (by positivity) (by push_cast; linarith only [h_le_hyp_6188])
    (by positivity)
    (by
      rw [hcard]
      have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hS.val_fld_5624 (by linarith only [h_le_hyp_6188]) (by positivity) (by linarith only [h_le_hyp_10286])
      nlinarith only [h1, h_le_hyp_10286])
    (le_max_right _ _)
    (by rcases le_total IsMatrixLinearNePred4 0 with h | h
        · rw [max_eq_right h]; simp
        · rw [max_eq_left h, hT']; exact hn')
    (by positivity)
    (Finset.sum_nonneg fun α _ => h_log_le_hyp_76 α)
    (by
      calc ∑ α : MatrixLinearNs1586 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ ∑ _α : MatrixLinearNs1586 κ m, sc'.T ^ (1 / 1000 : ℝ) :=
            Finset.sum_le_sum fun α _ => by linarith only [h_log_hyp_64 α, h_le_hyp_15008]
        _ = _ := by simp)
    (by positivity) hν (by positivity)
    (by have := hS.core_arithmetic_le_lem_4586; push_cast at this; linarith only [this])
  have h1 := PolynomialRingsNs52.convex_measure_eq_lem_4032 hle (CoreArithmeticNs2460.coreArithmeticDef_2298 (κ := κ) matrix_linear_eq_lem_14132)
  have hM := PolynomialRingsNs52.convex_measure_prop_lem_1650 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs2460.coreArithmeticDef_2298 (κ := κ) matrix_linear_eq_lem_14132))
    (PolynomialRingsNs52.convex_measure_prop_lem_350 (5 * m : ℝ≥0) (ConvexMeasureNs1482.card_eq_of_log_lem_6 (sc := sc') h_exp_le_hyp_114.polynomial_rings_exists_lem_300 (by rwa [hT'] at hσ ⊢)
      (Q := fun α : MatrixLinearNs1586 κ m => 2 ^ k α.2) (fun α => by linarith only [h_log_hyp_64 α, h_le_hyp_15008]) (fun α => J α.2) le_rfl))
  have h2 := PolynomialRingsNs52.convex_measure_prop_of_bij_card_lem_4 h1 (CoreArithmeticNs2460.core_arithmetic_eq_of_bij_lem_6 𝓔 N) h_le_hyp_8702 hτ1
    (by
      first
      | exact CoreArithmeticNs2460.card_ne_of_abs_lem (κ := κ) (N := N) matrix_linear_eq_lem_14132 (𝓔 := 𝓔) h_abs_hyp_42
      | (convert CoreArithmeticNs2460.card_ne_of_abs_lem (κ := κ) (N := N) matrix_linear_eq_lem_14132 (𝓔 := 𝓔) h_abs_hyp_42 using 4 <;> rfl)
      | (convert CoreArithmeticNs2460.card_ne_of_abs_lem (κ := κ) (N := N) matrix_linear_eq_lem_14132 (𝓔 := 𝓔) h_abs_hyp_42 using 2 <;> simp)) hM
  have h3 := PolynomialRingsNs52.core_arithmetic_le_lem_86 h2 (PolynomialRingsNs52.ConvexMeasureNs194.convex_measure_prop_of_bij_lem_2 (w := w) (CoreArithmeticNs2460.core_arithmetic_eq_of_bij_lem_6 𝓔 N)
    ((5 * m : ℝ≥0) * (sc'.T ^ 2).toNNReal) Prod.snd (fun _ _ => rfl))
  have h4 := PolynomialRingsNs52.convex_measure_prop_of_bij_lem_10 (h_step_hyp_41042 := fun (A : MatrixLinearNs1586 κ m → ZMod (2 ^ sc'.n)) (x : MatrixLinearNs2330 𝓔 N) =>
      fun α => A α + ((convexMeasureDef_790 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
    (fun x => (Equiv.addRight fun α => ((convexMeasureDef_790 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n))).bijective)
    (fun _ _ => rfl) h3
  have h5 := PolynomialRingsNs52.convex_measure_prop_lem_472 h4 (CoreArithmeticNs2460.convex_measure_prop_of_zmod_lem_6 matrix_linear_eq_lem_14132 J (5 * m : ℝ≥0) htop)
  have hz : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.add (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R) PolynomialRingsNs52.mvpoly_poly_eq_lem_20) (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R) 0 := by
    intro X hX
    simp [PolynomialRingsNs52.add, ConvexMeasureNs1988.convexMeasureDef_800, PolynomialRingsNs52.mvpoly_poly_eq_lem_20]
  have core_arithmetic_eq_lem_23628 := PolynomialRingsNs52.convex_measure_prop_lem_1752 h5 hz
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 core_arithmetic_eq_lem_23628 ?_
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 10 ≤ Θ ^ (CoreArithmeticNs3552 + 10) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  have h_step_hyp_26376 : 0 ≤ sc.T ^ (-(1 / 81 : ℝ)) := Real.rpow_nonneg (by rw [← hT']; exact val_fld_2864) _
  rw [hT'] at hnum
  simp only [ConvexMeasureNs1482.tendstoDef]
  rw [hT']
  linarith only [hnum, mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 h_step_hyp_26376]

end ArtinDedekindLSeries.Filter
