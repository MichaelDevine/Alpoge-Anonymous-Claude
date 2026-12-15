module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeSumExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SqrtZmodLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444 AnalyticZeroFree.ConvexMeasureNs1850

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (PolynomialRingsNs2078 : WittSubspaceNs1120 D)


theorem card_nonempty_of_log_lem (hw : IsConvexMeasureIffPred8) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : MeasurableStruct6 t lam e S k i₀ n om) {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8))
    {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) :
    Nonempty (ZmodStruct12 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e k om N' (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) δ) := by
  classical
  have matrix_linear_exists_lem_1318 : 0 < t := h.convex_measure_le_lem_750
  have hpos : ∀ μ ∈ matrix_linear_eq_lem_80 p, 0 < μ := fun μ hμ => one_pos.trans (convex_measure_le_lem_700 hw hμ).1
  have h_log_le_hyp_966 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hng : (i₀ : ℝ) + 3 ≤ n := by
    have h1 := h.prop_fld_2204
    have h2 : 0 < 1 / (2 * e) := by have := h.polynomial_rings_lt_lem_40; positivity
    linarith
  have hi₀ : i₀ ≤ n := by exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith [(Nat.cast_nonneg i₀ : (0 : ℝ) ≤ i₀)] : (1 : ℝ) ≤ n)
  set tt : ℝ≥0 := t.toNNReal with h_step_hyp_53348
  have h_ne_hyp_304 : (tt : ℝ) = t := Real.coe_toNNReal t matrix_linear_exists_lem_1318.le
  obtain ⟨hpS, h_mem_hyp_2486, h_step_hyp_58126, h_step_hyp_23250⟩ := convex_measure_prop_lem_1036 h
  obtain ⟨-, -, h_mem_hyp_1054, -⟩ := convex_measure_prop_lem_820 h
  obtain ⟨h_le_hyp_12828, h_eq_hyp_922⟩ := convex_measure_prop_lem_68 h
  obtain ⟨h_lt_hyp_154, prop_fld_2202, h_step_hyp_32656, haN⟩ := ConvexMeasureNs444.convex_measure_prop_lem_196 h
  have hom : ConvexMeasureNs1910 n om := mono_card_abs_le_lem h.convex_measure_eq_lem_2594 hi₀
  obtain ⟨MatrixLinearNs2072, hBc⟩ := h_mem_hyp_1054.2.1
  obtain ⟨IsAbsLtPred38, h_eq_hyp_7758⟩ := hpS.2.1
  have h_step_hyp_49858 : ∀ μ, (ConvexMeasureNs444.rho t μ : ℝ) ≤ t := fun μ => by
    simp only [ConvexMeasureNs444.rho, Real.coe_toNNReal']; exact max_le (min_le_right _ _) matrix_linear_exists_lem_1318.le
  have h_le_hyp_4170 : ∀ μ, ConvexMeasureNs444.rho t μ ≤ tt := fun μ => Real.toNNReal_le_toNNReal (min_le_right _ _)
  have h_mem_hyp_266 : ∀ μ ∈ matrix_linear_eq_lem_80 p, (ConvexMeasureNs444.rho t μ : ℝ) ≤ μ := fun μ hμ => by
    simp only [ConvexMeasureNs444.rho, Real.coe_toNNReal']; exact max_le (min_le_left _ _) (hpos μ hμ).le
  have h_measurable_hyp_52 : Measurable (ConvexMeasureNs444.rho t) := (measurable_id.min measurable_const).real_toNNReal
  have matrix_linear_ne_zero_lem_686 : ∀ μ, 0 < μ → t * ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ = min μ t := fun μ hμ => by
    simp only [ConvexMeasureNs2138.polynomial_rings_exists_lem_10, coreArithmeticDef_1354, max_eq_left hμ.le]
    rw [mul_min_of_nonneg _ _ matrix_linear_exists_lem_1318.le, mul_one, mul_div_cancel₀ _ matrix_linear_exists_lem_1318.ne', min_comm]
  have h_le_hyp_2918 : ∀ μ, 0 ≤ ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ := fun μ => by
    simp only [ConvexMeasureNs2138.polynomial_rings_exists_lem_10, coreArithmeticDef_1354]; exact le_min zero_le_one (div_nonneg (le_max_right _ _) matrix_linear_exists_lem_1318.le)
  have hτ1 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ((pS t lam e om n m μ - convexMeasureDef_518 t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hp, hq, -⟩ := convex_measure_lt_lem_294 h (hpos μ hμ) m
    have h1 := CoreArithmeticNs2462.norm_le_of_poly_log_height_lem (convex_measure_prop_lem_416 h (hpos μ hμ)) m
    have h2 := h_le_hyp_2918 μ
    have h3 : pS t lam e om n m μ ≤ convexMeasureDef_518 t lam e om n m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast; rw [hp, hq]; unfold CoreArithmeticNs2462.p; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have h_le_hyp_1236 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, convexMeasureDef_518 t lam e om n m μ ≤ pS t lam e om n m μ :=
    fun m μ hμ => (abs_lt_lem_508 h m (hpos μ hμ)).1.1
  have matrix_linear_le_of_abs_lem_16 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, convexMeasureDef_338 e om m μ ≤ convexMeasureDef_218 t lam e om m μ :=
    fun m μ hμ => (abs_lt_lem_508 h m (hpos μ hμ)).2.2.2.1
  have hb1 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ((convexMeasureDef_218 t lam e om m μ - convexMeasureDef_338 e om m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hX, hY⟩ := convex_measure_eq_lem_2414 t lam e om m μ
    obtain ⟨h1, h2⟩ := CoreArithmeticNs2462.core_arithmetic_le_lem_316 (convex_measure_prop_lem_416 h (hpos μ hμ)) m
    have h3 : convexMeasureDef_218 t lam e om m μ ≤ convexMeasureDef_338 e om m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast
      simp only [convexMeasureDef_218, convexMeasureDef_338]; rw [hX, hY]; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have h_sum_hyp_8 : ∀ R : ℝ, R ≤ n * (t * 1 * Real.log p) →
      4 * n * (N'.card : ℝ)⁻¹ * R + δ ≤ t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) := by
    intro R hR
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have h1 : (n : ℝ) * R ≤ t * M ^ 2 := by
      calc (n : ℝ) * R ≤ n * (n * (t * 1 * Real.log p)) := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)
        _ = t * (n * (n * Real.log p)) := by ring
        _ ≤ t * (M * M) := mul_le_mul_of_nonneg_left
            (mul_le_mul hn hnp (mul_nonneg (Nat.cast_nonneg n) h_log_le_hyp_966) (by linarith)) matrix_linear_exists_lem_1318.le
        _ = t * M ^ 2 := by ring
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h2 : 1 ≤ t * M ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    nlinarith [mul_nonneg hc (by linarith : (0 : ℝ) ≤ t * M ^ 2), mul_le_mul_of_nonneg_right h2 hδ.le]
  have h_step_hyp_26934 : ∀ g : ℝ, g ≤ n * (1 * 1 * Real.log p) →
      (N'.card : ℝ)⁻¹ * √(2 * g) + δ ≤ 10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ) := by
    intro g hg
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h1 : √(2 * g) ≤ 10 * M ^ 2 := by
      calc √(2 * g) ≤ √((10 * M ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 10 * M ^ 2 := Real.sqrt_sq (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_right hM2 hδ.le]
  have h_mem_hyp_3232 : matrixMatrixDef_4 p n (pS t lam e om n - convexMeasureDef_518 t lam e om n) (pS t lam e om n - convexMeasureDef_518 t lam e om n) ≤
      n * (1 * 1 * Real.log p) := log_sum_le_lem_132 zero_le_one zero_le_one hτ1 hτ1
  have hgb : matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om - convexMeasureDef_338 e om) (convexMeasureDef_218 t lam e om - convexMeasureDef_338 e om) ≤
      n * (1 * 1 * Real.log p) := log_sum_le_lem_132 zero_le_one zero_le_one hb1 hb1
  let h_step_hyp_2680 : ℕ → ℝ → ℝ≥0 := fun m μ =>
    if convexMeasureDef_518 t lam e om n m μ < pS t lam e om n m μ then tt * (convexMeasureDef_882 t lam e om n m μ - convexMeasureDef_290 t lam e om n m μ) else 0
  have h_lt_hyp_2268 : ∀ m μ, convexMeasureDef_518 t lam e om n m μ < pS t lam e om n m μ → m < n := by
    intro m μ hlt
    by_contra hm
    rw [hpS.2.2.2 m (not_lt.1 hm)] at hlt
    exact (not_lt_zero hlt)
  have h_step_hyp_29196 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, (h_step_hyp_2680 m μ : ℝ) ≤ min μ t := by
    intro m μ hμ
    have hμ0 := hpos μ hμ
    by_cases hlt : convexMeasureDef_518 t lam e om n m μ < pS t lam e om n m μ
    · have hm := h_lt_hyp_2268 m μ hlt
      obtain ⟨hp, hq, hx, -⟩ := convex_measure_lt_lem_294 h hμ0 m
      obtain ⟨h_step_hyp_25112, h_step_hyp_27558, -⟩ := hx hm
      have hxy := (abs_lt_lem_508 h m hμ0).2.1.1
      have hτ : 0 < CoreArithmeticNs2462.tau_2 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) m := by
        have : (convexMeasureDef_518 t lam e om n m μ : ℝ) < pS t lam e om n m μ := by exact_mod_cast hlt
        rw [hp, hq] at this; unfold CoreArithmeticNs2462.p at this; linarith
      obtain ⟨-, hd⟩ := CoreArithmeticNs2462.core_arithmetic_le_lem_318 (convex_measure_prop_lem_416 h hμ0) m hm hτ
      have zmodDef_48 : (h_step_hyp_2680 m μ : ℝ) = t * ((convexMeasureDef_882 t lam e om n m μ : ℝ) - convexMeasureDef_290 t lam e om n m μ) := by
        simp only [h_step_hyp_2680, hlt, ↓reduceIte]; push_cast [NNReal.coe_sub hxy, h_ne_hyp_304]; ring
      rw [zmodDef_48, ← matrix_linear_ne_zero_lem_686 μ hμ0, h_step_hyp_25112, h_step_hyp_27558]
      unfold CoreArithmeticNs2462.d at hd
      exact mul_le_mul_of_nonneg_left hd matrix_linear_exists_lem_1318.le
    · simp only [h_step_hyp_2680, hlt, ↓reduceIte, NNReal.coe_zero]; exact le_min hμ0.le matrix_linear_exists_lem_1318.le
  have h_measurable_hyp_120 : ∀ m, Measurable (h_step_hyp_2680 m) := fun m =>
    Measurable.ite (measurableSet_lt (h_mem_hyp_2486.1 m) (hpS.1 m))
      (measurable_const.mul ((h_step_hyp_58126.1 m).sub (h_step_hyp_23250.1 m))) measurable_const
  let core_arithmetic_eq_lem_8390 : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • coreArithmeticDef_1432 t lam e om n else tt • convexMeasureDef_882 t lam e om n
  let linearRecurrenceDef_38 : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • absDef_26 t lam e om n else tt • convexMeasureDef_290 t lam e om n
  let h_step_hyp_31470 : Bool → ℕ → ℝ → ℝ≥0 := fun j m => bif j then ConvexMeasureNs444.rho t else h_step_hyp_2680 m
  have h_lt_hyp_2074 : ∀ j m, ∀ μ ∈ matrix_linear_eq_lem_80 p, convexMeasureDef_518 t lam e om n m μ < pS t lam e om n m μ →
      linearRecurrenceDef_38 j m μ + h_step_hyp_31470 j m μ ≤ core_arithmetic_eq_lem_8390 j m μ := by
    intro j m μ hμ hlt
    have hμ0 := hpos μ hμ
    have hm := h_lt_hyp_2268 m μ hlt
    cases j
    · show tt * convexMeasureDef_290 t lam e om n m μ + h_step_hyp_2680 m μ ≤ tt * convexMeasureDef_882 t lam e om n m μ
      have hxy := (abs_lt_lem_508 h m hμ0).2.1.1
      simp only [h_step_hyp_2680, hlt, ↓reduceIte]
      rw [← mul_add, add_tsub_cancel_of_le hxy]
    · show tt * absDef_26 t lam e om n m μ + ConvexMeasureNs444.rho t μ ≤ tt * coreArithmeticDef_1432 t lam e om n m μ
      obtain ⟨-, -, hx, ha⟩ := convex_measure_lt_lem_294 h hμ0 m
      have hc := (hx hm).2.2.2.2
      have haS := ha hm.le
      have hτ := CoreArithmeticNs2462.norm_le_of_poly_log_height_lem (convex_measure_prop_lem_416 h hμ0) m
      have h_step_hyp_54410 : coreArithmeticDef_1432 t lam e om n m μ = polynomial_rings_mem_lem_360 t lam e om n m μ := by simp [coreArithmeticDef_1432, hm]
      have hr : (ConvexMeasureNs444.rho t μ : ℝ) = min μ t := by
        simp only [ConvexMeasureNs444.rho, Real.coe_toNNReal']; exact max_eq_left (le_min hμ0.le matrix_linear_exists_lem_1318.le)
      rw [← NNReal.coe_le_coe]; push_cast
      rw [h_step_hyp_54410, h_ne_hyp_304, hc, haS, hr, ← matrix_linear_ne_zero_lem_686 μ hμ0]
      have := mul_le_mul_of_nonneg_left hτ matrix_linear_exists_lem_1318.le
      simp only [CoreArithmeticNs2462.a', CoreArithmeticNs2462.c', CoreArithmeticNs2462.p]
      nlinarith
  have h_step_hyp_56792 : ∀ j, (∃ t0 : ℝ≥0, ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, h_step_hyp_31470 j m μ ≤ t0 ∧ t0 ≤ core_arithmetic_eq_lem_8390 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, linearRecurrenceDef_38 j m μ ≤ core_arithmetic_eq_lem_8390 j m μ ∧ core_arithmetic_eq_lem_8390 j (m + 1) μ ≤ linearRecurrenceDef_38 j m μ := by
    intro j
    cases j
    · right
      intro m μ hμ
      have hi := (abs_lt_lem_508 h m (hpos μ hμ)).2.1
      exact ⟨mul_le_mul_of_nonneg_left hi.1 (by positivity), mul_le_mul_of_nonneg_left hi.2 (by positivity)⟩
    · left
      refine ⟨tt, fun m μ hμ => ⟨h_le_hyp_4170 μ, ?_⟩⟩
      show tt ≤ tt * coreArithmeticDef_1432 t lam e om n (n - 1) μ
      have hμ0 := hpos μ hμ
      have hlt : n - 1 < n := by omega
      obtain ⟨hp, hq, -, ha⟩ := convex_measure_lt_lem_294 h hμ0 (n - 1)
      have polynomial_rings_eq_lem_1442 := (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 (convex_measure_prop_lem_416 h hμ0) (n - 1)).1
      have h1 : 1 ≤ coreArithmeticDef_1432 t lam e om n (n - 1) μ := by
        have h_step_hyp_54410 : coreArithmeticDef_1432 t lam e om n (n - 1) μ = polynomial_rings_mem_lem_360 t lam e om n (n - 1) μ := by simp [coreArithmeticDef_1432, hlt]
        rw [h_step_hyp_54410, ← NNReal.coe_le_coe, ha hlt.le]
        simp only [CoreArithmeticNs2462.a', ConvexMeasureNs2138.coeff_eq_lem_8, NNReal.coe_one]
        have := (om (n - 1) μ).2
        linarith
      exact le_mul_of_one_le_right (by positivity) h1
  obtain ⟨η₁, h_supp_eq_hyp_34, h_step_hyp_26996, h_step_hyp_56344, h_step_hyp_53698, hpos₁, h_step_hyp_51386, h_step_hyp_39170, h_nat_deg_hyp_24⟩ :=
    convex_measure_prop_of_measurable_card_lem_24 PolynomialRingsNs2078 hw hN' (A := pS t lam e om n) (C := convexMeasureDef_518 t lam e om n) hpS h_mem_hyp_2486
      (fun m μ hμ => (abs_lt_lem_508 h m (hpos μ hμ)).1) hE hδ core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 h_step_hyp_31470
      (fun j => by cases j; exacts [sqrt_zmod_le_lem h_step_hyp_58126 tt, sqrt_zmod_le_lem haN tt])
      (fun j => by cases j; exacts [sqrt_zmod_le_lem h_step_hyp_23250 tt, sqrt_zmod_le_lem h_mem_hyp_1054 tt])
      (fun j m => by
        cases j
        exacts [⟨h_measurable_hyp_120 m, fun μ hμ => (h_step_hyp_29196 m μ hμ).trans (min_le_left _ _)⟩, ⟨h_measurable_hyp_52, h_mem_hyp_266⟩])
      h_lt_hyp_2074 h_step_hyp_56792
  have h_step_hyp_10532 : ∀ (_ : Unit) m, ∀ μ ∈ matrix_linear_eq_lem_80 p, convexMeasureDef_338 e om m μ < convexMeasureDef_218 t lam e om m μ →
      expDef_34 t om m μ + ConvexMeasureNs444.rho t μ ≤ IsConvexMeasureLtPred10 t om n m μ := by
    intro _ m μ _ hlt
    have hm : m < n := by
      by_contra hm
      rw [show convexMeasureDef_218 t lam e om m = 0 from h_le_hyp_12828.2.2.2 m (not_lt.1 hm)] at hlt
      exact not_lt_zero hlt
    calc expDef_34 t om m μ + ConvexMeasureNs444.rho t μ ≤ tt * om m μ + tt := add_le_add le_rfl (h_le_hyp_4170 μ)
      _ = IsConvexMeasureLtPred10 t om n m μ := by simp [IsConvexMeasureLtPred10, hm, mul_add, tt]
  obtain ⟨η₂, h_eq_hyp_6878, h_step_hyp_4214, h_step_hyp_27494, h_step_hyp_1448, hpos₂, h_step_hyp_31342, h_step_hyp_12078, h_step_hyp_31756⟩ :=
    convex_measure_prop_of_measurable_card_lem_24 PolynomialRingsNs2078 hw hN' (A := convexMeasureDef_218 t lam e om) (C := convexMeasureDef_338 e om) (J := Unit) h_le_hyp_12828 h_eq_hyp_922
      (fun m μ hμ => (abs_lt_lem_508 h m (hpos μ hμ)).2.2.2) hE hδ
      (fun _ => IsConvexMeasureLtPred10 t om n) (fun _ => expDef_34 t om) (fun _ _ => ConvexMeasureNs444.rho t)
      (fun _ => h_lt_hyp_154) (fun _ => prop_fld_2202) (fun _ _ => ⟨h_measurable_hyp_52, h_mem_hyp_266⟩) h_step_hyp_10532
      (fun _ => Or.inl ⟨tt, fun m μ _ => ⟨h_le_hyp_4170 μ, by
        show tt ≤ IsConvexMeasureLtPred10 t om n (n - 1) μ
        rw [show IsConvexMeasureLtPred10 t om n (n - 1) μ = tt * (om (n - 1) μ + 1) from by simp [IsConvexMeasureLtPred10, (by omega : n - 1 < n), tt]]
        exact le_mul_of_one_le_right (by positivity) le_add_self⟩⟩)
  refine ⟨⟨⟨η₁, h_supp_eq_hyp_34, h_step_hyp_26996, fun s => (h_step_hyp_56344 s).trans (h_step_hyp_26934 _ h_mem_hyp_3232), h_step_hyp_53698, hpos₁, h_step_hyp_51386, h_step_hyp_39170⟩,
    ⟨η₂, h_eq_hyp_6878, h_step_hyp_4214, fun s => (h_step_hyp_27494 s).trans (h_step_hyp_26934 _ hgb), h_step_hyp_1448, hpos₂, h_step_hyp_31342, h_step_hyp_12078⟩, ?_, ?_, ?_⟩⟩
  · intro s hs L L' hF
    have h_finrank_le_hyp_46 := convex_measure_prop_of_zmod_lem_156 hE hF
    have key := h_nat_deg_hyp_24 {s} (Finset.disjoint_singleton_left.2 hs) (fun _ => true) (fun _ => L) (fun _ => L')
      (fun v core_arithmetic_eq_lem_15176 => by rw [Finset.mem_singleton.1 core_arithmetic_eq_lem_15176]; exact hF)
    simp only [Finset.map_singleton, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at key
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : matrixMatrixDef_4 p n (core_arithmetic_eq_lem_8390 true + linearRecurrenceDef_38 true) (convexMeasureDef_518 t lam e om n) =
          t * matrixMatrixDef_4 p n (fun i μ => coreArithmeticDef_1432 t lam e om n i μ + absDef_26 t lam e om n i μ) (convexMeasureDef_518 t lam e om n) := by
        have := convex_measure_eq_lem_6114 (p := p) n tt (coreArithmeticDef_1432 t lam e om n) (absDef_26 t lam e om n) (convexMeasureDef_518 t lam e om n)
        rw [h_ne_hyp_304] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 true m + h_step_hyp_31470 true m))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (pS t lam e om n m - convexMeasureDef_518 t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (absDef_26 t lam e om n m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n m)) +
            ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ConvexMeasureNs444.rho t)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n m)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have := convex_measure_eq_of_measurable_lem_102 (p := p) (f := tt • absDef_26 t lam e om n m) (g := ConvexMeasureNs444.rho t)
          (h := convexMeasureDef_174 t lam e om n m) ((h_mem_hyp_1054.1 m).const_smul tt) h_measurable_hyp_52 ((hpS.1 m).sub (h_mem_hyp_2486.1 m))
          ⟨tt * MatrixLinearNs2072, fun μ => mul_le_mul_of_nonneg_left (hBc m μ) (by positivity)⟩ ⟨tt, h_le_hyp_4170⟩
          ⟨IsAbsLtPred38, fun μ => tsub_le_self.trans (h_eq_hyp_7758 m μ)⟩
        rw [convex_measure_eq_lem_6090, h_ne_hyp_304] at this; exact this
      have matrix_linear_eq_lem_9940 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (h_step_hyp_31470 true m))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (pS t lam e om n m - convexMeasureDef_518 t lam e om n m)) =
          ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ConvexMeasureNs444.rho t)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n m)) := rfl
      have matrix_linear_eq_lem_662 : ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((pS t lam e om n m μ : ℝ) - convexMeasureDef_518 t lam e om n m μ) * μ ∂zmodDef_38 p =
          ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p convexMeasureDef_60) :=
        Finset.sum_congr rfl fun m _ => (integral_eq_lem_298 hw (h_le_hyp_1236 m)).symm
      have matrix_linear_eq_lem_8308 := ConvexMeasureNs444.sum_mem_lem_708 (p := p) hw h
      have hR := log_sum_le_lem_132 (p := p) (n := n) (f := fun _ => ConvexMeasureNs444.rho t) (g := convexMeasureDef_174 t lam e om n)
        matrix_linear_exists_lem_1318.le zero_le_one (fun _ μ _ => h_step_hyp_49858 μ) hτ1
      have := h_sum_hyp_8 _ hR
      rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
      unfold ConvexMeasureNs444.mvpolyPolyCoeffDef_50
      linarith
    · congr 1; funext v
      show primeZmodDef_20 PolynomialRingsNs2078 n (tt • coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (tt • absDef_26 t lam e om n) L' =
        tt • (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L')
      rw [artin_galois_mem_lem_746 PolynomialRingsNs2078 haN tt (zmod_eq_lem_80 h_finrank_le_hyp_46), artin_galois_mem_lem_746 PolynomialRingsNs2078 h_mem_hyp_1054 tt (zmod_mem_lem_36 h_finrank_le_hyp_46), convex_measure_eq_lem_5054]
  · intro N hN hcard L L' hF
    have key := h_nat_deg_hyp_24 N hN (fun _ => false) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : matrixMatrixDef_4 p n (core_arithmetic_eq_lem_8390 false + linearRecurrenceDef_38 false) (convexMeasureDef_518 t lam e om n) =
          t * matrixMatrixDef_4 p n (fun i μ => convexMeasureDef_882 t lam e om n i μ + convexMeasureDef_290 t lam e om n i μ) (convexMeasureDef_518 t lam e om n) := by
        have := convex_measure_eq_lem_6114 (p := p) n tt (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) (convexMeasureDef_518 t lam e om n)
        rw [h_ne_hyp_304] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 false m + h_step_hyp_31470 false m))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (pS t lam e om n m - convexMeasureDef_518 t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_882 t lam e om n m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show t * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_882 t lam e om n m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n m)) =
          primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (tt • convexMeasureDef_882 t lam e om n m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n m)) by rw [convex_measure_eq_lem_6090, h_ne_hyp_304]]
        refine convex_measure_eq_lem_3534 fun μ hμ => ?_
        show (tt * convexMeasureDef_290 t lam e om n m μ + h_step_hyp_2680 m μ) * (pS t lam e om n m μ - convexMeasureDef_518 t lam e om n m μ) =
          (tt * convexMeasureDef_882 t lam e om n m μ) * (pS t lam e om n m μ - convexMeasureDef_518 t lam e om n m μ)
        by_cases hlt : convexMeasureDef_518 t lam e om n m μ < pS t lam e om n m μ
        · have hxy := (abs_lt_lem_508 h m (hpos μ hμ)).2.1.1
          simp only [h_step_hyp_2680, hlt, ↓reduceIte]
          rw [← mul_add, add_tsub_cancel_of_le hxy]
        · rw [tsub_eq_zero_of_le (not_lt.1 hlt), mul_zero, mul_zero]
      have matrix_linear_eq_lem_9940 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (h_step_hyp_31470 false m))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (pS t lam e om n m - convexMeasureDef_518 t lam e om n m)) =
          ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (h_step_hyp_2680 m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n m)) := rfl
      have matrix_linear_eq_lem_662 : ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((pS t lam e om n m μ : ℝ) - convexMeasureDef_518 t lam e om n m μ) * μ ∂zmodDef_38 p =
          ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p convexMeasureDef_60) :=
        Finset.sum_congr rfl fun m _ => (integral_eq_lem_298 hw (h_le_hyp_1236 m)).symm
      have matrix_linear_eq_lem_8308 := ConvexMeasureNs444.sum_mem_lem_1588 (p := p) hw h
      have hR := log_sum_le_lem_132 (p := p) (n := n) (f := h_step_hyp_2680) (g := convexMeasureDef_174 t lam e om n) matrix_linear_exists_lem_1318.le zero_le_one
        (fun m μ hμ => (h_step_hyp_29196 m μ hμ).trans (min_le_right _ _)) hτ1
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left (h_sum_hyp_8 _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.log_abs_sum_mem_lem_4]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
      linarith
    · refine witt_subspace_eq_of_supp_lem_14 fun v core_arithmetic_eq_lem_15176 => ?_
      have h_finrank_le_hyp_46 := convex_measure_prop_of_zmod_lem_156 hE (hF v core_arithmetic_eq_lem_15176)
      simp only [ConvexMeasureFrameNs.zmod_mem_lem_34]
      show primeZmodDef_20 PolynomialRingsNs2078 n (tt • convexMeasureDef_882 t lam e om n) (L v) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (tt • convexMeasureDef_290 t lam e om n) (L' v) =
        tt • (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (L v) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_290 t lam e om n) (L' v))
      rw [artin_galois_mem_lem_746 PolynomialRingsNs2078 h_step_hyp_58126 tt (zmod_eq_lem_80 h_finrank_le_hyp_46), artin_galois_mem_lem_746 PolynomialRingsNs2078 h_step_hyp_23250 tt (zmod_mem_lem_36 h_finrank_le_hyp_46), convex_measure_eq_lem_5054]
  · intro N hN hcard L L' hF
    have key := h_step_hyp_31756 N hN (fun _ => ()) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : matrixMatrixDef_4 p n (IsConvexMeasureLtPred10 t om n + expDef_34 t om) (convexMeasureDef_338 e om) =
          matrixMatrixDef_4 p n (fun i μ => IsConvexMeasureLtPred10 t om n i μ + expDef_34 t om i μ) (convexMeasureDef_338 e om) := rfl
      have e2 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (expDef_34 t om m + ConvexMeasureNs444.rho t))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_218 t lam e om m - convexMeasureDef_338 e om m)) =
          ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => expDef_34 t om i μ + ConvexMeasureNs444.rho t μ))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => convexMeasureDef_218 t lam e om i μ - convexMeasureDef_338 e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have matrix_linear_eq_lem_9940 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ConvexMeasureNs444.rho t))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_218 t lam e om m - convexMeasureDef_338 e om m)) =
          ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ConvexMeasureNs444.rho t))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => convexMeasureDef_218 t lam e om i μ - convexMeasureDef_338 e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have matrix_linear_eq_lem_662 : ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((convexMeasureDef_218 t lam e om m μ : ℝ) - convexMeasureDef_338 e om m μ) * μ ∂zmodDef_38 p =
          ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => convexMeasureDef_218 t lam e om i μ - convexMeasureDef_338 e om i μ))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p convexMeasureDef_60) :=
        Finset.sum_congr rfl fun m _ => (integral_eq_lem_298 hw (matrix_linear_le_of_abs_lem_16 m)).symm
      have matrix_linear_eq_lem_8308 := ConvexMeasureNs444.sum_le_lem_4 (p := p) hw h
      have hR := log_sum_le_lem_132 (p := p) (n := n) (f := fun _ => ConvexMeasureNs444.rho t)
        (g := fun i μ => convexMeasureDef_218 t lam e om i μ - convexMeasureDef_338 e om i μ) matrix_linear_exists_lem_1318.le zero_le_one (fun _ μ _ => h_step_hyp_49858 μ) hb1
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left (h_sum_hyp_8 _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.log_abs_sum_mem_lem_4]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
      linarith
    · refine witt_subspace_eq_of_supp_lem_14 fun v core_arithmetic_eq_lem_15176 => ?_
      have h_finrank_le_hyp_46 := convex_measure_prop_of_zmod_lem_156 hE (hF v core_arithmetic_eq_lem_15176)
      simp only [ConvexMeasureFrameNs.zmod_mem_lem_34]
      have hA : IsConvexMeasureLtPred10 t om n = tt • wittSubspaceDef_610 om n := by
        funext i μ
        simp only [IsConvexMeasureLtPred10, wittSubspaceDef_610, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp [tt]
      show primeZmodDef_20 PolynomialRingsNs2078 n (IsConvexMeasureLtPred10 t om n) (L v) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (expDef_34 t om) (L' v) =
        tt • (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L v) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om (L' v))
      rw [hA, show expDef_34 t om = tt • om from rfl, artin_galois_mem_lem_746 PolynomialRingsNs2078 h_step_hyp_32656 tt (zmod_eq_lem_80 h_finrank_le_hyp_46),
        artin_galois_mem_lem_746 PolynomialRingsNs2078 hom tt (zmod_mem_lem_36 h_finrank_le_hyp_46), convex_measure_eq_lem_5054]

end AnalyticZeroFree
