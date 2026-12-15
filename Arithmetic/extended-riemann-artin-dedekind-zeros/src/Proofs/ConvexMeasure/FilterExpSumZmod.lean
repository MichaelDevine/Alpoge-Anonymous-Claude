module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart4
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsLeZmodPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1220ArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs640Sum386
public import Proofs.CoreArithmetic.CoreArithmeticNs2484Split

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem exp_sum_zmod_le_lem (hH : IsExpGaloisExistsPred) (hR : IsPrimeCardExistsPred2) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    ConvexMeasureNs326 c sc g → 2 * (1 - 3 / sc.T) ≤ Real.exp (g.K * g.η) →
    Real.exp (g.K * g.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : ℕ, sc.n ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ (2 : ℝ) ^ k →
      (2 : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.ConvexMeasureNs1206 sc (2 ^ k)
        (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n fun μ => ∑ i ∈ Finset.range g.K, (g.absDef_114 i).indicator 1 μ))
      (B : towerBound → ZMod (2 ^ k)), MatrixLinearNs1134 B →
      dist (absDef_484 (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (J.Y B ⊞₂ (sc.T ^ 2).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (B o).val / 2 ^ sc.n))
        (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ C * sc.n / sc.T := by
  obtain ⟨cF, hF⟩ := AnalyticZeroFree.artinGaloisDef_14 hH hR
  refine ⟨400, max cF 6, ?_⟩
  intro w sc g h_card_lt_hyp h3 h1 k hk polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42 J B hB
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_step_hyp_13584 : ConvexMeasureNs326 6 sc g := ConvexMeasureNs326.mono (le_max_right _ _) h_card_lt_hyp
  have h_step_hyp_58594 : ConvexMeasureNs326 cF sc g := ConvexMeasureNs326.mono (le_max_left _ _) h_card_lt_hyp
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_exp_le_hyp_48 : sc.e ≤ (sc.T ^ 6)⁻¹ := h_step_hyp_13584.1.1
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  set W := w.A.toConvexMeasureNs210 with hW
  let q₀ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h_step_hyp_60864 : ((q₀ : ℕ) : ℝ) = 2 := by show ((2 : ℕ) : ℝ) = 2; norm_num
  have h_le_hyp_15356 : sc.T ^ 6 ≤ g.β := h_step_hyp_13584.2.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := by
    have h_eq_hyp_8490 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have h_mem_hyp_2608 : 0 ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
  have h_step_hyp_58468 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k := by
    rw [h_step_hyp_60864]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552
      (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg h_mem_hyp_2608 _)) polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_sum_hyp_174 := ConvexMeasureNs640.convex_measure_eq_lem_1006 g sc.n
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = ((ConvexMeasureNs640.convexMeasureDef_294 g sc.n).trunc (ConvexMeasureNs640.convexMeasureDef_294 g sc.n).n).convex_measure_eq_lem_2594 →
      ∀ J' : w.ConvexMeasureNs1206 sc ((q₀ : ℕ) ^ k) a,
        tensorLiouvilleDef_126 (J'.Y B) (IsMvpolyPolyIdealEqZeroPred12 W fun o => (B o).val / (q₀ : ℕ) ^ sc.n) ≤ 1 / sc.T := by
    intro a ha J'
    subst ha
    exact hF w sc g h_step_hyp_58594 q₀ (by rw [h_step_hyp_60864]; linarith) g.K (ConvexMeasureNs640.convexMeasureDef_294 g sc.n)
      (ConvexMeasureNs640.convex_measure_le_lem_94 g sc.n) (by rw [h_step_hyp_60864]; exact h1) k sc.n (ConvexMeasureNs640.convex_measure_le_lem_94 g sc.n) hk
      h_step_hyp_58468 (by rw [h_step_hyp_60864]; exact mvpoly_poly_ideal_exists_lem_42) J' B hB
  have h_step_hyp_22042 : tensorLiouvilleDef_126 (J.Y B) (IsMvpolyPolyIdealEqZeroPred12 W fun o => (B o).val / 2 ^ sc.n) ≤ 1 / sc.T :=
    key (ConvexMeasureNs640.sumDef_386 g sc.n) h_sum_hyp_174.symm J
  have hu := CoreArithmeticNs2484.convex_measure_eq_lem_2132 hk hB
  have h_le_hyp_15198 := CoreArithmeticNs2484.convex_measure_le_of_log_zmod_lem_8 W hk B
  have hF0 := AnalyticZeroFree.zmod_eq_lem_976 W hk B
  have hρ : 0 < (sc.T ^ 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
  have h_eq_hyp_6910 := CoreArithmeticNs1220.core_arithmetic_le_lem_6766 (W := W) hu (J.Y B) hρ
  rw [h_le_hyp_15198, Real.coe_toNNReal _ (by positivity)] at h_eq_hyp_6910
  rw [hF0]
  refine h_eq_hyp_6910.trans ?_
  rw [← hF0]
  have hA := (convex_measure_iff_lem_102.1 hu).1
  have h_log_height_hyp_28 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 = sc.n * Real.log 2 := by
    rw [convex_measure_eq_lem_5852 hA.1, hA.H, ZMod.card, Nat.cast_pow, Real.log_pow]
    push_cast; ring
  have hg2 := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w J hB
  have hip := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem_4 w J hB
  have e1 := ConvexMeasureNs640.convex_measure_eq_lem_2724 g sc.n
  have e2 := ConvexMeasureNs640.integral_mem_lem_8 g sc.n
  erw [e1] at hg2
  erw [e2] at hip
  set M := (g.K : ℝ) * g.η with hM
  have prop_fld_1538 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le
  have h_step_hyp_33158 : M ≤ Real.log 2 := by
    have h2 : Real.exp M ≤ 2 := le_trans h1 (by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith)
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos _) h2
  have h_step_hyp_7346 : Real.log 2 - 6 / sc.T ≤ M := by
    have hx0 : 0 < 1 - 3 / sc.T := by
      have : 3 / sc.T ≤ 3 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_le_hyp_13692
      linarith
    have hl := Real.log_le_log (by positivity) h3
    rw [Real.log_exp, Real.log_mul (by norm_num) hx0.ne'] at hl
    have hb := Real.one_sub_inv_le_log_of_pos hx0
    have hinv : (1 - 3 / sc.T)⁻¹ = sc.T / (sc.T - 3) := by
      field_simp
    have hq : sc.T / (sc.T - 3) - 1 ≤ 6 / sc.T := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) val_fld_2864]
      nlinarith
    rw [hinv] at hb
    linarith
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  set u := 1 / sc.T with hu'
  have hu0 : 0 ≤ u := by positivity
  have hE : sc.e * sc.T ≤ u := by
    have val_fld_1694 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
    have core_arithmetic_eq_lem_23628 : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h_exp_le_hyp_48 (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    rw [hu', le_div_iff₀ val_fld_2864]
    nlinarith
  have h_eq_hyp_2426 : u ≤ sc.n * u := le_mul_of_one_le_left hu0 hn1
  have schemes_curves_mem_lem_272 : (sc.n : ℝ) * (Real.log 2 - M) ≤ sc.n * (6 * u) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h_step_hyp_25458 : 6 / sc.T = 6 * u := by rw [hu']; ring
    linarith [h_step_hyp_7346, h_step_hyp_25458]
  set g2 := norm_integral_eq_of_measurable_lem (J.Y B) ^ 2 with h_step_hyp_52200
  have h_le_hyp_1472 : g2 ≤ sc.n * M + 100 * (sc.e * sc.T) := by linarith [(abs_le.1 hg2).2]
  have h_eq_hyp_4632 : sc.n * M - 100 * (sc.e * sc.T) ≤ tensorLiouvilleDef_126 (J.Y B) (IsMvpolyPolyIdealEqZeroPred12 W B) := by linarith [(abs_le.1 hip).1]
  have h_le_hyp_5922 : 0 ≤ g2 := by positivity
  have h_le_hyp_2952 : g2 ≤ sc.n + 1 := by
    have : (sc.n : ℝ) * M ≤ sc.n := mul_le_of_le_one_right (by positivity) (h_step_hyp_33158.trans h_log_eq_hyp_6)
    have : 100 * (sc.e * sc.T) ≤ 1 := by
      have : u ≤ 1 / 100 := by rw [hu']; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_le_hyp_13692
      linarith
    linarith
  have log_height_le_lem_26 : g2 / sc.T ^ 2 ≤ sc.n * u + u := by
    rw [show (sc.n : ℝ) * u + u = (sc.n + 1) / sc.T by rw [hu']; ring, div_le_div_iff₀ (by positivity) val_fld_2864]
    have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    calc g2 * sc.T ≤ (sc.n + 1) * sc.T := mul_le_mul_of_nonneg_right h_le_hyp_2952 val_fld_2864.le
      _ ≤ (sc.n + 1) * sc.T ^ 2 := mul_le_mul_of_nonneg_left h_step_hyp_26376 (by positivity)
  rw [h_log_height_hyp_28]
  have hgoal : ((400 : ℕ) : ℝ) * sc.n / sc.T = 400 * (sc.n * u) := by rw [hu']; push_cast; ring
  rw [hgoal]
  linarith [h_step_hyp_22042, log_height_le_lem_26, h_le_hyp_1472, h_eq_hyp_4632, schemes_curves_mem_lem_272, hE, h_eq_hyp_2426]

end ArtinDedekindLSeries.Filter
