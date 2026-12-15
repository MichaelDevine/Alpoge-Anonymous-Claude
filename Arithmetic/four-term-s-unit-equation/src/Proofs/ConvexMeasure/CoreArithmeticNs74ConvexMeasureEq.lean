module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart9
import Proofs.CoreArithmetic.CoreArithmeticNs74CoreArithmeticZmod
import Proofs.CoreArithmetic.CoreArithmeticNs74CoreArithmetic2112
import Proofs.ConvexMeasure.MatrixLinearNs1650ZmodExistsMeasurable
import Proofs.ConvexMeasure.ConvexMeasureNs1282IntegralLe56
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLe
import Proofs.ConvexMeasure.ConvexMeasureNs878ZmodNe10
import all Proofs.ConvexMeasure.MatrixLinearNs370FConvexMeasureNs1340

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {η l η' l' : ℝ} {j : ℕ} [W.IsDense]
  {G G' : ConvexMeasureNs1340 W j} {O : ConvexMeasureNs1798 D η l G} {O' : ConvexMeasureNs1798 D η' l' G'}

private theorem convex_measure_eq_lem_1976 (O : ConvexMeasureNs1798 D η l G) (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • convexMeasureDef_394 G E := by
  convert (O.convex_measure_prop_lem_18 h hG).smul h hG c using 1
  · simp
  · funext μ
    simp

private theorem convex_measure_le_lem_36 (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (sub : coreArithmeticDef_804 η' l' ⊆ coreArithmeticDef_804 η l) {μ : ℝ} (hμ : 1 ≤ μ) :
    IsSuppAbsLePred η' l' μ ≤ (PolynomialRingsNs1156 η' l' • convexMeasureDef_566 η l) μ := by
  by_cases mem : μ ∈ coreArithmeticDef_804 η l
  · have low : IsSuppAbsLePred η' l' μ ≤ PolynomialRingsNs1156 η' l' := Real.toNNReal_mono ((min_le_left _ _).trans (by linarith))
    simpa [convexMeasureDef_566, mem] using low
  · exact (not_lt.1 fun pos => mem (sub ((h'.convex_measure_le_lem_36 μ).2.1 pos))).trans zero_le

omit [Fact p.Prime] in
private theorem convex_measure_exists_lem_422 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : l.toNNReal ≤ PolynomialRingsNs1156 η l :=
  Real.toNNReal_le_toNNReal (by rw [polynomial_rings_prop_lem_12]; nlinarith [h.val_fld_3528, h.sqrtNormIntegralDef])

variable (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (hG : CoreArithmeticNs3170 D η l j G) (hG' : CoreArithmeticNs3170 D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem convex_measure_prop_lem_20 (O : ConvexMeasureNs1798 D η l G) {q' : ConvexMeasureNs1340 W (j + 1)} (hq' : O'.Lift (PolynomialRingsNs1156 η' l') (IsSuppAbsLePred η' l') q') :
    ∃ q, O.Lift (PolynomialRingsNs1156 η' l') (IsSuppAbsLePred η' l') q ∧ Le q' q := by
  have hf := convex_measure_eq_lem_1976 O h hG l'.toNNReal
  have hf' := convex_measure_eq_lem_1976 O' h' hG' l'.toNNReal
  have hy := fun c => (O.matrix_linear_le_lem_282 h hG c).convex_measure_eq_lem_1910
  have hy' := fun c => (O'.matrix_linear_le_lem_282 h' hG' c).convex_measure_eq_lem_1910
  obtain ⟨q, hq, complex_analytic_ne_zero_lem_6⟩ := zmod_exists_of_measurable_lem_4 O h hG h' MeasurableSet.univ (Set.subset_univ _) hf
  have val_le_lem_24 : Le (convexMeasureDef_394 G') (convexMeasureDef_394 G) := convex_measure_eq_lem_7424 hG'.convex_measure_eq_lem_1910.eqv (hG'.abs_eq_lem_1510 h') hG.convex_measure_eq_lem_1910.eqv le
  have convex_measure_prop_lem_922 : Le (G'.up (j + 1)) (G.up (j + 1)) := ConvexMeasureNs1282.core_arithmetic_le_lem_6642 j.le_succ le
  have eqv := core_arithmetic_eq_lem_13364 hf.convex_measure_eq_lem_1910.eqv (hy l'.toNNReal).eqv
  refine ⟨q, hq, core_arithmetic_prop_lem_304 (s := (6 : ZMod p)) hq'.convex_measure_eq_lem_1910 (hy' (PolynomialRingsNs1156 η' l')) hq.convex_measure_eq_lem_1910.eqv (hy (PolynomialRingsNs1156 η' l')) ?_⟩
  exact matrix_linear_eq_zero_lem_1060 (θ := matrixLinearDef_20 η' l') (C := zmodDef_28 p) (s := (6 : ZMod p)) (core_arithmetic_eq_lem_13364 hf'.convex_measure_eq_lem_1910.eqv (hy' l'.toNNReal).eqv) eqv
    (fun E E' hE => hf'.convex_measure_eq_of_zmod_lem_328 h' hG' hE.computable_eq_lem_10 _ hE.mvpoly_poly_val_le_lem _ (fun v _ => (eqv v).polynomial_rings_exists_lem hE.snd) _)
    (fun E => core_arithmetic_eq_lem_1066 hq'.convex_measure_eq_lem_1910 (hy' _) _) (fun E => core_arithmetic_eq_lem_1066 hq.convex_measure_eq_lem_1910 (hy _) _)
    (fun E hE => ConvexMeasureNs1282.zmod_eq_of_measurable_lem_6 h' hG' hq' MeasurableSet.univ (Set.subset_univ _) hf' hE) (fun E hE => complex_analytic_ne_zero_lem_6 _ _ hE)
    (core_arithmetic_prop_lem_2324 hf'.convex_measure_eq_lem_1910 (hy' _) hf.convex_measure_eq_lem_1910.eqv (hy _).eqv (val_le_lem_24.smul _) (convex_measure_prop_lem_922.smul _))

theorem convex_measure_prop_lem_1456 (sub : coreArithmeticDef_804 η' l' ⊆ coreArithmeticDef_804 η l) {G₁ val_fld_2232 q q' : ConvexMeasureNs1340 W (j + 1)} (hG₁ : CoreArithmeticNs3170 D η l (j + 1) G₁)
    (step : IsConvexMeasureExistsPred66 D η l G G₁ q) (abs_le_lem_2412 : IsConvexMeasureExistsPred66 D η' l' G' val_fld_2232 q') : Le val_fld_2232 G₁ := by
  obtain ⟨O, lift, -⟩ := step
  obtain ⟨O', -, hq', sum_ne_zero_of_abs_lem⟩ := abs_le_lem_2412
  obtain ⟨q'', hq'', le₁⟩ := convex_measure_prop_lem_20 h h' hG hG' le O hq'
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := lift.smul h hG (PolynomialRingsNs1156 η' l')
  have le₂ : Le q' fun E => PolynomialRingsNs1156 η' l' • G₁ E := le₁.trans hq'.convex_measure_eq_lem_1910.eqv hq''.convex_measure_eq_lem_1910 matrix_linear_mem_of_mvpoly_poly_lem_134.convex_measure_eq_lem_1910.eqv
    (hq''.mono h hG matrix_linear_mem_of_mvpoly_poly_lem_134 (mul_one _).ge fun μ hμ => convex_measure_le_lem_36 h' sub hμ.1)
  have h_step_hyp_32924 : ∀ ρ : ℝ≥0, 1 ≤ ρ → Le (exp_le_of_measurable_lem W l'.toNNReal fun E => ρ • q' E) fun E => l'.toNNReal • G₁ E :=
    fun ρ hρ => by
      have top : ∀ E, MatrixLinearNs1134 E → exp_le_of_measurable_lem W l'.toNNReal (fun E => (ρ * PolynomialRingsNs1156 η' l') • G₁ E) E = l'.toNNReal • G₁ E :=
        fun E hE => hG₁.convex_measure_eq_of_zmod_lem_534 h ((convex_measure_exists_lem_422 h').trans (le_mul_of_one_le_left' hρ)) hE
      have convex_measure_eq_lem_1910 := core_arithmetic_eq_lem_6528 hG₁.convex_measure_eq_lem_1910 (ρ * PolynomialRingsNs1156 η' l')
      refine core_arithmetic_eq_lem_2206 (core_arithmetic_prop_lem_446 (core_arithmetic_eq_lem_6528 hq'.convex_measure_eq_lem_1910 ρ) convex_measure_eq_lem_1910 _ (O'.convex_measure_eq_lem_3408 h' hG' hq' hρ).convex_measure_eq_lem_1910
        ⟨convex_measure_eq_lem_2622 convex_measure_eq_lem_1910.eqv _, fun E hE => top E hE ▸ (hG₁.convex_measure_eq_lem_1910.coreArithmeticDef_824 E hE).smul _⟩ ?_) top
      simpa only [mul_smul] using le₂.smul ρ
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  refine core_arithmetic_eq_lem_6978 (Real.toNNReal_pos.2 (by linarith [h'.sqrtNormIntegralDef] : 0 < l')).ne'
    (core_arithmetic_prop_of_tendsto_lem (fun n => h_step_hyp_32924 _ (one_le n)) fun E hE => ?_)
  have lim : Tendsto (fun n : ℕ => l' ^ 2 / ((n + 1 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l' ^ 2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le (sum_ne_zero_of_abs_lem _ (one_le n) E hE)) ?_)
  simpa using lim.sqrt

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
