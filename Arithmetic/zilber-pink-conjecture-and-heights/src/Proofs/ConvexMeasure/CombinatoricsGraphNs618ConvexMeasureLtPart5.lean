module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PolynomialRingsExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs228
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2218
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart9

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs444
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 ConvexMeasureNs2138 Cone ConvexMeasureNs648

def IsConvexMeasureLtPred10 (t : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then t.toNNReal * (om i μ + 1) else 0

def expDef_34 (t : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => t.toNNReal * om i μ

def wittSubspaceDef_610 (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then om i μ + 1 else 0

def coreArithmeticDef_1432 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then polynomial_rings_mem_lem_360 t lam e om n i μ else 0

def rho (t : ℝ) : ℝ → ℝ≥0 := fun μ => (min μ t).toNNReal

def convexMeasureDef_60 : ℝ → ℝ≥0 := fun μ => μ.toNNReal

def convexMeasureDef_218 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t lam) e om

def convexMeasureDef_338 (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := AnalyticZeroFree.convexMeasureDef_146 e om

def convexMeasureDef_174 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => pS t lam e om n i μ - convexMeasureDef_518 t lam e om n i μ

def primeDef_172 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => lam.toNNReal * (convexMeasureDef_174 t lam e om n i μ + convexMeasureDef_218 t lam e om i μ - convexMeasureDef_338 e om i μ)

def mvpolyPolyCoeffDef_50 (p : ℕ) [Fact p.Prime] (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  matrixMatrixDef_4 p n (fun i μ => a i μ + c i μ) (convexMeasureDef_518 t lam e om n) +
    ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n i))

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
private lemma prime_eq_lem_216 (hw : IsConvexMeasureIffPred8) : ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p convexMeasureDef_60 μ : ℝ)) := convex_measure_eq_lem_2656 hw

omit [Fact p.Prime] in
private lemma convex_measure_lt_lem_394 (t : ℝ) : ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (rho t) μ : ℝ)) := (ConvexMeasureNs1604.rho t).mvpoly_poly_le_lem_86

private lemma convex_measure_lt_lem_276 (h : MeasurableStruct6 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) : (rho t μ : ℝ) = min μ t :=
  Real.coe_toNNReal _ (le_min hμ.le h.convex_measure_le_lem_750.le)

private lemma convex_measure_lt_lem_80 {μ : ℝ} (hμ : 0 < μ) : (convexMeasureDef_60 μ : ℝ) = μ := Real.coe_toNNReal _ hμ.le

private lemma convex_measure_eq_lem_1066 (h : MeasurableStruct6 t lam e S k i₀ n om) {i : ℕ} (hi : i < n) (μ : ℝ) :
    (IsConvexMeasureLtPred10 t om n i μ : ℝ) = t * (ConvexMeasureNs2138.coeff_eq_lem_8 om μ i + 1) := by
  simp only [IsConvexMeasureLtPred10, hi, ite_true, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ h.convex_measure_le_lem_750.le]
  rfl

private lemma convex_measure_eq_lem_3136 (h : MeasurableStruct6 t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (expDef_34 t om i μ : ℝ) = t * ConvexMeasureNs2138.coeff_eq_lem_8 om μ i := by
  simp only [expDef_34, NNReal.coe_mul, Real.coe_toNNReal _ h.convex_measure_le_lem_750.le]
  rfl

private lemma convex_measure_eq_lem_2432 {i : ℕ} (hi : i < n) (μ : ℝ) :
    (wittSubspaceDef_610 om n i μ : ℝ) = ConvexMeasureNs2138.coeff_eq_lem_8 om μ i + 1 := by
  simp only [wittSubspaceDef_610, hi, ite_true, NNReal.coe_add, NNReal.coe_one]
  rfl

private lemma convex_measure_eq_lem_4090 (h : MeasurableStruct6 t lam e S k i₀ n om) {i : ℕ} (hi : i < n) {μ : ℝ} (hμ : 0 < μ) :
    (coreArithmeticDef_1432 t lam e om n i μ : ℝ) =
      CoreArithmeticNs2462.a' e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) n i := by
  simp only [coreArithmeticDef_1432, hi, ite_true]
  exact (ConvexMeasureNs2138.convex_measure_lt_lem_294 h hμ i).2.2.2 hi.le

private lemma convex_measure_eq_lem_4262 (i : ℕ) (μ : ℝ) :
    (convexMeasureDef_218 t lam e om i μ : ℝ) = CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i :=
  (ConvexMeasureNs2138.convex_measure_eq_lem_2414 t lam e om i μ).1

private lemma convex_measure_le_lem_3326 (i : ℕ) (μ : ℝ) : (convexMeasureDef_338 e om i μ : ℝ) = CoreArithmeticNs2462.coreArithmeticDef_1234 e (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i :=
  (ConvexMeasureNs2138.convex_measure_eq_lem_2414 1 1 e om i μ).2

private lemma convex_measure_le_lem_3590 (h : MeasurableStruct6 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    convexMeasureDef_338 e om i μ ≤ convexMeasureDef_218 t lam e om i μ := by
  rw [← NNReal.coe_le_coe, convex_measure_eq_lem_4262, convex_measure_le_lem_3326]
  exact (CoreArithmeticNs2462.core_arithmetic_le_lem_1596 (ConvexMeasureNs2138.convex_measure_prop_lem_416 h hμ) i).1

private lemma convex_measure_eq_lem_4562 (h : MeasurableStruct6 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ((convexMeasureDef_218 t lam e om i μ - convexMeasureDef_338 e om i μ : ℝ≥0) : ℝ) =
      CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i - CoreArithmeticNs2462.coreArithmeticDef_1234 e (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i := by
  rw [NNReal.coe_sub (convex_measure_le_lem_3590 h i hμ), convex_measure_eq_lem_4262, convex_measure_le_lem_3326]

private lemma convex_measure_eq_lem_172 (h : MeasurableStruct6 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (convexMeasureDef_174 t lam e om n i μ : ℝ) = CoreArithmeticNs2462.tau_2 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i := by
  obtain ⟨hp, hq, -⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h hμ i
  have hle := (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 (ConvexMeasureNs2138.convex_measure_prop_lem_416 h hμ) i).2.1
  unfold convexMeasureDef_174
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe, hp, hq]; exact hle), hp, hq]
  unfold CoreArithmeticNs2462.p
  ring

private lemma convex_measure_eq_lem_2574 (h : MeasurableStruct6 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (primeDef_172 t lam e om n i μ : ℝ) = lam * (CoreArithmeticNs2462.tau_2 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i +
      CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i - CoreArithmeticNs2462.coreArithmeticDef_1234 e (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i) := by
  unfold primeDef_172
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (tendsto_eventually_lem_46 h).le,
    NNReal.coe_sub ((convex_measure_le_lem_3590 h i hμ).trans le_add_self), NNReal.coe_add, convex_measure_eq_lem_172 h i hμ, convex_measure_eq_lem_4262, convex_measure_le_lem_3326]

theorem convex_measure_prop_lem_196 (h : MeasurableStruct6 t lam e S k i₀ n om) :
    ConvexMeasureNs1910 n (IsConvexMeasureLtPred10 t om n) ∧ ConvexMeasureNs1910 n (expDef_34 t om) ∧ ConvexMeasureNs1910 n (wittSubspaceDef_610 om n) ∧ ConvexMeasureNs1910 n (coreArithmeticDef_1432 t lam e om n) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := h.convex_measure_eq_lem_2594
  have core_arithmetic_prop_lem_2620 := core_arithmetic_le_lem_3740 h
  obtain ⟨-, -, -, ⟨h_measurable_hyp_14, ⟨core_arithmetic_mem_lem_582, hBA⟩, hAa, -⟩⟩ := ConvexMeasureNs2138.convex_measure_prop_lem_820 h
  refine ⟨⟨fun m => ?_, ⟨t.toNNReal * (B + 1), fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨t.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨B + 1, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨core_arithmetic_mem_lem_582, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩⟩
  · have := hm m; unfold IsConvexMeasureLtPred10; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [IsConvexMeasureLtPred10]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [IsConvexMeasureLtPred10]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [IsConvexMeasureLtPred10, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := hm m; unfold expDef_34; fun_prop
  · have := hB m μ; dsimp only [expDef_34]; gcongr
  · have := ha m μ; dsimp only [expDef_34]; gcongr
  · funext μ; simp [expDef_34, hz m (core_arithmetic_prop_lem_2620.trans hnm)]
  · have := hm m; unfold wittSubspaceDef_610; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [wittSubspaceDef_610]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [wittSubspaceDef_610]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [wittSubspaceDef_610, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := h_measurable_hyp_14 m; unfold coreArithmeticDef_1432; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [coreArithmeticDef_1432]; split_ifs <;> first | exact bot_le | exact hBA m μ
  · simp only [coreArithmeticDef_1432]; split_ifs <;> first | omega | exact bot_le | exact hAa m μ
  · funext μ; simp only [coreArithmeticDef_1432, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)

theorem sum_le_lem_4 (hw : IsConvexMeasureIffPred8) (h : MeasurableStruct6 t lam e S k i₀ n om) :
    (k : ℝ) * (matrixMatrixDef_4 p n (fun i μ => IsConvexMeasureLtPred10 t om n i μ + expDef_34 t om i μ) (convexMeasureDef_338 e om) +
        ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => expDef_34 t om i μ + rho t μ))
          (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => convexMeasureDef_218 t lam e om i μ - convexMeasureDef_338 e om i μ))) -
      ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => convexMeasureDef_218 t lam e om i μ - convexMeasureDef_338 e om i μ)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p convexMeasureDef_60) -
      lam * CoreArithmeticNs2462.mvpolyPolyDef_720 e * (mass_2 p n (convexMeasureDef_218 t lam e om) + mass_2 p n (convexMeasureDef_338 e om)) =
    lam * (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om)) := by
  obtain ⟨hA, hC, -, -⟩ := convex_measure_prop_lem_196 h
  obtain ⟨hbx, hby⟩ : ConvexMeasureNs1910 n (convexMeasureDef_218 t lam e om) ∧ ConvexMeasureNs1910 n (convexMeasureDef_338 e om) := ConvexMeasureNs2138.convex_measure_prop_lem_68 h
  have mvpoly_poly_card_le_lem_66 := fun i => (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hbx i).mvpoly_poly_le_lem_86 (p := p)
  have h_eq_hyp_2898 := fun i => (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hby i).mvpoly_poly_le_lem_86 (p := p)
  have h_eq_hyp_3428 := fun i => ((ConvexMeasureNs1604.convex_measure_eq_lem_2594 hA i).add (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hC i)).mvpoly_poly_le_lem_86 (p := p)
  have h_step_hyp_25898 : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => expDef_34 t om i μ + rho t μ) μ : ℝ)) :=
    fun i => ((ConvexMeasureNs1604.convex_measure_eq_lem_2594 hC i).add (ConvexMeasureNs1604.rho t)).mvpoly_poly_le_lem_86
  have core_arithmetic_le_lem_3520 := fun i => ((ConvexMeasureNs1604.convex_measure_eq_lem_2594 hbx i).core_arithmetic_prop_lem_12 (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hby i)).mvpoly_poly_le_lem_86 (p := p)
  unfold matrixMatrixDef_4
  rw [sum_integral_mem_lem_24 h_eq_hyp_3428 h_eq_hyp_2898, sum_integral_mem_lem_24 h_step_hyp_25898 core_arithmetic_le_lem_3520, sum_integral_mem_lem_24 core_arithmetic_le_lem_3520 (fun _ => prime_eq_lem_216 hw), sum_mem_lem_2074 mvpoly_poly_card_le_lem_66, sum_mem_lem_2074 h_eq_hyp_2898,
    sum_integral_mem_lem_24 mvpoly_poly_card_le_lem_66 mvpoly_poly_card_le_lem_66, sum_integral_mem_lem_24 h_eq_hyp_2898 h_eq_hyp_2898, core_arithmetic_le_lem_6626 (sum_mem_lem_1202 h_eq_hyp_3428 h_eq_hyp_2898) (sum_mem_lem_1202 h_step_hyp_25898 core_arithmetic_le_lem_3520), core_arithmetic_le_lem_102 p (k : ℝ),
    core_arithmetic_le_lem_6626 (sum_mem_lem_1216 mvpoly_poly_card_le_lem_66) (sum_mem_lem_1216 h_eq_hyp_2898), core_arithmetic_le_lem_102 p (lam * CoreArithmeticNs2462.mvpolyPolyDef_720 e),
    schemes_curves_le_lem_80 (((sum_mem_lem_1202 h_eq_hyp_3428 h_eq_hyp_2898).add (sum_mem_lem_1202 h_step_hyp_25898 core_arithmetic_le_lem_3520)).sum_mem_lem_8 _) (sum_mem_lem_1202 core_arithmetic_le_lem_3520 (fun _ => prime_eq_lem_216 hw)),
    schemes_curves_le_lem_80 ((((sum_mem_lem_1202 h_eq_hyp_3428 h_eq_hyp_2898).add (sum_mem_lem_1202 h_step_hyp_25898 core_arithmetic_le_lem_3520)).sum_mem_lem_8 _).core_arithmetic_prop_lem_12 (sum_mem_lem_1202 core_arithmetic_le_lem_3520 (fun _ => prime_eq_lem_216 hw)))
      (((sum_mem_lem_1216 mvpoly_poly_card_le_lem_66).add (sum_mem_lem_1216 h_eq_hyp_2898)).sum_mem_lem_8 _),
    core_arithmetic_le_lem_6626 (sum_mem_lem_1202 mvpoly_poly_card_le_lem_66 mvpoly_poly_card_le_lem_66) (sum_mem_lem_1202 h_eq_hyp_2898 h_eq_hyp_2898), core_arithmetic_le_lem_102 p lam]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
  · have h0 := convex_measure_lt_lem_254 hw hμ
    have hs := CoreArithmeticNs2462.sum_mem_lem_1814 (ConvexMeasureNs2138.convex_measure_prop_lem_416 h h0)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hs
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← mul_zero lam, ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [NNReal.coe_add]
    rw [convex_measure_eq_lem_4562 h i h0, convex_measure_eq_lem_1066 h hi', convex_measure_eq_lem_3136 h, convex_measure_lt_lem_276 h h0, convex_measure_lt_lem_80 h0, convex_measure_eq_lem_4262, convex_measure_le_lem_3326]
    have artin_galois_exists_of_submodule_matrix_lem := convex_measure_eq_lem_2970 h h0
    have hph := convex_measure_eq_lem_7696 h h0
    have hl := h.log_abs_sum_mem_lem_4
    generalize CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i = X
    generalize CoreArithmeticNs2462.coreArithmeticDef_1234 e (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i = Y
    generalize ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ = A at artin_galois_exists_of_submodule_matrix_lem ⊢
    generalize ConvexMeasureNs2138.absDef_232 lam μ = F at hph ⊢
    generalize ConvexMeasureNs2138.coeff_eq_lem_8 om μ i = W
    generalize min μ t = m at artin_galois_exists_of_submodule_matrix_lem ⊢
    linear_combination (-((2 * W + 1) * Y + W * (X - Y) + A * (X - Y))) * hl - ((k : ℝ) * (X - Y)) * artin_galois_exists_of_submodule_matrix_lem +
      (X - Y) * hph
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]

theorem convex_measure_eq_lem_4730 (hw : IsConvexMeasureIffPred8) (h : MeasurableStruct6 t lam e S k i₀ n om) :
    mvpolyPolyCoeffDef_50 p t lam e om n (coreArithmeticDef_1432 t lam e om n) (absDef_26 t lam e om n) - mvpolyPolyCoeffDef_50 p t lam e om n (wittSubspaceDef_610 om n) om =
      matrixMatrixDef_4 p n (pS t lam e om n) (pS t lam e om n) + matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_518 t lam e om n) ∧
    matrixMatrixDef_4 p n (pS t lam e om n) (pS t lam e om n) = finrankSubmoduleLogDef p n (absDef_26 t lam e om n) om ∧
    matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_518 t lam e om n) = finrankSubmoduleLogDef p n (coreArithmeticDef_1432 t lam e om n) (wittSubspaceDef_610 om n) := by
  obtain ⟨hp, hq, -, -⟩ := ConvexMeasureNs2138.convex_measure_prop_lem_1036 h
  obtain ⟨-, -, hc, -⟩ := ConvexMeasureNs2138.convex_measure_prop_lem_820 h
  obtain ⟨-, -, hO, hA⟩ := convex_measure_prop_lem_196 h
  have hT : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n i) μ : ℝ)) := fun i =>
    (ConvexMeasureNs1604.core_arithmetic_prop_lem_12 (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hp i) (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hq i)).mvpoly_poly_le_lem_86
  have IsConvexMeasureLtPred50 := fun i => (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hp i).mvpoly_poly_le_lem_86 (p := p)
  have bQ := fun i => (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hq i).mvpoly_poly_le_lem_86 (p := p)
  have coreArithmeticDef_2754 := fun i => (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hc i).mvpoly_poly_le_lem_86 (p := p)
  have combinatoricsGraphDef_180 := fun i => (ConvexMeasureNs1604.convex_measure_eq_lem_2594 h.convex_measure_eq_lem_2594 i).mvpoly_poly_le_lem_86 (p := p)
  have mvpoly_poly_card_le_lem_30 := fun i => (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hA i).mvpoly_poly_le_lem_86 (p := p)
  have IsCoreArithmeticLePred324 := fun i => (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hO i).mvpoly_poly_le_lem_86 (p := p)
  have h_eq_hyp_3428 := fun i => ((ConvexMeasureNs1604.convex_measure_eq_lem_2594 hA i).add (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hc i)).mvpoly_poly_le_lem_86 (p := p)
  have h_eq_hyp_8864 := fun i => ((ConvexMeasureNs1604.convex_measure_eq_lem_2594 hO i).add (ConvexMeasureNs1604.convex_measure_eq_lem_2594 h.convex_measure_eq_lem_2594 i)).mvpoly_poly_le_lem_86 (p := p)
  refine ⟨?_, ?_, ?_⟩
  · unfold mvpolyPolyCoeffDef_50 matrixMatrixDef_4
    rw [sum_integral_mem_lem_24 h_eq_hyp_3428 bQ, sum_integral_mem_lem_24 coreArithmeticDef_2754 hT, sum_integral_mem_lem_24 h_eq_hyp_8864 bQ, sum_integral_mem_lem_24 combinatoricsGraphDef_180 hT, sum_integral_mem_lem_24 IsConvexMeasureLtPred50 IsConvexMeasureLtPred50, sum_integral_mem_lem_24 bQ bQ,
      core_arithmetic_le_lem_6626 (sum_mem_lem_1202 h_eq_hyp_3428 bQ) (sum_mem_lem_1202 coreArithmeticDef_2754 hT), core_arithmetic_le_lem_6626 (sum_mem_lem_1202 h_eq_hyp_8864 bQ) (sum_mem_lem_1202 combinatoricsGraphDef_180 hT), core_arithmetic_le_lem_6626 (sum_mem_lem_1202 IsConvexMeasureLtPred50 IsConvexMeasureLtPred50) (sum_mem_lem_1202 bQ bQ),
      schemes_curves_le_lem_80 ((sum_mem_lem_1202 h_eq_hyp_3428 bQ).add (sum_mem_lem_1202 coreArithmeticDef_2754 hT)) ((sum_mem_lem_1202 h_eq_hyp_8864 bQ).add (sum_mem_lem_1202 combinatoricsGraphDef_180 hT))]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
    · have h0 := convex_measure_lt_lem_254 hw hμ
      obtain ⟨hp', hq', hx, -⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, NNReal.coe_add]
      rw [convex_measure_eq_lem_4090 h hi' h0, hc', hq', hp', convex_measure_eq_lem_172 h i h0, convex_measure_eq_lem_2432 hi']
      unfold CoreArithmeticNs2462.a' CoreArithmeticNs2462.c' CoreArithmeticNs2462.p; rw [show ConvexMeasureNs2138.coeff_eq_lem_8 om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  · unfold matrixMatrixDef_4
    rw [sum_integral_mem_lem_24 IsConvexMeasureLtPred50 IsConvexMeasureLtPred50, sum_integral_mem_lem_16 coreArithmeticDef_2754 combinatoricsGraphDef_180]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
    · have h0 := convex_measure_lt_lem_254 hw hμ
      obtain ⟨hp', -, hx, -⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      rw [hc', hp']
      unfold CoreArithmeticNs2462.c'; rw [show ConvexMeasureNs2138.coeff_eq_lem_8 om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  · unfold matrixMatrixDef_4
    rw [sum_integral_mem_lem_24 bQ bQ, sum_integral_mem_lem_16 mvpoly_poly_card_le_lem_30 IsCoreArithmeticLePred324]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
    · have h0 := convex_measure_lt_lem_254 hw hμ
      obtain ⟨-, hq', -, -⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h h0 i
      simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      rw [convex_measure_eq_lem_4090 h hi' h0, hq', convex_measure_eq_lem_2432 hi']
      unfold CoreArithmeticNs2462.a'; ring
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]

theorem sum_mem_lem_708 (hw : IsConvexMeasureIffPred8) (h : MeasurableStruct6 t lam e S k i₀ n om) :
    ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (rho t)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n i)) =
      ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p convexMeasureDef_60) := by
  obtain ⟨hp, hq, -, -⟩ := ConvexMeasureNs2138.convex_measure_prop_lem_1036 h
  have hT : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n i) μ : ℝ)) := fun i =>
    (ConvexMeasureNs1604.core_arithmetic_prop_lem_12 (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hp i) (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hq i)).mvpoly_poly_le_lem_86
  rw [sum_integral_mem_lem_24 (fun _ => convex_measure_lt_lem_394 t) hT, sum_integral_mem_lem_24 hT (fun _ => prime_eq_lem_216 hw)]
  refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i _ => ?_)
  by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
  · have h0 := convex_measure_lt_lem_254 hw hμ
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    rw [convex_measure_lt_lem_276 h h0, convex_measure_lt_lem_80 h0, mul_comm]
    rcases (NNReal.coe_nonneg (convexMeasureDef_174 t lam e om n i μ)).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul, zero_mul]
    · have h2 := CoreArithmeticNs2462.norm_le_of_poly_log_height_lem (ConvexMeasureNs2138.convex_measure_prop_lem_416 h h0) i
      rw [convex_measure_eq_lem_172 h i h0] at h1
      have h3 := convex_measure_eq_lem_2970 h h0
      have ht := h.convex_measure_le_lem_750
      have h4 : min μ t < t := by rw [← h3]; nlinarith
      rw [min_eq_left ((min_lt_iff.1 h4).resolve_right (lt_irrefl t)).le]
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]

theorem sum_mem_lem_1588 (hw : IsConvexMeasureIffPred8) (h : MeasurableStruct6 t lam e S k i₀ n om) :
    (k : ℝ) * t * (matrixMatrixDef_4 p n (fun i μ => convexMeasureDef_882 t lam e om n i μ + convexMeasureDef_290 t lam e om n i μ) (convexMeasureDef_518 t lam e om n) +
        ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_882 t lam e om n i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n i))) -
      ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p convexMeasureDef_60) =
    lam * (matrixMatrixDef_4 p n (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ) (pS t lam e om n) +
      matrixMatrixDef_4 p n (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ) (convexMeasureDef_518 t lam e om n)) := by
  obtain ⟨hp, hq, hx, hy⟩ := ConvexMeasureNs2138.convex_measure_prop_lem_1036 h
  obtain ⟨hbx, hby⟩ : ConvexMeasureNs1910 n (convexMeasureDef_218 t lam e om) ∧ ConvexMeasureNs1910 n (convexMeasureDef_338 e om) := ConvexMeasureNs2138.convex_measure_prop_lem_68 h
  have hT : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n i) μ : ℝ)) := fun i =>
    (ConvexMeasureNs1604.core_arithmetic_prop_lem_12 (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hp i) (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hq i)).mvpoly_poly_le_lem_86
  have IsConvexMeasureLtPred50 := fun i => (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hp i).mvpoly_poly_le_lem_86 (p := p)
  have bQ := fun i => (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hq i).mvpoly_poly_le_lem_86 (p := p)
  have mvpoly_poly_eq_lem_126 := fun i => (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hx i).mvpoly_poly_le_lem_86 (p := p)
  have h_eq_hyp_1498 := fun i => ((ConvexMeasureNs1604.convex_measure_eq_lem_2594 hx i).add (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hy i)).mvpoly_poly_le_lem_86 (p := p)
  have h_eq_hyp_4044 := fun i => ((ConvexMeasureNs1604.convex_measure_eq_lem_2594 hp i).add (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hbx i)).mvpoly_poly_le_lem_86 (p := p)
  have h_eq_hyp_8256 := fun i => ((ConvexMeasureNs1604.convex_measure_eq_lem_2594 hq i).add (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hby i)).mvpoly_poly_le_lem_86 (p := p)
  unfold matrixMatrixDef_4
  rw [sum_integral_mem_lem_24 h_eq_hyp_1498 bQ, sum_integral_mem_lem_24 mvpoly_poly_eq_lem_126 hT, sum_integral_mem_lem_24 hT (fun _ => prime_eq_lem_216 hw), sum_integral_mem_lem_24 h_eq_hyp_4044 IsConvexMeasureLtPred50, sum_integral_mem_lem_24 h_eq_hyp_8256 bQ,
    core_arithmetic_le_lem_6626 (sum_mem_lem_1202 h_eq_hyp_1498 bQ) (sum_mem_lem_1202 mvpoly_poly_eq_lem_126 hT), core_arithmetic_le_lem_6626 (sum_mem_lem_1202 h_eq_hyp_4044 IsConvexMeasureLtPred50) (sum_mem_lem_1202 h_eq_hyp_8256 bQ), core_arithmetic_le_lem_102 p ((k : ℝ) * t), core_arithmetic_le_lem_102 p lam,
    schemes_curves_le_lem_80 (((sum_mem_lem_1202 h_eq_hyp_1498 bQ).add (sum_mem_lem_1202 mvpoly_poly_eq_lem_126 hT)).sum_mem_lem_8 _) (sum_mem_lem_1202 hT (fun _ => prime_eq_lem_216 hw))]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
  · have h0 := convex_measure_lt_lem_254 hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h h0 i
    obtain ⟨h_step_hyp_58126, h_step_hyp_23250, -, -, -⟩ := hxy hi'
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, NNReal.coe_add]
    have hτ := NNReal.coe_nonneg (convexMeasureDef_174 t lam e om n i μ)
    rw [h_step_hyp_58126, h_step_hyp_23250, hq', hp', convex_measure_eq_lem_172 h i h0, convex_measure_lt_lem_80 h0, convex_measure_eq_lem_4262, convex_measure_le_lem_3326]
    rw [convex_measure_eq_lem_172 h i h0] at hτ
    have hk : CoreArithmeticNs2462.tau_2 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i *
        CoreArithmeticNs2462.ackermannBound e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i =
        CoreArithmeticNs2462.tau_2 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i * ConvexMeasureNs2138.absDef_232 lam μ := by
      rcases hτ.eq_or_lt with h1 | h1
      · rw [← h1, zero_mul, zero_mul]
      · rw [(CoreArithmeticNs2462.core_arithmetic_le_lem_318 (ConvexMeasureNs2138.convex_measure_prop_lem_416 h h0) i hi' h1).1]
    have hph := convex_measure_eq_lem_7696 h h0
    have hl := h.log_abs_sum_mem_lem_4
    unfold CoreArithmeticNs2462.coreArithmeticDef_942 CoreArithmeticNs2462.coreArithmeticDef_2510 CoreArithmeticNs2462.p
    generalize CoreArithmeticNs2462.tau_2 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i = T at hk ⊢
    generalize CoreArithmeticNs2462.ackermannBound e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i = K at hk ⊢
    generalize ConvexMeasureNs2138.absDef_232 lam μ = F at hk hph ⊢
    generalize CoreArithmeticNs2462.q e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) F (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) n i = Q
    generalize CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) F (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i = X
    generalize CoreArithmeticNs2462.coreArithmeticDef_1234 e (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) i = Y
    linear_combination ((k : ℝ) * t) * hk - (T * F + ((Q + T + X) * (Q + T) + (Q + Y) * Q)) * hl + T * hph
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]

theorem det_sum_eq_of_poly_finrank_lem (hw : IsConvexMeasureIffPred8) (h : MeasurableStruct6 t lam e S k i₀ n om) :
    matrixMatrixDef_4 p n (fun i μ => lam.toNNReal * (convexMeasureDef_882 t lam e om n i μ + convexMeasureDef_290 t lam e om n i μ))
        (fun i μ => lam.toNNReal * (convexMeasureDef_882 t lam e om n i μ + convexMeasureDef_290 t lam e om n i μ)) / 2 +
      matrixMatrixDef_4 p n (primeDef_172 t lam e om n) (primeDef_172 t lam e om n) / 2 =
    lam ^ 2 * (matrixMatrixDef_4 p n (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ)
        (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ) +
      matrixMatrixDef_4 p n (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ) (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ)) := by
  obtain ⟨hp, hq, hx, hy⟩ := ConvexMeasureNs2138.convex_measure_prop_lem_1036 h
  obtain ⟨hbx, hby⟩ : ConvexMeasureNs1910 n (convexMeasureDef_218 t lam e om) ∧ ConvexMeasureNs1910 n (convexMeasureDef_338 e om) := ConvexMeasureNs2138.convex_measure_prop_lem_68 h
  have bG : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeDef_172 t lam e om n i) μ : ℝ)) := fun i =>
    (((ConvexMeasureNs1604.core_arithmetic_prop_lem_12 (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hp i) (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hq i)).add (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hbx i)).core_arithmetic_prop_lem_12 (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hby i)).sum_mem_lem_8 _ |>.mvpoly_poly_le_lem_86
  have bL : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p
      (fun μ => lam.toNNReal * (convexMeasureDef_882 t lam e om n i μ + convexMeasureDef_290 t lam e om n i μ)) μ : ℝ)) :=
    fun i => (((ConvexMeasureNs1604.convex_measure_eq_lem_2594 hx i).add (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hy i)).sum_mem_lem_8 _).mvpoly_poly_le_lem_86
  have h_eq_hyp_4044 := fun i => ((ConvexMeasureNs1604.convex_measure_eq_lem_2594 hp i).add (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hbx i)).mvpoly_poly_le_lem_86 (p := p)
  have h_eq_hyp_8256 := fun i => ((ConvexMeasureNs1604.convex_measure_eq_lem_2594 hq i).add (ConvexMeasureNs1604.convex_measure_eq_lem_2594 hby i)).mvpoly_poly_le_lem_86 (p := p)
  unfold matrixMatrixDef_4
  rw [sum_integral_mem_lem_24 bL bL, sum_integral_mem_lem_24 bG bG, sum_integral_mem_lem_24 h_eq_hyp_4044 h_eq_hyp_4044, sum_integral_mem_lem_24 h_eq_hyp_8256 h_eq_hyp_8256, div_eq_inv_mul, div_eq_inv_mul,
    core_arithmetic_le_lem_102 p (2 : ℝ)⁻¹, core_arithmetic_le_lem_102 p (2 : ℝ)⁻¹,
    core_arithmetic_le_lem_6626 ((sum_mem_lem_1202 bL bL).sum_mem_lem_8 _) ((sum_mem_lem_1202 bG bG).sum_mem_lem_8 _), core_arithmetic_le_lem_6626 (sum_mem_lem_1202 h_eq_hyp_4044 h_eq_hyp_4044) (sum_mem_lem_1202 h_eq_hyp_8256 h_eq_hyp_8256),
    core_arithmetic_le_lem_102 p (lam ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
  · have h0 := convex_measure_lt_lem_254 hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h h0 i
    obtain ⟨h_step_hyp_58126, h_step_hyp_23250, -, -, -⟩ := hxy hi'
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, NNReal.coe_add, NNReal.coe_mul]
    rw [convex_measure_eq_lem_2574 h i h0, h_step_hyp_58126, h_step_hyp_23250, hq', hp', convex_measure_eq_lem_4262, convex_measure_le_lem_3326, Real.coe_toNNReal _ (tendsto_eventually_lem_46 h).le]
    unfold CoreArithmeticNs2462.coreArithmeticDef_942 CoreArithmeticNs2462.coreArithmeticDef_2510 CoreArithmeticNs2462.p; ring
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]

end AnalyticZeroFree.ConvexMeasureNs444
