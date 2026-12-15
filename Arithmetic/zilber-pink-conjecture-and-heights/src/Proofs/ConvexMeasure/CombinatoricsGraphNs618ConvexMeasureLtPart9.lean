module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PolynomialRingsExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2218

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs648
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 ConvexMeasureNs2138 Cone ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
theorem convex_measure_lt_lem_254 (hw : IsConvexMeasureIffPred8) {μ : ℝ} (hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p) : 0 < μ := by
  rw [hw.1 p] at hμ
  exact one_pos.trans hμ.1

omit [Fact p.Prime] in
theorem finrank_submodule_deg_iff_lem (hw : IsConvexMeasureIffPred8) {μ : ℝ} (hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p) : μ < p := by
  rw [hw.1 p] at hμ
  exact hμ.2


def ConvexMeasureNs1604 (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B

omit [Fact p.Prime] in
theorem ConvexMeasureNs1604.mvpoly_poly_le_lem_86 {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1604 γ) : ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ μ : ℝ)) :=
  convex_measure_eq_of_measurable_lem_62 h.1 fun μ _ => h.2.choose_spec μ

theorem ConvexMeasureNs1604.add {f g : ℝ → ℝ≥0} (hf : ConvexMeasureNs1604 f) (hg : ConvexMeasureNs1604 g) : ConvexMeasureNs1604 (fun μ => f μ + g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  obtain ⟨hg, C, hC⟩ := hg
  exact ⟨hf.add hg, B + C, fun μ => add_le_add (hB μ) (hC μ)⟩

theorem ConvexMeasureNs1604.core_arithmetic_prop_lem_12 {f g : ℝ → ℝ≥0} (hf : ConvexMeasureNs1604 f) (hg : ConvexMeasureNs1604 g) : ConvexMeasureNs1604 (fun μ => f μ - g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨hf.sub hg.1, B, fun μ => tsub_le_self.trans (hB μ)⟩

theorem ConvexMeasureNs1604.sum_mem_lem_8 {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1604 f) (c : ℝ≥0) : ConvexMeasureNs1604 (fun μ => c * f μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨measurable_const.mul hf, c * B, fun μ => by have := hB μ; dsimp only; gcongr⟩

theorem ConvexMeasureNs1604.convex_measure_eq_lem_2594 {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : ConvexMeasureNs1910 m a) (i : ℕ) : ConvexMeasureNs1604 (a i) :=
  ⟨h.1 i, h.2.1.choose, fun μ => h.2.1.choose_spec i μ⟩

theorem ConvexMeasureNs1604.rho (t : ℝ) : ConvexMeasureNs1604 (fun μ => (min μ t).toNNReal) :=
  ⟨(measurable_id.min measurable_const).real_toNNReal, t.toNNReal, fun _ =>
    Real.toNNReal_le_toNNReal (min_le_right _ _)⟩

omit [Fact p.Prime] in
theorem convex_measure_eq_lem_2656 (hw : IsConvexMeasureIffPred8) : ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => μ.toNNReal) μ : ℝ)) :=
  convex_measure_eq_of_measurable_lem_62 measurable_id.real_toNNReal (B := (p : ℝ).toNNReal) fun _ hμ =>
    Real.toNNReal_le_toNNReal (finrank_submodule_deg_iff_lem hw hμ).le

theorem sum_integral_mem_lem_24 {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i) μ : ℝ)))
    (hg : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i) μ : ℝ))) :
    ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i)) =
      ∫ μ, ∑ i ∈ Finset.range n, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i) μ ∂PlacedTensorLiouville.MatrixLinearNs370.zmodDef_38 p :=
  sum_integral_mem_of_prime_lem _ fun i _ => (hf i).mul (hg i)

theorem sum_mem_lem_2074 {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i) μ : ℝ))) :
    mass_2 p n f = ∫ μ, ∑ i ∈ Finset.range n, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i) μ : ℝ) ∂PlacedTensorLiouville.MatrixLinearNs370.zmodDef_38 p :=
  sum_integral_mem_of_prime_lem _ fun i _ => hf i

theorem sum_integral_mem_lem_16 {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i) μ : ℝ)))
    (hg : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i) μ : ℝ))) :
    finrankSubmoduleLogDef p n f g = ∫ μ, ∑ i ∈ Finset.range n, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i) μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i) μ) ^ 2
      ∂PlacedTensorLiouville.MatrixLinearNs370.zmodDef_38 p :=
  sum_integral_mem_of_prime_lem _ fun i _ => by have := (hf i).core_arithmetic_prop_lem_12 (hg i); simpa only [sq] using this.mul this

theorem core_arithmetic_le_lem_3740 (h : MeasurableStruct6 t lam e S k i₀ n om) : i₀ ≤ n := by
  have h1 := h.prop_fld_2204
  have h2 : 0 < 1 / (2 * e) := by have := h.polynomial_rings_lt_lem_40; positivity
  exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)


theorem tendsto_eventually_lem_46 (h : MeasurableStruct6 t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.convex_measure_le_lem_750
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.log_abs_sum_mem_lem_4]
  positivity

theorem convex_measure_eq_lem_2970 (h : MeasurableStruct6 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    t * ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ = min μ t := by
  have ht := h.convex_measure_le_lem_750
  unfold ConvexMeasureNs2138.polynomial_rings_exists_lem_10 coreArithmeticDef_1354
  rw [max_eq_left hμ.le]
  rcases le_total μ t with hle | hle
  · rw [min_eq_right ((div_le_one ht).2 hle), min_eq_left hle, mul_div_cancel₀ _ ht.ne']
  · rw [min_eq_left ((one_le_div ht).2 hle), min_eq_right hle, mul_one]

theorem convex_measure_eq_lem_7696 (h : MeasurableStruct6 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    lam * ConvexMeasureNs2138.absDef_232 lam μ = μ := by
  unfold ConvexMeasureNs2138.absDef_232 coreArithmeticDef_1146
  rw [max_eq_left hμ.le, mul_div_cancel₀ _ (tendsto_eventually_lem_46 h).ne']


omit [Fact p.Prime] in
theorem sum_mem_lem_1202 {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i) μ : ℝ)))
    (hg : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i) μ : ℝ))) :
    ConvexMeasureNs2218 (fun μ => ∑ i ∈ Finset.range n, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i) μ) :=
  ConvexMeasureNs2218.core_arithmetic_prop_lem_8 _ fun i _ => (hf i).mul (hg i)

omit [Fact p.Prime] in
theorem sum_mem_lem_1216 {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, ConvexMeasureNs2218 (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i) μ : ℝ))) :
    ConvexMeasureNs2218 (fun μ => ∑ i ∈ Finset.range n, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i) μ : ℝ)) :=
  ConvexMeasureNs2218.core_arithmetic_prop_lem_8 _ fun i _ => hf i

end AnalyticZeroFree.ConvexMeasureNs648
