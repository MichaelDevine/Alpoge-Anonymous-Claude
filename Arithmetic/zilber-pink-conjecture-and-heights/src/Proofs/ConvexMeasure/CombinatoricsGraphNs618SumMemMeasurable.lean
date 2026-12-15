module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart8

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1892
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem sum_mem_of_measurable_zmod_lem (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, ConvexMeasureNs1910 n (a v))
    (hc : ∀ v, ConvexMeasureNs1910 n (c v)) (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) (i : ℕ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_18 N a c i)) (artinGaloisDef_1432 U) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c i)) (artinGaloisDef_1432 U) =
      ∑ v ∈ N, (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (artinGaloisDef_1432 U) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (artinGaloisDef_1432 U)) := by
  have hA := convex_measure_prop_lem_1662 hW ha hc hac (N := N)
  have hC := convex_measure_prop_lem_330 hW ha hc hac (N := N)
  have hγ := convex_measure_eq_of_measurable_lem_164 hU hUI
  have h_eq_hyp_9734 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_18 N a c i) + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c i) =
      ∑ v ∈ N, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i) + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) := by
    funext μ
    rw [Finset.sum_apply, Pi.add_apply]
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.add_apply]
      exact_mod_cast sum_mem_lem_646 ha hc hac i μ hμ
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  rw [measurable_le_lem_42, measurable_le_lem_42 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c i)), ← convex_measure_eq_lem_2398 (matrix_linear_eq_lem_3640 (hA.1 i) ⟨hA.2.1.choose, hA.2.1.choose_spec i⟩)
    (matrix_linear_eq_lem_3640 (hC.1 i) ⟨hC.2.1.choose, hC.2.1.choose_spec i⟩) hγ, h_eq_hyp_9734,
    sum_mem_lem_1802 hγ _ (fun v => (matrix_linear_eq_lem_3640 ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩).add
      (matrix_linear_eq_lem_3640 ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [convex_measure_eq_lem_2398 (matrix_linear_eq_lem_3640 ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩)
    (matrix_linear_eq_lem_3640 ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩) hγ, measurable_le_lem_42, measurable_le_lem_42 (artinGaloisDef_1432 U)]

theorem convex_measure_eq_lem_2266 {U : Set ℝ} {f f' : ℝ → ℝ≥0} (h : ∀ μ ∈ U, 0 < μ → f μ = f' μ) :
    primeIntegralPrimeDef p f (artinGaloisDef_1432 U) = primeIntegralPrimeDef p f' (artinGaloisDef_1432 U) := by
  unfold primeIntegralPrimeDef
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · by_cases hpos : 0 < μ
    · rw [h μ hμ hpos]
    · have h0 : artinGaloisDef_1432 U μ = 0 := by
        simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
        exact Real.toNNReal_of_nonpos (not_lt.1 hpos)
      simp [h0]
  · have h0 : artinGaloisDef_1432 U μ = 0 := by simp [artinGaloisDef_1432, hμ]
    simp [h0]

theorem convex_measure_eq_of_measurable_lem_24 {U : Set ℝ} (hU : MeasurableSet U) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) (t : ℝ≥0) :
    primeIntegralPrimeDef p (f + t • artinGaloisDef_1432 U) (artinGaloisDef_1432 U) = primeIntegralPrimeDef p f (artinGaloisDef_1432 U) + t * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have hγ : ConvexMeasureNs1140 p (artinGaloisDef_1432 U) := ConvexMeasureNs1140.polynomial_rings_eq_lem_6.convex_measure_prop_of_measurable_lem_4 hU
  rw [measurable_le_lem_42, convex_measure_eq_lem_2398 hf (hγ.smul t) hγ, measurable_le_lem_42 (artinGaloisDef_1432 U) f]
  congr 1
  unfold primeIntegralPrimeDef
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem sum_mem_of_measurable_lem_10 {U : Set ℝ} (hU : MeasurableSet U) {ι : Type} {f : ι → ℝ → ℝ≥0}
    (hf : ∀ v, ConvexMeasureNs1140 p (f v)) (s : Finset ι) :
    ConvexMeasureNs1140 p (∑ v ∈ s, f v) ∧ primeIntegralPrimeDef p (∑ v ∈ s, f v) (artinGaloisDef_1432 U) = ∑ v ∈ s, primeIntegralPrimeDef p (f v) (artinGaloisDef_1432 U) := by
  classical
  have hγ : ConvexMeasureNs1140 p (artinGaloisDef_1432 U) := ConvexMeasureNs1140.polynomial_rings_eq_lem_6.convex_measure_prop_of_measurable_lem_4 hU
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by rw [Finset.sum_empty]; exact ConvexMeasureNs1140.const (p := p) 0, ?_⟩
    simp [primeIntegralPrimeDef]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨(hf j).add ih.1, ?_⟩
    rw [measurable_le_lem_42, convex_measure_eq_lem_2398 (hf j) ih.1 hγ, measurable_le_lem_42, measurable_le_lem_42 (artinGaloisDef_1432 U), ih.2]

theorem sum_mem_of_measurable_zmod_lem_2 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ}
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, ConvexMeasureNs1910 n (a v))
    (hc : ∀ v, ConvexMeasureNs1910 n (c v)) (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < sumZmodZmodDef_20 N (a - c) m μ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_18 N a c m)) (artinGaloisDef_1432 U) + ∑ v ∈ N, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v m)) (artinGaloisDef_1432 U) +
            2 * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c m)) (artinGaloisDef_1432 U) + ∑ v ∈ N, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) (artinGaloisDef_1432 U) +
        2 * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  classical
  set Θ : ℝ≥0 := ∑ v ∈ N, min (ω v) 1 with hΘ
  set Ω : ℝ≥0 := ∑ v ∈ N, ω v with h_step_hyp_61992
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := measurable_eq_lem_10
  have hcp : ∀ v, ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) := fun v => by
    obtain ⟨hm', ⟨B, hB⟩, -, -⟩ := hc v
    exact ConvexMeasureNs1140.convex_measure_prop_of_measurable_lem_4 ⟨hm' m, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB m μ⟩⟩ h_step_hyp_47430
  by_cases h0 : ∃ μ ∈ U, 0 < μ
  swap
  · push_neg at h0
    have hz : artinGaloisDef_1432 U = 0 := funext fun μ => by
      by_cases hμ : μ ∈ U
      · simp [artinGaloisDef_1432, Set.indicator_of_mem hμ, Real.toNNReal_of_nonpos (h0 μ hμ)]
      · simp [artinGaloisDef_1432, hμ]
    simp [hz, primeIntegralPrimeDef]
  obtain ⟨μ₀, h_step_hyp_8432, hμ₀⟩ := h0
  have matrix_det_le_of_cont_lem : ∀ μ ∈ U, 0 < μ → ∀ v ∈ N, a v m μ = c v m μ + ω v * μ.toNNReal := by
    intro μ hμ _ v core_arithmetic_eq_lem_15176
    have h := tsub_add_cancel_of_le (hac v m μ (hUI hμ)).1
    rw [hω v core_arithmetic_eq_lem_15176 μ hμ] at h
    rw [← h, add_comm]
  have val_fld_2332 : ∀ μ ∈ U, 0 < μ →
      ((sumZmodZmodDef_20 N (a - c) m μ : ℝ≥0) : ℝ) = μ * (2 * (Θ : ℝ) - Ω - 2) ∧ 0 < 2 * (Θ : ℝ) - Ω - 2 := by
    intro μ hμ hpos
    have hX : (∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0))) - 2 * μ =
        μ * (2 * (Θ : ℝ) - Ω - 2) := by
      have core_arithmetic_eq_lem_15176 : ∀ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
          2 * (((min (ω v) 1 : ℝ≥0) : ℝ) * μ) - (ω v : ℝ) * μ := by
        intro v core_arithmetic_eq_lem_15176
        have e : (((a - c) v m μ : ℝ≥0) : ℝ) = (ω v : ℝ) * μ := by
          simp only [Pi.sub_apply]
          rw [hω v core_arithmetic_eq_lem_15176 μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hpos.le]
        rw [e, NNReal.coe_min, NNReal.coe_one, min_mul_of_nonneg _ _ hpos.le, one_mul]
      rw [Finset.sum_congr rfl core_arithmetic_eq_lem_15176, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        hΘ, h_step_hyp_61992, NNReal.coe_sum, NNReal.coe_sum]
      ring
    have hg' := hg μ hμ
    unfold sumZmodZmodDef_20 at hg' ⊢
    rw [hX] at hg' ⊢
    have h_norm_lt_hyp_42 : 0 < μ * (2 * (Θ : ℝ) - Ω - 2) := Real.toNNReal_pos.1 hg'
    exact ⟨Real.coe_toNNReal _ h_norm_lt_hyp_42.le, pos_of_mul_pos_right h_norm_lt_hyp_42 hpos.le⟩
  have hpos := (val_fld_2332 μ₀ h_step_hyp_8432 hμ₀).2
  have h_le_hyp_788 : Θ ≤ Ω := Finset.sum_le_sum fun v _ => min_le_left _ _
  have h_le_hyp_8082 : (Θ : ℝ) ≤ Ω := by exact_mod_cast h_le_hyp_788
  have h_le_hyp_10286 : 1 ≤ Θ := by
    have : (1 : ℝ) ≤ Θ := by linarith [(Ω : ℝ≥0).2]
    exact_mod_cast this
  have h_le_hyp_2356 : Θ ≤ Ω + 1 := h_le_hyp_788.trans le_self_add
  have hS : ∀ μ ∈ U, 0 < μ → ((∑ v ∈ N, (a v m μ + c v m μ) : ℝ≥0) : ℝ) =
      2 * ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) + Ω * μ := by
    intro μ hμ hp
    rw [Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [matrix_det_le_of_cont_lem μ hμ hp v core_arithmetic_eq_lem_15176]]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Real.coe_toNNReal _ hp.le, h_step_hyp_61992,
      NNReal.coe_sum]
    ring
  have h_step_hyp_12108 : ∀ μ ∈ U, 0 < μ → AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_18 N a c m) μ =
      (∑ v ∈ N, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) μ + ((Θ - 1) • artinGaloisDef_1432 U) μ := by
    intro μ hμ hp
    have h_eq_hyp_4184 := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, sumZmodZmodDef_18, Set.indicator_of_mem h_eq_hyp_4184, artinGaloisDef_1432, Set.indicator_of_mem hμ]
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_add, hS μ hμ hp, (val_fld_2332 μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub h_le_hyp_10286, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hCe : ∀ μ ∈ U, 0 < μ → AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c m) μ =
      (∑ v ∈ N, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) μ + ((Ω + 1 - Θ) • artinGaloisDef_1432 U) μ := by
    intro μ hμ hp
    have h_eq_hyp_4184 := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, primeSumZmodDef_8, Set.indicator_of_mem h_eq_hyp_4184, artinGaloisDef_1432, Set.indicator_of_mem hμ]
    have h_step_hyp_2866 : sumZmodZmodDef_20 N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
      rw [← NNReal.coe_le_coe, hS μ hμ hp, (val_fld_2332 μ hμ hp).1]
      have : (0 : ℝ) ≤ ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub h_step_hyp_2866, hS μ hμ hp, (val_fld_2332 μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub h_le_hyp_2356, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hae : ∀ v ∈ N, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v m)) (artinGaloisDef_1432 U) = primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) (artinGaloisDef_1432 U) + ω v * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
    intro v core_arithmetic_eq_lem_15176
    rw [← convex_measure_eq_of_measurable_lem_24 hU (hcp v) (ω v)]
    refine convex_measure_eq_lem_2266 fun μ hμ hp => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem (hUI hμ), artinGaloisDef_1432, Set.indicator_of_mem hμ]
    exact matrix_det_le_of_cont_lem μ hμ hp v core_arithmetic_eq_lem_15176
  have hsum := sum_mem_of_measurable_lem_10 (U := U) hU hcp N
  rw [convex_measure_eq_lem_2266 (f' := (∑ v ∈ N, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) + (Θ - 1) • artinGaloisDef_1432 U) h_step_hyp_12108,
    convex_measure_eq_lem_2266 (f' := (∑ v ∈ N, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v m)) + (Ω + 1 - Θ) • artinGaloisDef_1432 U) hCe, convex_measure_eq_of_measurable_lem_24 hU hsum.1, convex_measure_eq_of_measurable_lem_24 hU hsum.1, hsum.2,
    Finset.sum_congr rfl hae, Finset.sum_add_distrib, ← Finset.sum_mul, NNReal.coe_sub h_le_hyp_10286,
    NNReal.coe_sub h_le_hyp_2356, NNReal.coe_add, hΘ, h_step_hyp_61992, NNReal.coe_sum, NNReal.coe_sum]
  push_cast
  ring

end AnalyticZeroFree.ConvexMeasureNs1892
