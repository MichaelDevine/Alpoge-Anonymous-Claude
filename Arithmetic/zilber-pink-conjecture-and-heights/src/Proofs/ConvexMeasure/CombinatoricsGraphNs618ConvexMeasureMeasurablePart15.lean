module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod194

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem convex_measure_prop_of_measurable_lem_94 (hW : IsConvexMeasureIffPred8) (hA : ConvexMeasureNs1910 n A) (hC : ConvexMeasureNs1910 n C)
    (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {core_arithmetic_mem_lem_582 : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ core_arithmetic_mem_lem_582)
    {J : Type} [Fintype J] {ρ : J → ℕ → ℝ → ℝ≥0}
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ} (prop_fld_1140 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U) {m : ℕ} (hm : m < n) (j : J) {ε : ℝ} (hε0 : 0 ≤ ε)
    (prop_fld_734 : ε ≤ 1) :
    (1 - 4 * n * ε) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) ≤
      ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + core_arithmetic_mem_lem_582 * p) + (2 * n + 3) * core_arithmetic_mem_lem_582 * p ^ 2) * (zmodDef_38 p).real Set.univ) := by
  classical
  obtain ⟨h_step_hyp_16730, prop_fld_1338, hUc, -, h_step_hyp_39804⟩ := hU
  have h_step_hyp_47430 : matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have h_measurable_hyp_32 : MeasurableSet (matrix_linear_eq_lem_80 p) := by rw [h_step_hyp_47430]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p := fun i => (Set.subset_iUnion U i).trans hUc.le
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h_le_hyp_7350 : (0 : ℝ) ≤ core_arithmetic_mem_lem_582 := core_arithmetic_mem_lem_582.2
  set w : ι → ℝ := fun i => (matrixLinearDef_1294 n U A C m i : ℝ) with hw
  set r : ι → ℝ := fun i => ((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) with hr
  set s : ℝ → ℝ := fun μ => ∑ i, w i * (r i * (artinGaloisDef_1432 (U i) μ : ℝ)) with hs
  set f : ℝ → ℝ := fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ j m) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m) μ : ℝ) with hf
  have hw0 : ∀ i, 0 ≤ w i := fun i => NNReal.coe_nonneg _
  have hr0 : ∀ i, 0 ≤ r i := fun i => NNReal.coe_nonneg _
  have matrix_linear_exists_lem_288 : ∀ μ, 0 ≤ s μ ∧ s μ ≤ f μ ∧ f μ ≤ s μ + δ' * (p ^ 2 + core_arithmetic_mem_lem_582) ∧ f μ ≤ core_arithmetic_mem_lem_582 * p := by
    intro μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [h_step_hyp_47430] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsμ : s μ = w i * (r i * μ) := by
        simp only [hs]
        rw [Finset.sum_eq_single i]
        · simp only [artinGaloisDef_1432, Set.indicator_of_mem hi, Real.coe_toNNReal _ hμ0.le]
        · intro k _ hk
          have hk' : μ ∉ U k := fun h => Set.disjoint_left.1 (prop_fld_1338 hk) h hi
          simp only [artinGaloisDef_1432, Set.indicator_of_notMem hk', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      have hCA := (hAC m μ hμ).1
      have hfμ : f μ = (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [hf, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      have hw1 : w i * μ ≤ (A m μ : ℝ) - C m μ := by
        have h1 : matrixLinearDef_1294 n U A C m i ≤ (A m μ - C m μ) / μ.toNNReal := by
          simp only [matrixLinearDef_1294, hm, ↓reduceIte]
          exact ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i)
        have h2 : w i ≤ ((A m μ : ℝ) - C m μ) / μ := by
          have h3 := NNReal.coe_le_coe.2 h1
          rwa [NNReal.coe_div, NNReal.coe_sub hCA, Real.coe_toNNReal _ hμ0.le] at h3
        exact (le_div_iff₀ hμ0).1 h2
      have core_arithmetic_exists_lem_718 : (A m μ : ℝ) - C m μ ≤ (w i + δ') * μ := by
        have : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ w i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hw, matrixLinearDef_1294, hm, ↓reduceIte, NNReal.coe_iInf]
          refine le_ciInf fun x => ?_
          obtain ⟨x, hx⟩ := x
          have hxI := hUI i hx
          have hx' := hxI
          rw [h_step_hyp_47430] at hx'
          have hx0 : 0 < x := by linarith [hx'.1]
          have h_eq_hyp_6224 := (hAC m x hxI).1
          have ho := h_step_hyp_39804 (Sum.inl ⟨m, hm⟩) i μ hi x hx
          simp only [zmodDef_194, Sum.elim_inl, Set.indicator_of_mem hμ,
            Set.indicator_of_mem hxI] at ho
          rw [NNReal.coe_div, NNReal.coe_sub h_eq_hyp_6224, Real.coe_toNNReal _ hx0.le]
          linarith [(abs_le.1 ho).2]
        exact (div_le_iff₀ hμ0).1 (by linarith)
      have hr1 : r i ≤ ρ j m μ := NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i))
      have norm_le_lem_480 : (ρ j m μ : ℝ) ≤ r i + δ' := by
        have : (ρ j m μ : ℝ) - δ' ≤ r i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hr, NNReal.coe_iInf]
          refine le_ciInf fun x => ?_
          obtain ⟨x, hx⟩ := x
          have ho := h_step_hyp_39804 (Sum.inr (j, ⟨m, hm⟩)) i μ hi x hx
          simp only [zmodDef_194, Sum.elim_inr, Set.indicator_of_mem hμ,
            Set.indicator_of_mem (hUI i hx)] at ho
          linarith [(abs_le.1 ho).2]
        linarith
      have h_lt_hyp_1686 : (ρ j m μ : ℝ) ≤ μ := (hρ j m).2 μ hμ
      have h_lt_hyp_894 : (0 : ℝ) ≤ ρ j m μ := NNReal.coe_nonneg _
      have hAB : (A m μ : ℝ) - C m μ ≤ core_arithmetic_mem_lem_582 := by
        have h1 : (A m μ : ℝ) ≤ core_arithmetic_mem_lem_582 := by exact_mod_cast hBA m μ
        have h2 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
        linarith
      have h_le_hyp_3442 : (0 : ℝ) ≤ (A m μ : ℝ) - C m μ := by
        have := NNReal.coe_le_coe.2 hCA
        linarith
      have hμp : μ ≤ p := hμ'.2.le
      have h_le_hyp_7600 : 0 ≤ w i * μ := mul_nonneg (hw0 i) hμ0.le
      rw [hsμ, hfμ]
      refine ⟨mul_nonneg (hw0 i) (mul_nonneg (hr0 i) hμ0.le), ?_, ?_, ?_⟩
      · calc w i * (r i * μ) = r i * (w i * μ) := by ring
          _ ≤ (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := mul_le_mul hr1 hw1 h_le_hyp_7600 h_lt_hyp_894
      · have h_lt_hyp_2026 : r i * μ ≤ p ^ 2 := by
          have := mul_le_mul (hr1.trans (h_lt_hyp_1686.trans hμp)) hμp hμ0.le (by linarith)
          nlinarith
        calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ (r i + δ') * ((A m μ : ℝ) - C m μ) :=
              mul_le_mul_of_nonneg_right norm_le_lem_480 h_le_hyp_3442
          _ = r i * ((A m μ : ℝ) - C m μ) + δ' * ((A m μ : ℝ) - C m μ) := by ring
          _ ≤ r i * ((w i + δ') * μ) + δ' * core_arithmetic_mem_lem_582 :=
              add_le_add (mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_718 (hr0 i)) (mul_le_mul_of_nonneg_left hAB prop_fld_1140)
          _ = w i * (r i * μ) + δ' * (r i * μ) + δ' * core_arithmetic_mem_lem_582 := by ring
          _ ≤ w i * (r i * μ) + δ' * p ^ 2 + δ' * core_arithmetic_mem_lem_582 := by
              linarith [mul_le_mul_of_nonneg_left h_lt_hyp_2026 prop_fld_1140]
          _ = w i * (r i * μ) + δ' * (p ^ 2 + core_arithmetic_mem_lem_582) := by ring
      · calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ p * core_arithmetic_mem_lem_582 :=
              mul_le_mul (h_lt_hyp_1686.trans hμp) hAB h_le_hyp_3442 (by linarith)
          _ = core_arithmetic_mem_lem_582 * p := by ring
    · have core_arithmetic_eq_zero_lem_46 : f μ = 0 := by simp only [hf, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, NNReal.coe_zero, zero_mul]
      have hs0 : s μ = 0 := by
        simp only [hs]
        refine Finset.sum_eq_zero   fun i _ => ?_
        have hi : μ ∉ U i := fun    h => hμ (hUI i h)
        simp only [artinGaloisDef_1432, Set.indicator_of_notMem hi, NNReal.coe_zero, mul_zero]
      rw [core_arithmetic_eq_zero_lem_46, hs0]
      refine ⟨le_rfl, le_rfl, ?_,   by positivity⟩
      simp only [zero_add]
      positivity
  have : IsFiniteMeasure (zmodDef_38 p) := by
    constructor
    unfold zmodDef_38
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ μ in Set.Ico (1 : ℝ) p, ENNReal.ofReal μ⁻¹ ≤ ∫⁻ _μ in Set.Ico (1 : ℝ) p, 1 :=
          setLIntegral_mono measurable_const fun μ hμ => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
      _ < ⊤ := by simp [Real.volume_Ico]
  have supp_coeff_eq_lem_2 : Measurable f :=
    (((hρ j m).1.indicator h_measurable_hyp_32).coe_nnreal_real).mul
      (((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator h_measurable_hyp_32).coe_nnreal_real)
  have mU : ∀ i, Measurable fun μ => (artinGaloisDef_1432 (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (h_step_hyp_16730 i)).coe_nnreal_real
  have iU : ∀ i, Integrable (fun μ => (artinGaloisDef_1432 (U i) μ : ℝ)) (zmodDef_38 p) := by
    intro i
    refine (integrable_const (p : ℝ)).mono' (mU i).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    unfold artinGaloisDef_1432
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [h_step_hyp_47430] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have h_step_hyp_49034 : ∀ i, Integrable (fun μ => w i * (r i * (artinGaloisDef_1432 (U i) μ : ℝ))) (zmodDef_38 p) :=
    fun i => ((iU i).const_mul _).const_mul _
  have matrixLinearDef_988 : Integrable s (zmodDef_38 p) := integrable_finsetSum _ fun i _ => h_step_hyp_49034 i
  have h_step_hyp_48996 : Integrable f (zmodDef_38 p) := by
    refine (integrable_const ((core_arithmetic_mem_lem_582 : ℝ) * p)).mono' supp_coeff_eq_lem_2.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((matrix_linear_exists_lem_288 μ).1.trans (matrix_linear_exists_lem_288 μ).2.1)]
    exact (matrix_linear_exists_lem_288 μ).2.2.2
  set M : ℝ := (zmodDef_38 p).real Set.univ with hM
  have prop_fld_1538 : 0 ≤ M := measureReal_nonneg
  have hL : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) = ∫ μ, f μ ∂zmodDef_38 p := rfl
  have hS : ∫ μ, s μ ∂zmodDef_38 p = ∑ i, w i * (r i * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U i))) := by
    simp only [hs]
    rw [integral_finsetSum _ fun i _ => h_step_hyp_49034 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
    rfl
  have val_fld_5846 : ∫ μ, s μ ∂zmodDef_38 p ≤ ∫ μ, f μ ∂zmodDef_38 p := integral_mono matrixLinearDef_988 h_step_hyp_48996 fun μ => (matrix_linear_exists_lem_288 μ).2.1
  have h_finrank_le_hyp_28 : ∫ μ, f μ ∂zmodDef_38 p ≤ ∫ μ, s μ ∂zmodDef_38 p + δ' * (p ^ 2 + core_arithmetic_mem_lem_582) * M := by
    have : ∫ μ, f μ ∂zmodDef_38 p ≤ ∫ μ, (s μ + δ' * (p ^ 2 + core_arithmetic_mem_lem_582)) ∂zmodDef_38 p :=
      integral_mono h_step_hyp_48996 (matrixLinearDef_988.add (integrable_const (δ' * (p ^ 2 + core_arithmetic_mem_lem_582)))) fun μ => (matrix_linear_exists_lem_288 μ).2.2.1
    rw [integral_add matrixLinearDef_988 (integrable_const _), integral_const, smul_eq_mul] at this
    linarith
  have h_log_hyp_276 : ∫ μ, f μ ∂zmodDef_38 p ≤ core_arithmetic_mem_lem_582 * p * M := by
    have := integral_mono h_step_hyp_48996 (integrable_const ((core_arithmetic_mem_lem_582 : ℝ) * p)) fun μ => (matrix_linear_exists_lem_288 μ).2.2.2
    rw [integral_const, smul_eq_mul] at this
    linarith
  have hS0 : 0 ≤ ∫ μ, s μ ∂zmodDef_38 p := integral_nonneg fun μ => (matrix_linear_exists_lem_288 μ).1
  have hsum : ∑ i, (matrixLinearDef_1294 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U i)) *
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ') * ∫ μ, s μ ∂zmodDef_38 p := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, hr]
    ring
  rw [hL, hsum]
  set L := ∫ μ, f μ ∂zmodDef_38 p with h_log_abs_hyp_20
  set S := ∫ μ, s μ ∂zmodDef_38 p with h_step_hyp_43226
  have h1 : (1 - 4 * n * ε) * L ≤ (1 - 4 * n * ε) * S + (L - S) := by
    have : 0 ≤ 4 * n * ε * (L - S) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : (1 - 4 * n * ε) * S ≤ (1 - (2 * n + 2) * ε) * S := by
    have : 0 ≤ (2 * n - 2) * ε * S := mul_nonneg (mul_nonneg (by linarith) hε0) hS0
    nlinarith
  have h3 : (2 * n + 3) * δ' * S ≤ (2 * n + 3) * core_arithmetic_mem_lem_582 * p ^ 2 * M * δ' := by
    have hSp : S ≤ core_arithmetic_mem_lem_582 * p ^ 2 * M := by
      have : core_arithmetic_mem_lem_582 * p * M ≤ core_arithmetic_mem_lem_582 * p ^ 2 * M := by
        have : (p : ℝ) ≤ p ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left this h_le_hyp_7350
        exact mul_le_mul_of_nonneg_right this prop_fld_1538
      linarith
    have := mul_le_mul_of_nonneg_left hSp (show (0 : ℝ) ≤ (2 * n + 3) * δ' by positivity)
    nlinarith
  have h4 : δ' * (p ^ 2 + core_arithmetic_mem_lem_582) * M ≤ (1 + 4 * n) * (p ^ 2 + core_arithmetic_mem_lem_582 * p) * M * δ' := by
    have hc : (p : ℝ) ^ 2 + core_arithmetic_mem_lem_582 ≤ (1 + 4 * n) * (p ^ 2 + core_arithmetic_mem_lem_582 * p) := by
      have : (core_arithmetic_mem_lem_582 : ℝ) ≤ core_arithmetic_mem_lem_582 * p := le_mul_of_one_le_right h_le_hyp_7350 hp1
      nlinarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg prop_fld_1538 prop_fld_1140)
    nlinarith
  nlinarith

end AnalyticZeroFree.Cone.ConvexMeasureNs794
