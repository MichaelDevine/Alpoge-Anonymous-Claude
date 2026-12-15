module

public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmetic1914

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

open scoped NNReal BigOperators
open MeasureTheory

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs292

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem zmod_mem_lem_50 : ∀ᵐ μ ∂(zmodDef_38 p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold zmodDef_38
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem integrable_eq_of_measurable_lem_6 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ)) (zmodDef_38 p) := by
  obtain ⟨ArtinGaloisNs1484, hBf⟩ := hfB
  obtain ⟨CoreArithmeticNs1276, hBg⟩ := hgB
  have supp_coeff_eq_lem_2 : Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) := hf.indicator AnalyticZeroFree.Cone.measurable_eq_lem_68
  have coreArithmeticDef_2634 : Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) := hg.indicator AnalyticZeroFree.Cone.measurable_eq_lem_68
  refine Integrable.of_bound (supp_coeff_eq_lem_2.coe_nnreal_real.mul coreArithmeticDef_2634.coe_nnreal_real).aestronglyMeasurable
    ((ArtinGaloisNs1484 : ℝ) * CoreArithmeticNs1276) ?_
  filter_upwards [zmod_mem_lem_50 (p := p)] with μ hμ
  have h1 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ ≤ ArtinGaloisNs1484 := by
    unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ ≤ CoreArithmeticNs1276 := by
    unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem sum_mem_lem_1678 (r : ℕ) : ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [ConvexMeasureNs188.rho, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem convex_measure_eq_lem_7266 {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) (hc : AnalyticZeroFree.ConvexMeasureNs1910 n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ matrix_linear_eq_lem_80 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    3 * primeSumPrimeDef p n (a • coreArithmeticDef_1914 r b c) ((3 * a) • zmodDef_240 r a b c) - sumPrimeDef_10 p n ((3 * a) • zmodDef_240 r a b c) =
      primeSumPrimeDef p n ((3 * a) • zmodDef_240 r a b c) ((3 * a) • zmodDef_240 r a b c) := by
  set K := a • coreArithmeticDef_1914 r b c with hK
  set MatrixLinearNs1982 := (3 * a) • zmodDef_240 r a b c with h_step_hyp_8816
  obtain ⟨artin_galois_exists_lem_376, ⟨matrixDetMatrixDef_18, h_step_hyp_18248⟩, -, -⟩ := hb
  obtain ⟨abs_eq_lem_1044, ⟨MatrixLinearNs2072, hBc⟩, -, -⟩ := hc
  set t : Fin (r + 1) → ℝ → ℝ≥0 := fun i μ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ConvexMeasureNs188.rho r i).toNNReal with ht
  have h_step_hyp_45236 : ∀ i j μ, K i j μ = a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := fun _ _ _ => rfl
  have h_step_hyp_20824 : ∀ i j μ, MatrixLinearNs1982 i j μ = 3 * a * (c j μ + t i μ * b j μ) := fun _ _ _ => rfl
  have tm : ∀ i, Continuous (t i) := fun i => by simp only [ht]; fun_prop
  have matrix_linear_le_lem_412 : ∀ i, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, t i μ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := (p : ℝ))).bddAbove_image (tm i).continuousOn
    exact ⟨B, fun μ hμ => hB ⟨μ, Set.Ico_subset_Icc_self hμ, rfl⟩⟩
  have convexMeasureDef_726 : ∀ i j, Measurable (K i j) := fun i j => by
    have e : K i j = fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := funext (h_step_hyp_45236 i j)
    rw [e]
    exact measurable_const.mul ((measurable_const.mul (artin_galois_exists_lem_376 j)).add (abs_eq_lem_1044 j))
  have CardStruct150 : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, K i j μ ≤ B := fun i j =>
    ⟨a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * matrixDetMatrixDef_18 + MatrixLinearNs2072), fun μ _ => by
      rw [h_step_hyp_45236]
      gcongr
      · exact h_step_hyp_18248 j μ
      · exact hBc j μ⟩
  have h_measurable_hyp_98 : ∀ i j, Measurable (MatrixLinearNs1982 i j) := fun i j => by
    have e : MatrixLinearNs1982 i j = fun μ => 3 * a * (c j μ + t i μ * b j μ) := funext (h_step_hyp_20824 i j)
    rw [e]
    exact measurable_const.mul ((abs_eq_lem_1044 j).add ((tm i).measurable.mul (artin_galois_exists_lem_376 j)))
  have h_exists_hyp_386 : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, MatrixLinearNs1982 i j μ ≤ B := fun i j => by
    obtain ⟨coreArithmeticDef_2398, hBt⟩ := matrix_linear_le_lem_412 i
    exact ⟨3 * a * (MatrixLinearNs2072 + coreArithmeticDef_2398 * matrixDetMatrixDef_18), fun μ hμ => by
      rw [h_step_hyp_20824]
      gcongr
      · exact hBc j μ
      · exact hBt μ hμ
      · exact h_step_hyp_18248 j μ⟩
  have matrix_linear_mem_lem_2754 : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have h_step_hyp_51692 : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have h_integrable_hyp_118 : ∀ i j, Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ)) (zmodDef_38 p) :=
    fun i j => integrable_eq_of_measurable_lem_6 (convexMeasureDef_726 i j) (h_measurable_hyp_98 i j) (CardStruct150 i j) (h_exists_hyp_386 i j)
  have h_integrable_hyp_44 : ∀ i j, Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ) *
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (zmodDef_38 p) :=
    fun i j => integrable_eq_of_measurable_lem_6 (h_measurable_hyp_98 i j) matrix_linear_mem_lem_2754 (h_exists_hyp_386 i j) h_step_hyp_51692
  have h_integrable_hyp_154 : ∀ i j, Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ)) (zmodDef_38 p) :=
    fun i j => integrable_eq_of_measurable_lem_6 (h_measurable_hyp_98 i j) (h_measurable_hyp_98 i j) (h_exists_hyp_386 i j) (h_exists_hyp_386 i j)
  have matrix_linear_exists_lem_288 : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ)) -
      2 * (ConvexMeasureNs188.rho r i * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ matrix_linear_eq_lem_80 p
    swap
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hm]
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hm]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rcases hb01 j μ with h0 | h1
    · rw [Finset.sum_congr rfl (g := fun i => (-(6 * (a : ℝ) * (c j μ : ℝ) * ((μ.toNNReal : ℝ≥0) : ℝ))) * ConvexMeasureNs188.rho r i)
        (fun i _ => by
          simp only [h_step_hyp_45236, h_step_hyp_20824, h0, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
            NNReal.coe_zero]
          ring), ← Finset.mul_sum, sum_mem_lem_1678, mul_zero]
    · obtain ⟨-, h_step_hyp_23764, h_step_hyp_38966⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
      have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
      have hμ0 : 0 ≤ μ := ha'.le.trans h_step_hyp_23764
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      have hic : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast hi
      have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have h_le_hyp_10326 : -((r : ℝ) / 2) ≤ ConvexMeasureNs188.rho r i := by simp only [ConvexMeasureNs188.rho]; linarith
      have core_arithmetic_exists_lem_758 : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have schemes_curves_mem_lem_272 : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := by positivity
        linarith
      have hnn : 0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ConvexMeasureNs188.rho r i := by
        nlinarith [mul_nonneg core_arithmetic_exists_lem_758 (show 0 ≤ ConvexMeasureNs188.rho r i + (r : ℝ) / 2 by linarith),
          mul_nonneg (sub_nonneg.2 schemes_curves_mem_lem_272) (show (0 : ℝ) ≤ r by positivity)]
      have hk : 3 * (a : ℝ) * (1 - 2 * μ / (3 * a)) = 3 * a - 2 * μ := by
        field_simp
      simp only [h_step_hyp_45236, h_step_hyp_20824, ht, h1, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
        NNReal.coe_one, Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hμ0, Nat.cast_sub hi]
      simp only [ConvexMeasureNs188.rho] at hk ⊢
      linear_combination (-(3 * (a : ℝ) * ((c j μ : ℝ) + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) *
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * 1)) * ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * hk
  have hL : 3 * primeSumPrimeDef p n K MatrixLinearNs1982 - sumPrimeDef_10 p n MatrixLinearNs1982 = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ)) -
      2 * (ConvexMeasureNs188.rho r i * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂zmodDef_38 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ)) -
        2 * (ConvexMeasureNs188.rho r i * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂zmodDef_38 p =
        ∑ i : Fin (r + 1), (3 * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (K i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j)) -
          2 * (ConvexMeasureNs188.rho r i * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ : ℝ => μ.toNNReal))) := fun j => by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub ((h_integrable_hyp_118 i j).const_mul 3) (((h_integrable_hyp_44 i j).const_mul (ConvexMeasureNs188.rho r i)).const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact ((h_integrable_hyp_118 i j).const_mul 3).sub (((h_integrable_hyp_44 i j).const_mul (ConvexMeasureNs188.rho r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold primeSumPrimeDef sumPrimeDef_10 AnalyticZeroFree.Cone.matrixMatrixDef_4
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hR : primeSumPrimeDef p n MatrixLinearNs1982 MatrixLinearNs1982 = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ) ∂zmodDef_38 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j) μ : ℝ) ∂zmodDef_38 p =
        ∑ i : Fin (r + 1), primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (MatrixLinearNs1982 i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact h_integrable_hyp_154 i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => matrix_linear_exists_lem_288 j μ)

end ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs292
