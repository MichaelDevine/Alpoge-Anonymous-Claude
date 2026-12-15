module

public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs2016
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

theorem disjoint_le_lem_14 (g : CoreArithmeticNs2422) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.absDef_114 i) (g.absDef_114 j) := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (g.absDef_114 a) (g.absDef_114 b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro μ ha hb
    have h1 : μ ≤ g.β * Real.exp ((a + 1) * g.η) := ha.2
    have h2 : g.β * Real.exp (b * g.η) < μ := hb.1
    have h3 : ((a : ℝ) + 1) * g.η ≤ b * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.val_fld_6058.le
    have h4 : g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) g.val_fld_5168.le
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact key h
  · exact (key h).symm

theorem convex_measure_le_lem_912 (g : CoreArithmeticNs2422) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) (μ : ℝ) : absSumZmodDef g f μ ≤ n := by
  classical
  unfold absSumZmodDef
  by_cases h : ∃ i ∈ Finset.range g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => if_neg fun h_log_height_le_hyp_6 =>
      Set.disjoint_left.1 (disjoint_le_lem_14 g hji) h_log_height_le_hyp_6 hμ]
    rw [if_pos hμ]
    exact hf i
  · push_neg at h
    rw [Finset.sum_eq_zero fun i hi => if_neg (h i hi)]
    exact Nat.zero_le n

theorem measurable_ne_zero_lem (g : CoreArithmeticNs2422) (f : ℕ → ℕ) : Measurable (absSumZmodDef g f) := by
  unfold absSumZmodDef
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (by exact measurableSet_Ioc) measurable_const measurable_const

theorem convex_measure_eq_zero_lem_1010 (g : CoreArithmeticNs2422) {f : ℕ → ℕ} {U : Set ℝ} (ht : ∀ i, f i ≠ 0 → g.absDef_114 i ⊆ U) {μ : ℝ}
    (hμ : μ ∉ U) : absSumZmodDef g f μ = 0 := by
  classical
  unfold absSumZmodDef
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h_step_hyp_31552 : μ ∈ g.absDef_114 i
  · rw [if_pos h_step_hyp_31552]
    by_contra hfi
    exact hμ (ht i hfi h_step_hyp_31552)
  · exact if_neg h_step_hyp_31552

theorem log_exp_le_lem_136 (g : CoreArithmeticNs2422) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.absDef_114 i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.val_fld_5168
  nlinarith [g.val_fld_6058]

theorem convex_measure_le_of_log_exp_lem_4 (h_le_hyp_7960 : AnalyticZeroFree.IsConvexMeasureIffPred8) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} (hc : 2 ≤ c) (hW : ArtinGaloisNs1314 c sc g sc.T)
    {Θ : ℝ} {r : ℕ}
    (h_le_hyp_2382 : (r : ℝ) ≤ Θ) (prop_fld_1586 : Θ ≤ sc.T) (h_le_hyp_15186 : sc.n * Real.log sc.Y ≤ Θ) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K) (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)))
    {f : ℕ → ℕ} (hf : ∀ i, f i ≤ sc.n)
    (ht : ∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) :
    (sc.n : ℝ) ≤ Θ ∧ 0 < ϖ ∧ ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ IsSaturated.CoreArithmeticNs2290 P sc.n ϖ (absSumZmodDef g f) ∧
      ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
  obtain ⟨_, h_log_le_hyp_678, h_mem_hyp_3552, hlo, _, h_step_hyp_57014, h_step_hyp_14172, _⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_hyp_1696 := g.val_fld_5168
  have h_lt_hyp_1032 := g.val_fld_6058
  have val_fld_6406 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
  have hβ : sc.T ^ 2 ≤ g.β := val_fld_6406.trans h_mem_hyp_3552
  have val_fld_1524 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := by linarith
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_exp_hyp_66 : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ h_le_hyp_5008 hc).trans hlo
  have hx : (10000 : ℝ) ≤ g.β * sc.T := by
    have : g.β ≤ g.β * sc.T := le_mul_of_one_le_right h_ne_zero_hyp_1696.le val_fld_5822
    linarith
  have hxx : g.β * sc.T ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by linarith) h_le_hyp_5008
  have h_step_hyp_20156 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_hyp_2972
  have h_lt_hyp_416 : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := by
    intro P hP
    have h1 : ⌊sc.lo⌋₊ < (P : ℕ) := (h_step_hyp_14172 P hP).1
    have h2 : ((⌊sc.lo⌋₊ : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [← h_step_hyp_57014] at h2
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hS
  have hY : sc.lo < sc.Y := (h_lt_hyp_416 P₀ hP₀).trans_le (sc.computable_exists_lem_38 P₀ hP₀).2
  have h_log_hyp_74 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hn : (sc.n : ℝ) ≤ Θ := by
    have h0 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h_log_hyp_74 h0
    linarith
  have h_step_hyp_35004 : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by rw [hϖ]; positivity
  have h_le_hyp_5310 : i₀ ≤ g.K := le_trans (Nat.le_add_right _ _) hK
  have h_exp_le_hyp_136 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) h_log_le_hyp_678
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_5310) h_lt_hyp_1032.le
  have h_step_hyp_34514 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
    intro i hfi
    have hmem := (ht i hfi).2 (log_exp_le_lem_136 g i)
    rw [hϖ] at hmem
    obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, mvpoly_poly_ideal_exists_lem_42⟩ := hmem
    have hsplit : Real.exp ((i + 1) * g.η) = Real.exp (((i : ℝ) + 1 - i₀) * g.η) * Real.exp (i₀ * g.η) := by
      rw [← Real.exp_add]
      ring_nf
    have h_step_hyp_4904 : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
    have h_step_hyp_35208 : 0 < g.β * Real.exp (i₀ * g.η) := mul_pos h_ne_zero_hyp_1696 h_step_hyp_4904
    constructor
    · by_contra hlt
      push_neg at hlt
      have h1 : ((i : ℝ) + 1 - i₀) * g.η ≤ 0 := by
        have : (i : ℝ) + 1 ≤ i₀ := by exact_mod_cast hlt
        nlinarith
      have h2 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) ≤ 1 := Real.exp_le_one_iff.2 h1
      rw [hsplit] at polynomial_rings_le_of_mvpoly_poly_lem_152
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h_step_hyp_4904.le) h_ne_zero_hyp_1696.le
      linarith
    · rw [hsplit] at mvpoly_poly_ideal_exists_lem_42
      have h1 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) < 2 := by
        by_contra IsSumExistsPred28
        push_neg at IsSumExistsPred28
        have := mul_le_mul_of_nonneg_right IsSumExistsPred28 h_step_hyp_35208.le
        linarith
      have h2 : ((i : ℝ) + 1 - i₀) * g.η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 h1
      have h3 : (i : ℝ) + 1 - i₀ < Real.log 2 / g.η := (lt_div_iff₀ h_lt_hyp_1032).2 h2
      have h4 : (i : ℝ) + 1 < i₀ + (⌈Real.log 2 / g.η⌉₊ : ℕ) := by
        have := Nat.le_ceil (Real.log 2 / g.η)
        linarith
      have h5 : i + 1 < i₀ + ⌈Real.log 2 / g.η⌉₊ := by exact_mod_cast h4
      omega
  have hIoo : ∀ P ∈ sc.ω.S, Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ Set.Ioo 1 ((P : ℕ) : ℝ) := by
    intro P hP μ hμ
    rw [hϖ] at hμ
    have hP := h_lt_hyp_416 P hP
    constructor
    · have : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_ne_zero_hyp_1696.le h_step_hyp_35004
      linarith [hμ.1]
    · have h1 := mul_le_mul_of_nonneg_left h_exp_le_hyp_136 h_ne_zero_hyp_1696.le
      have h2 : 8 / 5 * (g.β * sc.T) < (g.β * sc.T) ^ 2 := by nlinarith
      linarith [hμ.2]
  refine ⟨hn, h_ne_zero_hyp_1776, fun P hP => ⟨?_, ?_, h_step_hyp_34514⟩⟩
  · have h1 : ((r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [h_lt_hyp_416 P hP]
    exact_mod_cast h1
  · exact
      { measurable := measurable_ne_zero_lem g f
        le := convex_measure_le_lem_912 g hf
        prop_fld_1660 := fun μ hμ => convex_measure_eq_zero_lem_1010 g (fun i hfi => (ht i hfi).2) hμ
        val_fld_3798 := by
          rw [h_le_hyp_7960.1 P]
          exact hIoo P hP }

end ArtinDedekindLSeries.Full.ConvexMeasureNs2016
