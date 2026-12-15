module

public import Proofs.ConvexMeasure.ConvexMeasureNs1450NormAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1450ExpNormLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSumProdEq

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs1450

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

private theorem abs_le_lem_1922 {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ}
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) : ∃ M : ℝ, ∀ u ∈ Set.Icc 0 T, |F u| ≤ M := by
  refine ⟨|F 0| + (eVariationOn F (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
  have h0 : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have h1 := eVariationOn.edist_le F hu h0
  have h2 : dist (F u) (F 0) ≤ (eVariationOn F (Set.Icc 0 T)).toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hbv h1
  rw [Real.dist_eq] at h2
  have := abs_sub_abs_le_abs_sub (F u) (F 0)
  linarith

private theorem log_abs_le_lem_120 (t : ℝ) : Real.log (2 + |t|) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have ht : 0 ≤ |t| := abs_nonneg t
  have h1 := Real.log_le_rpow_div (x := 2 + |t|) (by positivity) (by norm_num : (0:ℝ) < 1 / 2)
  have h2 : (2 + |t|) ^ (1 / 2 : ℝ) ≤ (2 * (1 + |t|)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
  have h3 : (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    calc (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : 0 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := by positivity
  have h5 : (2 + |t|) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (2 + |t|) ^ (1 / 2 : ℝ) := by ring
  rw [h5] at h1
  calc Real.log (2 + |t|) ≤ 2 * (2 + |t|) ^ (1 / 2 : ℝ) := h1
    _ ≤ 2 * ((2:ℝ) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (1 / 2 : ℝ)) := by linarith
    _ ≤ 2 * (2 * (1 + |t|) ^ (1 / 2 : ℝ)) := by nlinarith [mul_le_mul_of_nonneg_right h3 h4]
    _ = 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by ring

theorem convex_measure_eq_of_integrable_lem_20 (D : ConvexMeasureNs50 sh) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : IsSuppSubsetPred4 T F) (σ : G) (k : D.idx) {c : ℝ}
    (hc0 : 1 / 2 + δ ≤ c) (hc1 : c ≤ 2) :
    Integrable fun t : ℝ =>
      sumDef_638 T F σ (c - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (c + t * I) := by
  set a : ℝ := c - (1 / 2 + δ) with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have matrix_linear_eq_lem_2406 : a ≤ 2 := by rw [ha]; linarith
  have hz : ∀ t : ℝ, (c : ℂ) - (1 / 2 + δ) + t * I = (a : ℂ) + t * I := by
    intro t; rw [ha]; push_cast; ring
  have h_exists_hyp_268 := fun τ => norm_abs_le_of_measurable_lem hT (hF τ).1 (hF τ).2.1 (-2) 2
  choose MatrixLinearNs1998 h_eq_hyp_7304 using h_exists_hyp_268
  obtain ⟨CoreArithmeticNs2082, -, hL⟩ := D.artin_galois_prop_of_galois_matrix_lem
  set S : ℝ := ∑ τ : G, MatrixLinearNs1998 (σ * τ) * MatrixLinearNs1998 τ with hS
  have hP : ∀ t : ℝ, ‖sumDef_638 T F σ (c - (1 / 2 + δ) + t * I)‖ ≤ S / (1 + |t|) ^ 2 := by
    intro t
    rw [hz t]
    unfold sumDef_638
    rw [hS, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    rw [norm_mul]
    have h1 := h_eq_hyp_7304 (σ * τ) a t (by linarith) matrix_linear_eq_lem_2406
    have h2 := h_eq_hyp_7304 τ (-a) (-t) (by linarith) (by linarith)
    have hneg : -((a : ℂ) + t * I) = ((-a : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [← hneg, abs_neg] at h2
    have hpos : 0 < 1 + |t| := by positivity
    calc ‖integralDef_12 T (F (σ * τ)) (a + t * I)‖ * ‖integralDef_12 T (F τ) (-(a + t * I))‖
        ≤ MatrixLinearNs1998 (σ * τ) / (1 + |t|) * (MatrixLinearNs1998 τ / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = MatrixLinearNs1998 (σ * τ) * MatrixLinearNs1998 τ / (1 + |t|) ^ 2 := by field_simp
  have h_eq_hyp_8506 : ∀ t : ℝ, ‖logDeriv (D.fn k) (c + t * I)‖ ≤ CoreArithmeticNs2082 * Real.log (2 + |t|) / δ := by
    intro t
    have core_arithmetic_eq_of_has_deriv_lem_2 : ((c : ℂ) + t * I).re = c := by simp
    have core_arithmetic_eq_of_has_deriv_lem : ((c : ℂ) + t * I).im = t := by simp
    have := hL k δ (c + t * I) hδ (by linarith) (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; exact hc0) (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; linarith)
    rwa [core_arithmetic_eq_of_has_deriv_lem] at this
  have hLc : ∀ τ, Continuous (integralDef_12 T (F τ)) := by
    intro τ
    obtain ⟨M, hM⟩ := abs_le_lem_1922 hT.le (hF τ).2.1
    exact (diff_prop_of_measurable_abs_lem hT.le (hF τ).1 hM).continuous
  have deriv_card_coeff_prop_lem : Continuous (fun t : ℝ => (c : ℂ) - (1 / 2 + δ) + t * I) := by fun_prop
  have hPc : Continuous (fun t : ℝ => sumDef_638 T F σ (c - (1 / 2 + δ) + t * I)) := by
    unfold sumDef_638
    exact continuous_finsetSum _ fun τ _ => ((hLc _).comp deriv_card_coeff_prop_lem).mul ((hLc _).comp deriv_card_coeff_prop_lem.neg)
  have h_log_supp_eq_hyp : Measurable (fun t : ℝ => logDeriv (D.fn k) (c + t * I)) := by
    have h1 : Measurable (logDeriv (D.fn k)) := by
      unfold logDeriv
      exact (measurable_deriv _).div (D.poly_nat_deg_le_of_diff_norm_lem k).continuous.measurable
    exact h1.comp (by fun_prop : Continuous (fun t : ℝ => (c : ℂ) + t * I)).measurable
  have hg : Integrable (fun t : ℝ => 4 * |S| * |CoreArithmeticNs2082| / δ * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine hg.mono' (hPc.aestronglyMeasurable.mul h_log_supp_eq_hyp.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  have hx : 0 < 1 + |t| := by positivity
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hxr : (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hx]
    norm_num
  have hS' : S / (1 + |t|) ^ 2 ≤ |S| / (1 + |t|) ^ 2 :=
    div_le_div_of_nonneg_right (le_abs_self S) (by positivity)
  have h_log_hyp_82 : CoreArithmeticNs2082 * Real.log (2 + |t|) / δ ≤ |CoreArithmeticNs2082| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) / δ := by
    apply div_le_div_of_nonneg_right _ hδ.le
    calc CoreArithmeticNs2082 * Real.log (2 + |t|) ≤ |CoreArithmeticNs2082| * Real.log (2 + |t|) :=
          mul_le_mul_of_nonneg_right (le_abs_self CoreArithmeticNs2082) h_log_le_hyp_998
      _ ≤ |CoreArithmeticNs2082| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (log_abs_le_lem_120 t) (abs_nonneg CoreArithmeticNs2082)
  rw [norm_mul, Real.norm_eq_abs t]
  calc ‖sumDef_638 T F σ (c - (1 / 2 + δ) + t * I)‖ * ‖logDeriv (D.fn k) (c + t * I)‖
      ≤ S / (1 + |t|) ^ 2 * (CoreArithmeticNs2082 * Real.log (2 + |t|) / δ) :=
        mul_le_mul (hP t) (h_eq_hyp_8506 t) (norm_nonneg _) ((norm_nonneg _).trans (hP t))
    _ ≤ |S| / (1 + |t|) ^ 2 * (|CoreArithmeticNs2082| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) / δ) :=
        mul_le_mul hS' h_log_hyp_82 ((norm_nonneg _).trans (h_eq_hyp_8506 t)) (by positivity)
    _ = 4 * |S| * |CoreArithmeticNs2082| / δ * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2) := by ring
    _ = 4 * |S| * |CoreArithmeticNs2082| / δ * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by rw [hxr]

end ArtinDedekindLSeries.ConvexMeasureNs1450
