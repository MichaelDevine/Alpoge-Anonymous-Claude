module

public import Proofs.CoreArithmetic.CoreArithmeticNs134LogLe1558

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem abs_le_lem_1092 (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ k)
    nlinarith

theorem log_abs_le_lem_138 (a b : ℕ) : 0 ≤ Real.log (2 * ((a : ℝ) * b)) := by
  have h : (2 * ((a : ℝ) * b)) = ((2 * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem log_le_lem_1478 (H a b : ℕ) : 0 ≤ Real.log (2 * (H : ℝ) * ((a : ℝ) * b)) := by
  have h : (2 * (H : ℝ) * ((a : ℝ) * b)) = ((2 * H * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem convex_measure_eq_lem_7152 {C : ℝ} (hC : 920 ≤ C) : d.IsLogCoprimeAbsLePred C := by
  intro k E R p ν hR hc hp hν
  obtain ⟨𝔓, hd, h_step_hyp_63464⟩ := log_prime_le_of_coprime_lem_4 E hc hp
  have hdisj : ∀ v, Disjoint (𝔓 v) ν.supp := fun v =>
    Finset.disjoint_left.mpr fun ℓ h1 h2 => hν ℓ h2 v ((h_step_hyp_63464 v).1 ℓ h1)
  have hL : 0 ≤ Real.log (2 * (E.H : ℝ)) := log_le_lem_1010 E.H
  have h_step_hyp_43416 : E.PolynomialRingsNs1248 = k * R := sum_le_lem_550 E hR
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R := by exact_mod_cast h_step_hyp_43416
  have hpe := log_le_lem_1248 d (le_refl 200) E p ν 𝔓 hc hp hd hdisj
  have hg := log_sum_le_lem_52 d E ν
  rw [Finset.sum_neg_distrib] at hg
  have hfc : norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 ≤ E.PolynomialRingsNs1248 := WittSubspaceNs838.matrix_linear_le_lem_668 (WittSubspaceNs838.convex_measure_eq_lem_882 E hp)
  have deriv_card_coeff_prop_lem : ∀ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 ≤ R := fun v => by
    have := WittSubspaceNs838.matrix_linear_le_lem_668 (E.int v); rwa [hR v] at this
  have hnn : ∀ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 ≤ R * (k * R) := fun v => by
    rw [← h_eq_hyp_1778]; exact mul_le_mul (deriv_card_coeff_prop_lem v) hfc dist_nonneg (Nat.cast_nonneg _)
  have h_eq_hyp_1620 : ∑ v, ∑ ℓ ∈ 𝔓 v, A.padicValLogPrimeDef ℓ (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) ≤
      ∑ v, A.wittSubspaceDef_534 (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) +
        k * (k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := by
    have : ∀ v, ∑ ℓ ∈ 𝔓 v, A.padicValLogPrimeDef ℓ (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) ≤
        A.wittSubspaceDef_534 (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) + k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R)) := by
      intro v
      have h1 := (h_step_hyp_63464 v).2.2 (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v)
      have h3 : 0 ≤ (k : ℝ) * (2 * Real.log (2 * (E.H : ℝ))) := by positivity
      have := mul_le_mul_of_nonneg_left (hnn v) h3
      linarith
    calc _ ≤ ∑ v, (A.wittSubspaceDef_534 (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) +
          k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := Finset.sum_le_sum fun v _ => this v
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := log_le_lem_1558 hC k R E.H (fun h => by rw [← h_step_hyp_43416] at h; exact CoreArithmeticFieldNs48.convex_measure_eq_zero_lem_708 E h)
  have val_fld_5822 := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_abs_le_lem_138 k R)
  have val_fld_6406 := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_le_lem_1478 E.H k R)
  rw [h_eq_hyp_1778] at hpe hg
  refine ⟨?_, fun v => ?_, fun v₀ hv₀ hlt => ?_⟩
  · have mid := sum_le_lem_1400 E hp hR (ht p) (ln := fun v => padicValLogSumDef_2 (𝔓 v) (E.u v p))
      (δ := fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (le_max_right _ _) (by positivity))
      (fun v => by
        have h1 := (h_step_hyp_63464 v).2.1
        have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith)
    beta_reduce at mid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_eq_hyp_1778] at mid
    linarith [hpe.1]
  · have hu := WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hp v
    have h1 := MatrixLinearNs110.log_abs_le_lem_176 hu (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v)
    have h2 := log_abs_le_of_coprime_lem E hc hp v
    have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 := mul_nonneg dist_nonneg dist_nonneg
    have h3 := mul_le_mul_of_nonneg_right h2 core_arithmetic_le_lem_1142
    have h5 := mul_le_mul_of_nonneg_left (hnn v) hL
    have core_arithmetic_eq_lem_23628 : (k : ℝ) * (R ^ 2 * Real.log (2 * (E.H : ℝ))) ≤ (k : ℝ) ^ 3 * (R ^ 2 * Real.log (2 * (E.H : ℝ))) :=
      mul_le_mul_of_nonneg_right (abs_le_lem_1092 k) (by positivity)
    have h7 := le_abs_self (A.wittSubspaceDef_534 (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v))
    have val_fld_5644 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * (E.H : ℝ)) := by positivity
    nlinarith
  · have hu0 : E.u v₀ p = p.1 := by simp [WittSubspaceNs624.u, hv₀]
    have hp1 : p.1 ≠ 0 := hu0 ▸ WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hp v₀
    have hp2 : p.2 ≠ 0 := by
      intro h; rw [h] at hlt; simp at hlt
    have h_eq_hyp_7622 : ht p = Real.log |(p.2 : ℝ)| := WittSubspaceNs838.log_abs_eq_lem_34 hlt
    have h_le_hyp_5122 : Real.log |((p.2 / p.1 : ℚ) : ℝ)| = Real.log |(p.2 : ℝ)| - Real.log |(p.1 : ℝ)| := by
      push_cast
      rw [abs_div, Real.log_div (abs_ne_zero.mpr (by exact_mod_cast hp2)) (abs_ne_zero.mpr (by exact_mod_cast hp1))]
    have mid := sum_le_lem_1400 E hp hR (ht  p)
      (ln := fun v => padicValLogSumDef_2 (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (δ := fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (by split_ifs <;> simp) (by positivity))
      (fun v => by
        have h1 := (h_step_hyp_63464 v).2.1
        by_cases core_arithmetic_eq_lem_15176 : v = v₀
        · subst core_arithmetic_eq_lem_15176
          simp only [ne_eq, eq_self_iff_true, not_true_eq_false, ite_true, ite_false]
          have h_eq_hyp_8490 : Real.log |(E.u v p : ℝ)| = Real.log |(p.1 : ℝ)| := by rw [hu0]
          linarith
        · have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
          simp only [ne_eq, core_arithmetic_eq_lem_15176, not_false_eq_true, if_true, if_false]
          linarith)
    beta_reduce at mid
    have hsum : ∑ v, ((E.R v : ℝ) - (E.z v).integrable_integral_eq_of_tendsto_lem) *
        (padicValLogSumDef_2 (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0) =
        ∑ v, ((E.R v : ℝ) - (E.z v).integrable_integral_eq_of_tendsto_lem) * padicValLogSumDef_2 (𝔓 v) (E.u v p) +
          ((E.R v₀ : ℝ) - (E.z v₀).integrable_integral_eq_of_tendsto_lem) * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      h_eq_hyp_1778] at mid
    have h_eq_hyp_7342 := hpe.2 v₀ hv₀ hlt
    have hb : d.logAbsSumDef_2 (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v₀) E.PolynomialRingsNs1248 (E.R v₀) (p.2 / p.1) =
        d.logAbsSumDef_2 (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v₀) (k * R) R (p.2 / p.1) := by rw [h_step_hyp_43416, hR v₀]
    rw [hb] at h_eq_hyp_7342
    rw [Finset.sum_filter]
    linarith

end AnalyticZeroFree.CoreArithmeticNs134
