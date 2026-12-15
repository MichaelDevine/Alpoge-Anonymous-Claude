import Proofs.PolynomialRings.MatrixLinearNs116MvpolyPolyExistsPart2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1314

theorem log_abs_le_lem {ι : Type} [Fintype ι] {v w : ι → ℂ} (hw : 0 < matrixNormSumDef w) (h : 16 * matrixNormSumDef (v - w) ≤ matrixNormSumDef w) :
    |Real.log (matrixNormSumDef v) - Real.log (matrixNormSumDef w)| ≤ 1 := by
  have h1 : matrixNormSumDef v ≤ 2 * matrixNormSumDef w + 2 * matrixNormSumDef (v - w) := by simpa using polynomial_rings_le_lem_1558 w (v - w)
  have h2 : matrixNormSumDef w ≤ 2 * matrixNormSumDef v + 2 * matrixNormSumDef (v - w) := by
    have e : matrixNormSumDef ((-1 : ℂ) • (v - w)) = matrixNormSumDef (v - w) := by simp only [norm_le_lem_182, norm_neg, norm_one, one_pow, one_mul]
    simpa [← e] using polynomial_rings_le_lem_1558 v ((-1 : ℂ) • (v - w))
  have core_arithmetic_eq_lem_15176 : 0 < matrixNormSumDef v := by linarith
  have he := Real.exp_one_gt_d9
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ 5 / 2 * y → Real.log x - Real.log y ≤ 1 := fun {x y} hx hy hxy => by
    rw [← Real.log_div hx.ne' hy.ne', Real.log_le_iff_le_exp (div_pos hx hy), div_le_iff₀ hy]
    nlinarith
  rw [abs_le]
  exact ⟨by linarith [key hw core_arithmetic_eq_lem_15176 (by linarith)], key core_arithmetic_eq_lem_15176 hw (by linarith)⟩

end ConvexMeasureNs1314

theorem convex_measure_eq_lem_3560 : IsPolynomialRingsEqPred650 := by
  rintro - sh abelian_heights_eq_lem_3072 fl n X _ U B hU ⟨k, W, hW, hB⟩
  obtain ⟨a, A, hA, ha⟩ := polynomial_rings_exists_lem_600 fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, c, hc, C, hC, hb⟩ := norm_exists_lem_104 sh abelian_heights_eq_lem_3072 hU hW
  obtain ⟨K, hK, h_le_hyp_2772⟩ := polynomial_rings_exists_lem_504 U.Δ (a := 1) (b := a + 1 + b) (by omega)
  obtain ⟨L, hL, h_le_hyp_10150⟩ := polynomial_rings_exists_lem_504 U.Δ (a := a) (b := (a + 1) * 2) (by omega)
  set M : ℝ := 16 * k * C ^ 2 * L * A with hM
  have prop_fld_1538 : 0 ≤ M := by positivity
  obtain ⟨d, hd, hdc, h_dvd_hyp_248⟩ : ∃ d : ℝ, 0 < d ∧ d * K ≤ c ∧ d * (M + 1) ≤ 1 :=
    ⟨min (c / K) (1 / (M + 1)), by positivity, (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨a + 1 + b, d, hd, fun ξ r σ hσ hr ζ hζ => ?_⟩
  change r ≤ d * artin_galois_eq_lem_56 U.Δ ξ ^ (a + 1 + b) at hr
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  obtain ⟨h_step_hyp_19726, h_step_hyp_52536⟩ := hσ.2.2 ξ hξ
  have hρ : 0 < artin_galois_eq_lem_56 U.Δ ξ := (mvpoly_poly_norm_iff_lem _ _).2 (h_step_hyp_52536 ▸ hU.2.1 _ h_step_hyp_19726)
  have hrc : r ≤ c * artin_galois_eq_lem_56 U.Δ ξ := by
    calc r ≤ d * (K * artin_galois_eq_lem_56 U.Δ ξ ^ 1) := hr.trans (mul_le_mul_of_nonneg_left (h_le_hyp_2772 ξ) hd.le)
      _ = d * K * artin_galois_eq_lem_56 U.Δ ξ := by ring
      _ ≤ c * artin_galois_eq_lem_56 U.Δ ξ := by gcongr
  have hdiff : ‖(fun i => W i (σ ζ)) - fun i => W i (σ ξ)‖ ≤ C * d * artin_galois_eq_lem_56 U.Δ ξ ^ (a + 1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine le_of_mul_le_mul_left ((hb ξ r σ hσ hrc i ζ hζ).trans ?_) (pow_pos hρ b)
    calc C * ‖ζ - ξ‖ ≤ C * (d * artin_galois_eq_lem_56 U.Δ ξ ^ (a + 1 + b)) := by
          gcongr
          exact (mem_ball_iff_norm.1 hζ).le.trans hr
      _ = _ := by ring
  rw [(hB _ h_step_hyp_19726).2, (hB _ (hσ.2.2 ζ hζ).1).2]
  have hpos := (hB _ h_step_hyp_19726).1
  refine ConvexMeasureNs1314.log_abs_le_lem hpos ?_
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : artin_galois_eq_lem_56 U.Δ ξ ^ a ≤ A * cont_measurable_norm_eq_lem W (σ ξ) := by simpa only [h_step_hyp_52536] using ha _ h_step_hyp_19726
  have h_diff_on_diff_hyp_6 : d ^ 2 * M ≤ 1 := by nlinarith [mul_nonneg hd.le prop_fld_1538]
  calc 16 * matrixNormSumDef ((fun i => W i (σ ζ)) - fun i => W i (σ ξ))
      ≤ 16 * (k * (C * d * artin_galois_eq_lem_56 U.Δ ξ ^ (a + 1)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le_lem_158 _).trans ?_) (by norm_num)
        rw [Fintype.card_fin]
        gcongr
    _ = 16 * k * C ^ 2 * d ^ 2 * artin_galois_eq_lem_56 U.Δ ξ ^ ((a + 1) * 2) := by ring
    _ ≤ 16 * k * C ^ 2 * d ^ 2 * (L * (A * cont_measurable_norm_eq_lem W (σ ξ))) := by
        gcongr
        exact (h_le_hyp_10150 ξ).trans (by gcongr)
    _ = d ^ 2 * M * cont_measurable_norm_eq_lem W (σ ξ) := by ring
    _ ≤ cont_measurable_norm_eq_lem W (σ ξ) := mul_le_of_le_one_left hpos.le h_diff_on_diff_hyp_6

end Arithmetic2.MilnorWood.MatrixLinearNs116
