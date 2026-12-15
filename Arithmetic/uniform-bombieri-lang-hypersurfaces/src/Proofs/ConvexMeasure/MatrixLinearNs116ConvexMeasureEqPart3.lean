import Proofs.PolynomialRings.MatrixLinearNs116MvpolyPolyExistsPart2
import Proofs.MatrixLinear.MatrixLinearNs116MatrixLinearNs454
import Proofs.ConvexMeasure.MatrixLinearNs116PolynomialRingsEqPart2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

theorem convex_measure_eq_lem_580 : IsCoreArithmeticEqPred640 := by
  intro combinatoricsGraphDef_234 sh abelian_heights_eq_lem_3072 h_step_hyp_2702 n X _ U ι _ B hU hB
  obtain ⟨a, ha, h_step_hyp_39804⟩ := MatrixLinearNs2664.abs_le_of_submodule_lem_6 h_step_hyp_2702 hU hB
  refine ⟨a * n, (U.Δ.totalDegree + 1) * (a * n * 2), fun φ hφ f hf => ?_⟩
  obtain ⟨c, hc, M, hM⟩ := h_step_hyp_39804 φ hφ
  obtain ⟨c₀, hc₀, _, -, val_fld_2332⟩ := mvpoly_poly_exists_lem_110 abelian_heights_eq_lem_3072 U.Δ
  obtain ⟨K, hK, deriv_coeff_nat_deg_le_lem_6⟩ := polynomial_rings_exists_lem_504 U.Δ ha
  obtain ⟨C, -, hC⟩ := MatrixLinearNs2664.exp_norm_exists_lem_10 combinatoricsGraphDef_234 hf M
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hb : 0 < min c (c₀ / K) := lt_min hc (div_pos hc₀ hK₀)
  refine ⟨schemes_curves_prop_of_matrix_lem_10 (core_arithmetic_eq_lem_24576 (mvpoly_poly_tot_deg_exists_lem_30 _) _) hf.1, fun x hx => by simp [hf.2.1 x hx],
    C / min c (c₀ / K) ^ (2 * n), fun x hx => ?_⟩
  have hρ := (mvpoly_poly_norm_iff_lem U.Δ (U.p x)).2 (hU.2.1 x hx)
  have hr : 0 < min c (c₀ / K) * artin_galois_eq_lem_56 U.Δ (U.p x) ^ a := mul_pos hb (pow_pos hρ a)
  have hle : min c (c₀ / K) * artin_galois_eq_lem_56 U.Δ (U.p x) ^ a ≤ c₀ * artin_galois_eq_lem_56 U.Δ (U.p x) :=
    calc _ ≤ c₀ / K * (K * artin_galois_eq_lem_56 U.Δ (U.p x) ^ 1) :=
          mul_le_mul (min_le_right _ _) (deriv_coeff_nat_deg_le_lem_6 _) (pow_pos hρ a).le (div_pos hc₀ hK₀).le
      _ = _ := by field_simp
  obtain ⟨σ, hσ, e⟩ := convex_measure_exists_of_mvpoly_poly_lem_4 sh hU isOpen_ball (convex_ball _ _)
    (fun ζ hζ => (val_fld_2332 _ ζ (ball_subset_ball hle hζ)).1) hx (mem_ball_self hr)
  have h := hC _ _ σ hr hσ fun ζ hζ => by
    have := hM _ _ σ hσ (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hρ a).le) ζ hζ
    linarith [(abs_le.1 this).2]
  rw [e] at h
  have hw := pow_pos (cont_lt_lem_10 (U.p x)) ((U.Δ.totalDegree + 1) * (a * n * 2))
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add, exp_eq_lem_40, norm_mul, norm_pow,
    mvpoly_poly_tot_deg_iff_lem_4, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _), ← mul_assoc]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h hw.le)
  generalize 1 + matrixNormSumDef (U.p x) = w
  ring

end Arithmetic2.MilnorWood.MatrixLinearNs116
