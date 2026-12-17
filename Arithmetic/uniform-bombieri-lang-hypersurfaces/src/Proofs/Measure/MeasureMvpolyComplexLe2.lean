import Proofs.Measure.MeasureMvpolyComplexLe4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace MeasureMvpolyNs11

private theorem le_of_dist_lem_23 {n : ℕ} {ξ w : AuxStruct22 n} (hw : w ∈ ball ξ 2) :
    1 + aux_sym_1914 w ≤ (8 * n + 2) * (1 + aux_sym_1914 ξ) := by
  have h1 := aux_le_lem_8518 ξ (w - ξ)
  have h2 := norm_le_lem_320 (w - ξ)
  have h3 : ‖w - ξ‖ ^ 2 ≤ 2 ^ 2 := by
    gcongr
    exact (mem_ball_iff_norm.1 hw).le
  rw [add_sub_cancel] at h1
  rw [Fintype.card_fin] at h2
  have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [aux_sym_6697 ξ, mul_nonneg h4 (aux_sym_6697 ξ), mul_le_mul_of_nonneg_left h3 h4]

theorem mvpoly_norm_le_of_complex_lem_7 {n : ℕ} (Δ : MvPolynomial (Fin n) ℂ) : ∃ K > (0 : ℝ), ∀ ξ ζ : AuxStruct22 n, ‖ζ - ξ‖ ≤ 1 →
    ‖MvPolynomial.eval ζ Δ - MvPolynomial.eval ξ Δ‖ ≤ K * (1 + aux_sym_1914 ξ) ^ Δ.totalDegree * ‖ζ - ξ‖ := by
  obtain ⟨C, hC, hb⟩ := norm_eval_le_of_complex_lem Δ
  refine ⟨C * (8 * n + 2) ^ Δ.totalDegree, by positivity, fun ξ ζ hζ => ?_⟩
  have key : ∀ w ∈ ball ξ 2,
      ‖MvPolynomial.eval w Δ‖ ≤ C * (8 * n + 2) ^ Δ.totalDegree * (1 + aux_sym_1914 ξ) ^ Δ.totalDegree := by
    intro w hw
    rw [mul_assoc, ← mul_pow]
    refine (hb w).trans ?_
    have h0 := lt_of_complex_lem_25 w
    gcongr
    exact le_of_dist_lem_23 hw
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (c := ξ) (z := ζ) (R₁ := 2)
    (R₂ := 2 * (C * (8 * n + 2) ^ Δ.totalDegree * (1 + aux_sym_1914 ξ) ^ Δ.totalDegree))
    (complex_deriv_of_mvpoly_lem_6 Δ).differentiableOn (fun w hw => by
      rw [mem_closedBall_iff_norm]
      linarith [norm_sub_le (MvPolynomial.eval w Δ) (MvPolynomial.eval ξ Δ), key w hw,
        key ξ (mem_ball_self two_pos)]) (mem_ball_iff_norm.2 (by linarith))
  simpa [dist_eq_norm] using h

end MeasureMvpolyNs11

theorem aux_lem_14969 : AuxNs4035 := by
  intro n Δ
  obtain ⟨C, hC, hb⟩ := norm_eval_le_of_complex_lem Δ
  obtain ⟨K, hK, hL⟩ := MeasureMvpolyNs11.mvpoly_norm_le_of_complex_lem_7 Δ
  refine ⟨min C⁻¹ (2 * K)⁻¹, by positivity, fun ξ => ?_⟩
  have hN : 0 < (1 + aux_sym_1914 ξ) ^ Δ.totalDegree := pow_pos (lt_of_complex_lem_25 ξ) _
  have h1 : min C⁻¹ (2 * K)⁻¹ * ‖MvPolynomial.eval ξ Δ‖ ≤ (1 + aux_sym_1914 ξ) ^ Δ.totalDegree :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ((inv_mul_le_iff₀ hC).2 (hb ξ))
  refine ⟨h1, fun ζ hζ => ?_⟩
  rw [mem_closedBall_iff_norm] at hζ
  have h2 := hL ξ ζ (hζ.trans ((div_le_one hN).2 h1))
  have h3 := ((le_div_iff₀ hN).1 hζ).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  rw [le_inv_mul_iff₀ (by positivity)] at h3
  linarith

end aux_sym_5167.aux_sym_7962.AuxNs362
