import Proofs.PolynomialRings.SmoothHypersurfacesSuppAbsLe
import Proofs.MatrixLinear.MatrixLinearNs992SumZmodLe
set_option autoImplicit false

open MvPolynomial

namespace SmoothHypersurfaces

theorem core_arithmetic_eq_lem_4884 : IsLinIndepMatrixDetLePred → IsCoeffNormSumExistsPred := by
  intro gb n d r p c θ e l hm
  obtain ⟨a, K, hK, h⟩ := MatrixLinearNs992.matrix_linear_eq_lem_10600 (e.φ l)
  refine ⟨a * p, p.factorial * (√(2 / c) * K) ^ (2 * p), fun F ξ R hF hξ hR hb => ?_⟩
  have hp : 0 < K * R ^ a := by positivity
  have k := MatrixLinearNs992.sum_eq_lem_20 (p := p) (d := d) (fun v : Fin p → EuclideanSpace ℂ (Fin r × Fin r) => matrixDetDef_84 v)
    (fun v M => (gb p _ v).2.2.1 M) (fun v B => (gb p _ v).2.2.2 B) (θ F) (mvpolyPolyMatrixDef_40 n d) (fun α hα => MatrixLinearNs992.deg_ne_lem α hα)
    (val F (e.φ l)) (√(2 / c) * (K * R ^ a)) (by positivity) (fun η hη h1 => ?_) ξ hξ
  · refine k.trans (le_of_eq ?_)
    congr 1
    rw [← mul_assoc (√(2 / c)), mul_pow _ (R ^ a), ← pow_mul, mul_assoc (p.factorial : ℝ)]
    congr 3
    ring
  · by_cases hw : val F (e.φ l) = 0
    · rw [hw, norm_zero, zero_mul]; positivity
    · have hu : 0 < ‖val F (e.φ l)‖ := norm_pos_iff.2 hw
      have hs := hm.norm_le_of_diff_on_diff_lem_2 (fun s => F + s • η) η 0 0 (‖val F (e.φ l)‖ / (K * R ^ a))
        (fun α s _ => (MatrixLinearNs992.poly_eq_lem_2 F η α s).differentiableAt.differentiableWithinAt)
        (fun s hs => ⟨MatrixLinearNs992.hom hF hη s, fun k _ φ x _ hx => ?_⟩) (Metric.mem_ball_self (div_pos hu hp))
        (fun α => MatrixLinearNs992.poly_eq_lem_2 F η α 0)
      · rw [zero_smul, add_zero] at hs
        exact MatrixLinearNs992.abelian_heights_le_lem_14 hm.pos hu hp hs
      · have h0 : val (F + s • η) (e.φ l) ≠ 0 := by
          have := h (fun α => F.coeff α) (fun α => η.coeff α) R hR hb h1 s (mem_ball_zero_iff.1 hs)
          rw [← MatrixLinearNs992.mvpoly_poly_tot_deg_exists_lem] at this
          exact this
        exact MatrixLinearNs992.matrix_linear_prop_lem_10 (F + s • η) _ h0 _ (e.cert ℂ _ (MatrixLinearNs992.hom hF hη s) l) k φ x hx

end SmoothHypersurfaces
