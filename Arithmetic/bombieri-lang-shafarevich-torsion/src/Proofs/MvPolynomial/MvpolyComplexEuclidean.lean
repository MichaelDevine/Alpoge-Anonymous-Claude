import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly65
import Proofs.MvPolynomial.MvpolyMatrixDetLe4
set_option autoImplicit false

open MvPolynomial

namespace aux_sym_4033

theorem aux_lem_6325 : matrixDetLinIndepDef_8 → matrixDetComplexDef_66 := by
  intro gb n d r p c θ e l hm
  obtain ⟨a, K, hK, h⟩ := aux_sym_3740.aux_sym_8326 (e.φ l)
  refine ⟨a * p, p.factorial * (√(2 / c) * K) ^ (2 * p), fun F ξ R hF hξ hR hb => ?_⟩
  have hp : 0 < K * R ^ a := by positivity
  have k := aux_sym_3740.aux_sym_110 (p := p) (d := d) (fun v : Fin p → EuclideanSpace ℂ (Fin r × Fin r) => matrixDetComplexDef_69 v)
    (fun v M => (gb p _ v).2.2.1 M) (fun v B => (gb p _ v).2.2.2 B) (θ F) (finsetDef_141 n d) (fun α hα => aux_sym_3740.aux_sym_377 α hα)
    (val F (e.φ l)) (√(2 / c) * (K * R ^ a)) (by positivity) (fun η hη h1 => ?_) ξ hξ
  · refine k.trans (le_of_eq ?_)
    congr 1
    rw [← mul_assoc (√(2 / c)), mul_pow _ (R ^ a), ← pow_mul, mul_assoc (p.factorial : ℝ)]
    congr 3
    ring
  · by_cases hw : val F (e.φ l) = 0
    · rw [hw, norm_zero, zero_mul]; positivity
    · have hu : 0 < ‖val F (e.φ l)‖ := norm_pos_iff.2 hw
      have hs := hm.aux_sym_3636 (fun s => F + s • η) η 0 0 (‖val F (e.φ l)‖ / (K * R ^ a))
        (fun α s _ => (aux_sym_3740.aux_sym_215 F η α s).differentiableAt.differentiableWithinAt)
        (fun s hs => ⟨aux_sym_3740.hom hF hη s, fun k _ φ x _ hx => ?_⟩) (Metric.mem_ball_self (div_pos hu hp))
        (fun α => aux_sym_3740.aux_sym_215 F η α 0)
      · rw [zero_smul, add_zero] at hs
        exact aux_sym_3740.aux_sym_373 hm.pos hu hp hs
      · have h0 : val (F + s • η) (e.φ l) ≠ 0 := by
          have := h (fun α => F.coeff α) (fun α => η.coeff α) R hR hb h1 s (mem_ball_zero_iff.1 hs)
          rw [← aux_sym_3740.aux_decl_4] at this
          exact this
        exact aux_sym_3740.aux_lem_163 (F + s • η) _ h0 _ (e.cert ℂ _ (aux_sym_3740.hom hF hη s) l) k φ x hx

end aux_sym_4033
