import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs5
import Proofs.Matrix.MatrixDetLinIndep

set_option autoImplicit false
namespace aux_sym_7646.aux_sym_1764
open Filter Topology aux_sym_4033 Matrix

theorem aux_sym_10745 {Ψ W : ℂ → ℝ} {h : ℂ → ℂ} {κ κ' : ℝ} (s : complexAnalyticEventuallyDef_2 Ψ 0 κ) (a : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0)
    (e : ∀ᶠ t in 𝓝 0, Ψ t = ‖h t‖ ^ 2 * W t) (l : κ' ≤ κ) : complexAnalyticEventuallyDef_2 W 0 κ' := by
  obtain ⟨g, C, aux_sym_4870, aux_sym_6713, hg⟩ := s
  have q : ∀ t, h t ≠ 0 → ∀ x, ‖h t‖ ^ 2 * Real.exp ((g t - 2 * (Complex.log (h t / h 0) + Real.log ‖h 0‖)).re + x) = Real.exp ((g t).re + x) := fun t n x => by
    rw [← Real.exp_log (norm_pos_iff.2 n), ← Real.exp_nat_mul, ← Real.exp_add, two_mul, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.log_re,
      Complex.ofReal_re, norm_div, Real.log_div (norm_ne_zero_iff.2 n) (norm_ne_zero_iff.2 h0)]
    congr 1
    push_cast
    ring
  refine ⟨fun t => g t - 2 * (Complex.log (h t / h 0) + Real.log ‖h 0‖), C, aux_sym_4870.sub (analyticAt_const.mul ((a.div_const.clog (by
    rw [div_self h0]; exact Complex.one_mem_slitPlane)).add analyticAt_const)), ?_, ?_⟩
  · have := q 0 h0 0
    rw [add_zero, add_zero, aux_sym_6713, e.self_of_nhds] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0)) this
  · filter_upwards [hg, e, a.continuousAt.eventually_ne h0] with t h1 h2 h3
    refine le_of_mul_le_mul_left ?_ (pow_pos (norm_pos_iff.2 h3) 2)
    rw [add_sub_assoc, q t h3, ← h2]
    exact (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖t - 0‖])).trans h1

theorem aux_sym_233 (gb : matrixDetLinIndepDef_8) (aux_sym_6762 : auxDef_14060) : aux_sym_368 := by
  intro s N n d a b p c θ k A _ _ _ _ τ δ F m hF hτ li
  refine ⟨fun φ => (gb p _ _).2.1 (li φ), fun U Φ V o aux_sym_5420 hV => ?_⟩
  obtain ⟨aux_sym_425, aux_sym_4032⟩ := aux_sym_6762 s N n d a b p k A F U Φ hF o aux_sym_5420
  have t1 : ∀ y ∈ U, ∀ v, aux_sym_5344 d θ (fun y => aux_sym_10091 (Φ y : A →+* ℂ) (aux_sym_6351 d F)) y v = ∑ i, (v ᵥ* V y) i • derivationRingHomAlgHomDef_9 d θ F (Φ y) (δ i) := fun y hy v => by
    rw [aux_sym_5344, aux_sym_4032 p δ (v ᵥ* V y) y v fun x => ?_, map_sum]
    · exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    · conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, (hV y hy).2, smul_eq_mul, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
  generalize (fun y => aux_sym_10091 (Φ y : A →+* ℂ) (aux_sym_6351 d F)) = G at aux_sym_425 t1
  have t2 : ∀ y ∈ U, ∀ v, ∑ j, v j • aux_sym_5344 d θ G y (Pi.single j 1) = aux_sym_5344 d θ G y v := fun y hy v => by
    simp only [t1 y hy, single_one_vecMul, Finset.smul_sum, smul_smul]
    simp only [vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_comm
  obtain ⟨h, ha, he⟩ : ∃ h : (Fin p → ℂ) → ℂ, AnalyticOnNhd ℂ h U ∧ ∀ y ∈ U, (V y).det = h y := by
    refine ⟨fun y => (of fun j i => fderiv ℂ (fun y' => Φ y' (τ i)) y (Pi.single j 1)).det, fun y hy => ?_, fun y hy => congrArg det (Matrix.ext fun j i => ?_)⟩
    · simp only [det_apply']
      exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (σ i) (1 : ℂ) : Fin p → ℂ)).analyticAt _).comp (aux_sym_5420 (τ i) y hy).fderiv)
    · simp [(hV y hy).2, hτ, apply_ite (Φ y)]
  have h0 : ∀ y ∈ U, h y ≠ 0 := fun y hy => he y hy ▸ (hV y hy).1
  have aux_sym_2231 : ∀ y ∈ U, aux_sym_10069 d θ G y = ‖h y‖ ^ 2 * aux_sym_18 d θ δ F (Φ y) := fun y hy => by
    rw [← he y hy, aux_sym_18, ← (gb p _ _).2.2.1, aux_sym_10069]
    simp only [t1 y hy, single_one_vecMul]
    rfl
  have aux_sym_1771 := fun y hy i j => (m.cont p U G aux_sym_425 (Pi.single i 1) (Pi.single j 1)).continuousAt (o.mem_nhds (x := y) hy)
  refine ⟨ContinuousOn.congr (f := fun y => aux_sym_10069 d θ G y / ‖h y‖ ^ 2) (fun y hy => ContinuousAt.continuousWithinAt (ContinuousAt.div (aux_sym_6390.det_complex_lem_4 (aux_sym_1771 y hy))
    ((ha y hy).continuousAt.norm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 y hy))))) fun y hy => ?_, fun y hy => ?_⟩
  · simp only [aux_sym_2231 y hy, mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 y hy)))]
  obtain ⟨c', c0, hc⟩ := aux_sym_6390.low (aux_sym_1771 y hy) (Fintype.linearIndependent_iff.2 fun v e => congrFun (eq_zero_of_vecMul_eq_zero (hV y hy).1
    (funext (Fintype.linearIndependent_iff.1 (li (Φ y)) _ ((t1 y hy v).symm.trans ((t2 y hy v).symm.trans e))))))
  refine ⟨c * c', mul_pos m.pos c0, ?_⟩
  filter_upwards [hc, o.mem_nhds hy] with z h1 hz v
  have l : AnalyticAt ℂ (fun t : ℂ => z + t • v) 0 := by fun_prop
  have z0 : z + (0 : ℂ) • v ∈ U := by rwa [zero_smul, add_zero]
  refine aux_sym_10745 (m.support p U G aux_sym_425 z hz (by
    rw [aux_sym_2231 z hz]; exact mul_pos (pow_pos (norm_pos_iff.2 (h0 z hz)) 2) ((gb p _ _).2.1 (li _))) v) (h := fun t => h (z + t • v))
    (AnalyticAt.comp (f := fun t : ℂ => z + t • v) (ha _ z0) l) (h0 _ z0) ((l.continuousAt.eventually (o.mem_nhds z0)).mono fun t ht => aux_sym_2231 _ ht) ?_
  rw [mul_assoc, ← t2 z hz]
  exact mul_le_mul_of_nonneg_left (h1 v) m.pos.le

end aux_sym_7646.aux_sym_1764
