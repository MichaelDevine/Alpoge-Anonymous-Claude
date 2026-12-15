module

public import Proofs.ConvexMeasure.ConvexMeasureNs1426MatrixLinearEq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426.Spec
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1768
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : ConvexMeasureNs34 a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem abelian_heights_eq_lem_6 : lo ≤ p * lo := le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)
theorem integral_ne_zero_lem_2 : ConvexMeasureNs1540 S.n fun x => x⁻¹ :=
  .measurable_le_lem measurable_inv lo⁻¹ (S.supp.mono fun _ hx =>
    ⟨inv_nonneg.2 (hlo.le.trans hx.1), inv_anti₀ hlo hx.1⟩)

theorem integral_le_lem_124 {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : ConvexMeasureNs1540 S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    IsZmodLePred2 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (convex_measure_eq_lem_828 X (S.J.I ψ) - convex_measure_eq_lem_828 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2 ≤
      (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have matrix_linear_exists_lem_1318 : 0 < t := hlo.trans_le ht.1
  have hz := S.integral_ne_zero_lem_2 hlo
  let c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp only [c, NNReal.coe_inv, Real.coe_toNNReal _ (mul_pos hp matrix_linear_exists_lem_1318).le]
  have hr := (convex_measure_le_lem_2776 (n := S.n) (p := p) t).smul c
  have h_ne_zero_hyp_1034 : (fun x => c * matrix_linear_eq_lem_192 p t x) ≤ᵐ[S.n] fun x => x⁻¹ := S.supp.mono fun x hx => by
    have hx0 := hlo.trans_le hx.1
    simp only [matrix_linear_eq_lem_192, hc]
    split_ifs with h
    · rw [mul_inv_rev, inv_mul_cancel_right₀ hp.ne']
      exact inv_anti₀ hx0 h
    · rw [mul_one]
      exact inv_anti₀ hx0 (hx.2.trans (mul_le_mul_of_nonneg_left ht.1 hp.le))
  have hle := (S.upper t ht.1).smul c
  rw [ConvexMeasureNs34.convex_measure_eq_lem_70, inv_mul_cancel₀ (Real.toNNReal_pos.2 (mul_pos hp matrix_linear_exists_lem_1318)).ne', ConvexMeasureNs34.convex_measure_eq_lem_98] at hle
  obtain ⟨D, hD⟩ := hle.congr (tensor_liouville_eq_lem_148 (S.J.convex_measure_eq_lem_2526 c (convex_measure_le_lem_2776 t) hr (.of_forall fun _ => rfl))) (tensor_liouville_eq_lem_746 X)
  have hC := S.J.convex_measure_prop_lem_1684 hr (hz.core_arithmetic_prop_lem_12 hr h_ne_zero_hyp_1034) hz (.of_forall fun x => by ring)
  have h := convex_measure_le_lem_540 hD hC (S.base hz).symm (S.J.compat hr hψ) (S.base hψ).symm (S.J.compat hz hψ)
  rw [S.J.tensorLiouvilleDef_126 (hz.core_arithmetic_prop_lem_12 hr h_ne_zero_hyp_1034) hψ] at h
  refine (sub_le_iff_le_add'.2 h).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((hz.core_arithmetic_prop_lem_12 hr h_ne_zero_hyp_1034).integrable_abs_integral_eq_lem hψ) (hψ.integrable_supp_eq_lem.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [matrix_linear_eq_lem_192, ite_eq_left h₅, hc, mul_inv_rev, inv_mul_cancel_right₀ hp.ne', inv_sub_inv hx0.ne' matrix_linear_exists_lem_1318.ne',
    inv_mul_eq_div]
  refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
  rw [sq]
  exact mul_le_mul h₂.1 ht.1 hlo.le hx0.le

theorem matrix_det_le_lem : Le (S.J.I fun x => x⁻¹) X := by
  have hz := S.integral_ne_zero_lem_2 hlo
  refine abs_eq_lem_966 (S.base hz) (sub_nonpos.1 (convex_measure_le_of_integral_lem (abelian_heights_eq_lem_6 hlo) one_pos S.supp
    (fun ψ => IsZmodLePred2 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (convex_measure_eq_lem_828 X (S.J.I ψ) - convex_measure_eq_lem_828 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => ?_) (fun δ _ t ht ψ hψ hs => S.integral_le_lem_124 hlo ht hψ hs) hz))
  have hs := S.J.convex_measure_prop_lem_1684 hφ hψ hχ (.of_forall h)
  have h₁ := zmod_le_lem_114 hs X (S.J.I fun x => x⁻¹)
  have h₂ := convex_measure_eq_lem_1900 hs (S.base hφ) (S.base hψ)
  have h₃ := convex_measure_eq_lem_1900 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
  linarith

omit hlo in
theorem schemes_curves_le_lem_14 {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : ConvexMeasureNs92 X W) (h : ConvexMeasureNs92 (S.J.I (matrix_linear_eq_lem_192 p s)) W) :
    s * convex_measure_eq_lem_828 X W ≤ convex_measure_eq_lem_828 (S.J.I (matrix_linear_eq_lem_192 p s)) W := by
  have := (S.lower s hs).convex_measure_le_lem_352 (convex_measure_eq_lem_7078 hX _) h
  rwa [convex_measure_eq_lem_2292, Real.coe_toNNReal _ h0] at this

theorem integral_le_lem_146 {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : ConvexMeasureNs1540 S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    convex_measure_eq_lem_828 X (S.J.I ψ) - convex_measure_eq_lem_828 (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hz := S.integral_ne_zero_lem_2 hlo
  have hs0 : lo / 2 < t - δ := by linarith [hδ.2, ht.1]
  have hs1 : 0 < t - δ := by linarith
  have h₁ := S.schemes_curves_le_lem_14 hs1.le (by linarith [hδ.1, ht.2]) (S.base hψ).symm (S.J.compat (convex_measure_le_lem_2776 _) hψ)
  rw [← le_inv_mul_iff₀ hs1, S.J.tensorLiouvilleDef_126 (convex_measure_le_lem_2776 _) hψ, ← integral_const_mul] at h₁
  have i₁ := ((convex_measure_le_lem_2776 (n := S.n) (p := p) (t - δ)).integrable_abs_integral_eq_lem hψ).const_mul (t - δ)⁻¹
  refine (sub_le_sub_right h₁ _).trans ?_
  rw [S.J.tensorLiouvilleDef_126 hz hψ, ← integral_sub i₁ (hz.integrable_abs_integral_eq_lem hψ), ← integral_const_mul]
  refine integral_mono_ae (i₁.sub (hz.integrable_abs_integral_eq_lem hψ)) (hψ.integrable_supp_eq_lem.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [matrix_linear_eq_lem_192, ite_eq_right h₄.not_ge, one_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  rw [inv_sub_inv hs1.ne' hx0.ne', inv_mul_eq_div]
  exact div_le_div₀ hδ.1.le (by linarith) (by positivity) (mul_le_mul hs0.le h₂.1 hlo.le hs1.le)

theorem schemes_curves_eq_lem_1440 : Eqv (S.J.I fun x => x⁻¹) X := by
  have hz := S.integral_ne_zero_lem_2 hlo
  have a₁ : ConvexMeasureNs1540 S.n fun _ => 1 := .const zero_le_one
  have h₁ := convex_measure_le_of_integral_lem (abelian_heights_eq_lem_6 hlo) (half_pos hlo) S.supp
    (fun ψ => convex_measure_eq_lem_828 X (S.J.I ψ) - convex_measure_eq_lem_828 (S.J.I fun x => x⁻¹) (S.J.I ψ)) (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.convex_measure_prop_lem_1684 hφ hψ hχ (.of_forall h)
      have h₂ := convex_measure_eq_lem_1900 hs (S.base hφ) (S.base hψ)
      have h₃ := convex_measure_eq_lem_1900 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
      linarith) (fun δ hδ t ht ψ hψ hs => S.integral_le_lem_146 hlo hδ ht hψ hs) a₁
  obtain ⟨O, hO⟩ := S.matrix_det_le_lem hlo
  have h_step_hyp_61662 : ∀ {ψ}, ConvexMeasureNs1540 S.n ψ → ConvexMeasureNs92 O (S.J.I ψ) := fun hψ => hO.convex_measure_eq_lem_5748 (S.J.compat hz hψ) (S.base hψ).symm
  have h₂ := hO.convex_measure_eq_lem_828 (S.J.compat hz a₁) (h_step_hyp_61662 a₁)
  have h₃ := S.schemes_curves_le_lem_14 (half_pos hlo).le ((half_le_self hlo.le).trans (abelian_heights_eq_lem_6 hlo)) (convex_measure_eq_lem_5288 hO)
    (h_step_hyp_61662 (convex_measure_le_lem_2776 _)).symm
  have h₄ : Eqv (S.J.I (matrix_linear_eq_lem_192 p (lo / 2))) (S.J.I fun _ => 1) := S.J.sum_eq_lem_4 a₁ (convex_measure_le_lem_2776 _) (S.supp.mono fun x hx => by
    rw [matrix_linear_eq_lem_192, ite_eq_right ((half_lt_self hlo).trans_le hx.1).not_ge])
  rw [convex_measure_eq_lem_6846 h₄ (tensor_liouville_eq_lem_746 O), convex_measure_eq_lem_6982 (S.J.I _) O] at h₃
  have h₅ : convex_measure_eq_lem_828 X O ≤ 0 := by
    by_contra h
    linarith [mul_pos (half_pos hlo) (not_le.1 h)]
  have h₆ := hO.convex_measure_eq_lem_828 hO.1 (matrix_linear_eq_lem_12230 O)
  have h₇ := convex_measure_eq_lem_3786 (h_step_hyp_61662 hz) (by linarith [hO.1.convex_measure_le_lem_910])
  exact convex_measure_eq_lem_32 (convex_measure_le_lem_2764 (matrix_linear_eq_lem_12230 _)) (convex_measure_prop_lem_126 hO (tensor_liouville_eq_lem_746 _) h₇ (tensor_liouville_eq_lem_746 _))

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426.Spec
