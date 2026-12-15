module

public import Proofs.ConvexMeasure.ConvexMeasureNs1426MatrixLinearEqPart2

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
theorem abelian_heights_eq_lem_6 : lo ≤ p * lo :=
  le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)

theorem integral_ne_zero_lem_2 : ConvexMeasureNs1540 S.n fun x => x⁻¹ := by
  refine .measurable_le_lem measurable_inv lo⁻¹ ?_
  filter_upwards [S.supp] with x hx
  exact ⟨inv_nonneg.2 (hlo.trans_le hx.1).le, inv_anti₀ hlo hx.1⟩

theorem integral_le_lem_124 {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : ConvexMeasureNs1540 S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    IsZmodLePred2 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (convex_measure_eq_lem_828 X (S.J.I ψ) - convex_measure_eq_lem_828 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2
      ≤ (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have matrix_linear_exists_lem_1318 := hlo.trans_le ht.1
  set c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp [c, (mul_pos hp matrix_linear_exists_lem_1318).le]
  have matrix_linear_exists_lem_288 : (p * t)⁻¹ * p = t⁻¹ := by field_simp
  have polynomial_rings_mem_lem_360 := (convex_measure_le_lem_2776 (n := S.n) (p := p) t).smul c
  have IsAbsEqZeroPred22 := integral_ne_zero_lem_2 S hlo
  have artinGaloisDef_152 := IsAbsEqZeroPred22.core_arithmetic_prop_lem_12 polynomial_rings_mem_lem_360 (by
    filter_upwards [S.supp] with x hx
    have hx0 := hlo.trans_le hx.1
    simp only [hc, matrix_linear_eq_lem_192]
    split_ifs with h
    · rw [matrix_linear_exists_lem_288]; exact inv_anti₀ hx0 h
    · rw [mul_one]; exact inv_anti₀ hx0 (hx.2.trans (by nlinarith [ht.1])))
  obtain ⟨D, hD⟩ : Le (S.J.I fun x => c * matrix_linear_eq_lem_192 p t x) X := by
    refine ((S.upper t ht.1).smul c).congr
      (tensor_liouville_eq_lem_148 (S.J.convex_measure_eq_lem_2526 c (convex_measure_le_lem_2776 t) polynomial_rings_mem_lem_360 (.of_forall fun _ => rfl))) ?_
    simpa only [ConvexMeasureNs34.convex_measure_eq_lem_70, c, ConvexMeasureNs34.convex_measure_eq_lem_98,
      inv_mul_cancel₀ (by simp [mul_pos hp matrix_linear_exists_lem_1318] : (p * t).toNNReal ≠ 0)] using tensor_liouville_eq_lem_746 X
  have key := convex_measure_le_lem_540 hD (S.J.convex_measure_prop_lem_1684 polynomial_rings_mem_lem_360 artinGaloisDef_152 IsAbsEqZeroPred22 (.of_forall fun x => by ring)) (S.base IsAbsEqZeroPred22).symm
    (S.J.compat polynomial_rings_mem_lem_360 hψ) (S.base hψ).symm (S.J.compat IsAbsEqZeroPred22 hψ)
  rw [S.J.tensorLiouvilleDef_126 artinGaloisDef_152 hψ] at key
  have hI := integral_mono_ae (artinGaloisDef_152.integrable_abs_integral_eq_lem hψ) (hψ.integrable_supp_eq_lem.const_mul ((lo ^ 2)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h1, h2⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    refine mul_le_mul_of_nonneg_right ?_ hx0
    simp only [hc, matrix_linear_eq_lem_192, h2, ↓reduceIte]
    rw [matrix_linear_exists_lem_288, inv_sub_inv hx'.ne' matrix_linear_exists_lem_1318.ne', div_le_iff₀ (by positivity)]
    have h4 : 1 ≤ (lo ^ 2)⁻¹ * (x * t) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1, ht.1]
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ δ by linarith)])
  rw [integral_const_mul] at hI
  linarith

theorem matrix_det_le_lem : Le (S.J.I fun x => x⁻¹) X := by
  have IsAbsEqZeroPred22 := integral_ne_zero_lem_2 S hlo
  have hF := convex_measure_le_of_integral_lem (abelian_heights_eq_lem_6 hlo) one_pos S.supp
    (fun φ => IsZmodLePred2 X (S.J.I fun x => x⁻¹) (S.J.I φ) -
      (convex_measure_eq_lem_828 X (S.J.I φ) - convex_measure_eq_lem_828 (S.J.I fun x => x⁻¹) (S.J.I φ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.convex_measure_prop_lem_1684 hφ hψ hχ (.of_forall h)
      linarith [zmod_le_lem_114 hs X (S.J.I fun x => x⁻¹), convex_measure_eq_lem_1900 hs (S.base hφ) (S.base hψ),
        convex_measure_eq_lem_1900 hs (S.J.compat hφ IsAbsEqZeroPred22) (S.J.compat hψ IsAbsEqZeroPred22)])
    (fun δ _ t ht φ hφ hs => integral_le_lem_124 S hlo ht hφ hs) IsAbsEqZeroPred22
  beta_reduce at hF
  exact abs_eq_lem_966 (S.base IsAbsEqZeroPred22) (by linarith)

omit hlo in
theorem schemes_curves_le_lem_14 {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : ConvexMeasureNs92 X W)
    (h : ConvexMeasureNs92 (S.J.I (matrix_linear_eq_lem_192 p s)) W) :
    s * convex_measure_eq_lem_828 X W ≤ convex_measure_eq_lem_828 (S.J.I (matrix_linear_eq_lem_192 p s)) W := by
  have := (S.lower s hs).convex_measure_le_lem_352 (convex_measure_eq_lem_7078 hX _) h
  rwa [convex_measure_eq_lem_2292, Real.coe_toNNReal _ h0] at this

theorem integral_le_lem_146 {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ}
    (hψ : ConvexMeasureNs1540 S.n ψ) (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    convex_measure_eq_lem_828 X (S.J.I ψ) - convex_measure_eq_lem_828 (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hs0 : lo / 2 < t - δ := by linarith [ht.1, hδ.2]
  have polynomial_rings_mem_lem_360 := convex_measure_le_lem_2776 (n := S.n) (p := p) (t - δ)
  have IsAbsEqZeroPred22 := integral_ne_zero_lem_2 S hlo
  have h1 := schemes_curves_le_lem_14 S (by linarith) (by linarith [ht.2, hδ.1])
    (S.base hψ).symm (S.J.compat polynomial_rings_mem_lem_360 hψ)
  have e1 : ∫ x, matrix_linear_eq_lem_192 p (t - δ) x * ψ x ∂S.n = ∫ x, ψ x ∂S.n := integral_congr_ae (by
    filter_upwards [hs] with x hx
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    · simp [matrix_linear_eq_lem_192, not_le.2 (hx h).1])
  rw [S.J.tensorLiouvilleDef_126 polynomial_rings_mem_lem_360 hψ, e1] at h1
  have h2 := (le_inv_mul_iff₀ (by linarith)).2 h1
  have hI := integral_mono_ae ((hψ.integrable_supp_eq_lem.const_mul (t - δ)⁻¹).sub (IsAbsEqZeroPred22.integrable_abs_integral_eq_lem hψ))
    (hψ.integrable_supp_eq_lem.const_mul ((lo / 2 * lo)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h3, h4⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    rw [Pi.sub_apply, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hx0
    rw [inv_sub_inv (by linarith) hx'.ne', div_le_iff₀ (by nlinarith)]
    have h5 : 1 ≤ (lo / 2 * lo)⁻¹ * ((t - δ) * x) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1]
    nlinarith [mul_le_mul_of_nonneg_left h5 hδ.1.le])
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (hψ.integrable_supp_eq_lem.const_mul _) (IsAbsEqZeroPred22.integrable_abs_integral_eq_lem hψ), integral_const_mul,
    integral_const_mul] at hI
  rw [S.J.tensorLiouvilleDef_126 IsAbsEqZeroPred22 hψ]
  linarith

theorem schemes_curves_eq_lem_1440 : Eqv (S.J.I fun x => x⁻¹) X := by
  have IsAbsEqZeroPred22 := integral_ne_zero_lem_2 S hlo
  have h2 : (0 : ℝ) < lo / 2 := by linarith
  have polynomial_rings_mem_lem_360 := convex_measure_le_lem_2776 (n := S.n) (p := p) (lo / 2)
  obtain ⟨O, hO⟩ := matrix_det_le_lem S hlo
  have hF := convex_measure_le_of_integral_lem (abelian_heights_eq_lem_6 hlo) h2 S.supp
    (fun φ => convex_measure_eq_lem_828 X (S.J.I φ) - convex_measure_eq_lem_828 (S.J.I fun x => x⁻¹) (S.J.I φ))
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.convex_measure_prop_lem_1684 hφ hψ hχ (.of_forall h)
      linarith [convex_measure_eq_lem_1900 hs (S.base hφ) (S.base hψ),
        convex_measure_eq_lem_1900 hs (S.J.compat hφ IsAbsEqZeroPred22) (S.J.compat hψ IsAbsEqZeroPred22)])
    (fun δ hδ t ht φ hφ hs => integral_le_lem_146 S hlo hδ ht hφ hs) polynomial_rings_mem_lem_360
  beta_reduce at hF
  have h_eq_hyp_3170 := S.J.compat IsAbsEqZeroPred22 polynomial_rings_mem_lem_360
  have h_scheme_hyp_26 := hO.convex_measure_eq_lem_5748 h_eq_hyp_3170 (S.base polynomial_rings_mem_lem_360).symm
  have h_step_hyp_8800 := convex_measure_eq_lem_5288 hO
  have h1 := schemes_curves_le_lem_14 S h2.le (by linarith [abelian_heights_eq_lem_6 (p := p) hlo]) h_step_hyp_8800 h_scheme_hyp_26.symm
  have h4 : convex_measure_eq_lem_828 X O ≤ 0 := by nlinarith [hO.convex_measure_eq_lem_828 h_eq_hyp_3170 h_scheme_hyp_26, convex_measure_eq_lem_6982 (S.J.I (matrix_linear_eq_lem_192 p (lo / 2))) O]
  refine convex_measure_eq_zero_lem_1112 (S.base IsAbsEqZeroPred22) ?_
  linarith [hO.convex_measure_eq_lem_828 (S.base IsAbsEqZeroPred22) h_step_hyp_8800.symm, hO.convex_measure_eq_lem_828 (matrix_linear_eq_lem_12230 (S.J.I fun x => x⁻¹)) hO.1.symm,
    hO.convex_measure_eq_lem_828 hO.1 (matrix_linear_eq_lem_12230 O),
    hO.1.convex_measure_le_lem_910, convex_measure_eq_lem_6982 (S.J.I fun x => x⁻¹) X, convex_measure_eq_lem_6982 O (S.J.I fun x => x⁻¹), convex_measure_eq_lem_6982 O X]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426.Spec
