import Proofs.PolynomialRings.MatrixLinearNs116PolynomialArtinGaloisEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs376

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

theorem cont_prop_lem_56 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) :
    ContinuousOn φ U.Ω := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨r, W, hW, hB⟩ := hB
    have hc : ContinuousOn (cont_measurable_norm_eq_lem W) U.Ω :=
      cont_eq_lem_56.comp_continuousOn
        (continuousOn_pi.2 fun i => (sh n X U hU).2.2.2.2.2.1 (W i) (hW i).1)
    exact (hc.log fun x hx => (hB x hx).1.ne').congr fun x hx => (hB x hx).2
  | zero => exact continuousOn_const
  | add φ ψ _ _ hφ hψ => exact hφ.add hψ
  | smul c φ _ hφ => exact hφ.const_smul c

private theorem log_exists_lem_40 (fl : IsMvpolyPolyTotDegExistsPred22) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {B : X → ℝ} (hB : U.MatrixLinearNs220 B) :
    ∃ (a b : ℕ) (C : ℝ), ∀ x ∈ U.Ω, a * Real.log (artin_galois_eq_lem_56 U.Δ (U.p x)) ≤ C + B x ∧
      b * Real.log (artin_galois_eq_lem_56 U.Δ (U.p x)) + B x ≤ C := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨a, C, hC, ha⟩ := polynomial_rings_exists_lem_600 fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, C', hC', hb⟩ := norm_exists_lem_44 hW
  refine ⟨a, b * 2, max (Real.log C) (Real.log (r * C' ^ 2)), fun x hx => ?_⟩
  have hρ : 0 < artin_galois_eq_lem_56 U.Δ (U.p x) := (mvpoly_poly_norm_iff_lem _ _).2 (hU.2.1 x hx)
  obtain ⟨hpos, h_ne_zero_hyp_872⟩ := hB x hx
  rw [h_ne_zero_hyp_872]
  constructor
  · have h := Real.log_le_log (pow_pos hρ a) (ha x hx)
    rw [Real.log_pow, Real.log_mul hC.ne' hpos.ne'] at h
    linarith [le_max_left (Real.log C) (Real.log (r * C' ^ 2))]
  · have h1 : artin_galois_eq_lem_56 U.Δ (U.p x) ^ (b * 2) * cont_measurable_norm_eq_lem W x ≤ r * C' ^ 2 := by
      calc artin_galois_eq_lem_56 U.Δ (U.p x) ^ (b * 2) * cont_measurable_norm_eq_lem W x = ∑ i, (artin_galois_eq_lem_56 U.Δ (U.p x) ^ b * ‖W i x‖) ^ 2 := by
            simp only [cont_measurable_norm_eq_lem, matrixNormSumDef, Finset.mul_sum, mul_pow, pow_mul]
        _ ≤ ∑ _i : Fin r, C' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hb i x hx) 2
        _ = r * C' ^ 2 := by simp
    have h := Real.log_le_log (mul_pos (pow_pos hρ _) hpos) h1
    rw [Real.log_mul (pow_pos hρ _).ne' hpos.ne', Real.log_pow] at h
    exact h.trans (le_max_right _ _)

private theorem log_abs_le_lem_20 (fl : IsMvpolyPolyTotDegExistsPred22) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {k : ℝ}
    (hk : ∀ x ∈ U.Ω, Real.log (artin_galois_eq_lem_56 U.Δ (U.p x)) ≤ k) {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) :
    ∃ A ≥ (0 : ℝ), ∃ C : ℝ, ∀ x ∈ U.Ω, |φ x| ≤ A * (k - Real.log (artin_galois_eq_lem_56 U.Δ (U.p x))) + C := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨a, b, C, h⟩ := log_exists_lem_40 fl hU hB
    refine ⟨a + b, by positivity, C + (a + b) * |k|, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := h x hx
    have hl := sub_nonneg.2 (hk x hx)
    have hk' : 0 ≤ k + |k| := by linarith [neg_abs_le k]
    have ha : (0 : ℝ) ≤ a := a.cast_nonneg
    have hb : (0 : ℝ) ≤ b := b.cast_nonneg
    have core_arithmetic_exists_lem_758 := abs_nonneg k
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hb hl, mul_nonneg ha hk', mul_nonneg hb core_arithmetic_exists_lem_758]
    · nlinarith [mul_nonneg ha hl, mul_nonneg hb hk', mul_nonneg ha core_arithmetic_exists_lem_758]
  | zero => exact ⟨0, le_rfl, 0, fun x _ => by simp⟩
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨A, hA, C, h⟩ := hφ
    obtain ⟨A', hA', C', h'⟩ := hψ
    refine ⟨A + A', by positivity, C + C', fun x hx => ?_⟩
    have := abs_add_le (φ x) (ψ x)
    rw [Pi.add_apply]
    linarith [h x hx, h' x hx]
  | smul c φ _ hφ =>
    obtain ⟨A, hA, C, h⟩ := hφ
    refine ⟨|c| * A, by positivity, |c| * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg c)

theorem mvpoly_poly_log_eq_lem_4 (fl : IsMvpolyPolyTotDegExistsPred22) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) :
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖) := by
  obtain ⟨K, -, hK⟩ := polynomial_rings_exists_lem_644 U.Δ
  have hk : ∀ x ∈ U.Ω, Real.log (artin_galois_eq_lem_56 U.Δ (U.p x)) ≤ Real.log K := fun x hx =>
    Real.log_le_log ((mvpoly_poly_norm_iff_lem _ _).2 (hU.2.1 x hx)) (hK _)
  obtain ⟨A, -, C, h⟩ := log_abs_le_lem_20 fl hU hk hφ
  refine ⟨⌈A⌉₊, ⌈A⌉₊ * Real.log K + C, fun x hx => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil A) (sub_nonneg.2 (hk x hx))
  have h2 := (le_abs_self _).trans (h x hx)
  simp only [← mvpoly_poly_log_eq_lem_2 (hU.2.1 x hx)]
  linarith

end MatrixLinearNs376

end Arithmetic2.MilnorWood.MatrixLinearNs116
