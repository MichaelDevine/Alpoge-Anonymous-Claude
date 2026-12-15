module

public import Proofs.TensorLiouville.CoreArithmeticNs3408SetsTensorLiouvilleEqPart2

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3408

private theorem matrix_linear_eq_zero_lem_2 {K : Set EuclideanPlaneR2} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (coreArithmeticDef_100 K) MeasureTheory.volume a b :=
  (cont_abs_eq_lem_2 hK).intervalIntegrable a b

theorem integral_le_of_cont_lem_10 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) :
    ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem integral_eq_lem_170 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr (Set.uIcc_of_le hab ▸ h)

theorem integral_le_of_cont_lem_4 {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using integral_le_of_cont_lem_10 hab continuous_const hf h

theorem integral_eq_lem_332 (p : EuclideanPlaneR2) (a b : ℝ) :
    ∫ θ in a..b, coreArithmeticDef_940 θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  simp only [coreArithmeticDef_940]
  rw [integral_add (intervalIntegrable_cos.const_mul _) (intervalIntegrable_sin.const_mul _)]
  simp only [integral_const_mul, integral_cos, integral_sin]

theorem integral_eq_zero_lem_34 (p : EuclideanPlaneR2) : ∫ θ in (0 : ℝ)..2 * π, coreArithmeticDef_940 θ p = 0 := by
  simp [integral_eq_lem_332]

theorem integral_eq_lem_216 (p : EuclideanPlaneR2) : ∫ θ in (0 : ℝ)..π, coreArithmeticDef_940 θ p = 2 * p 1 := by
  rw [integral_eq_lem_332]; norm_num; ring

theorem norm_integral_exists_lem_2 (p : EuclideanPlaneR2) : ∫ θ in π..2 * π, coreArithmeticDef_940 θ p = -(2 * p 1) := by
  rw [integral_eq_lem_332]; norm_num; ring

theorem norm_eq_lem_34 (d : EuclideanPlaneR2) : ∃ φ : ℝ, ∀ θ, coreArithmeticDef_940 θ d = ‖d‖ * sin (θ - φ) := by
  have hz : ‖(⟨d 1, -d 0⟩ : ℂ)‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, norm_abs_le_lem_144]; ring_nf
  refine ⟨Complex.arg ⟨d 1, -d 0⟩, fun θ => ?_⟩
  have h1 := Complex.norm_mul_cos_arg ⟨d 1, -d 0⟩
  have h2 := Complex.norm_mul_sin_arg ⟨d 1, -d 0⟩
  rw [hz] at h1 h2
  rw [sin_sub, coreArithmeticDef_940]
  linear_combination -(sin θ) * h1 + cos θ * h2

theorem norm_abs_integral_eq_lem (d : EuclideanPlaneR2) (a : ℝ) : ∫ θ in a..a + π, |coreArithmeticDef_940 θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := norm_eq_lem_34 d
  have hper : Function.Periodic (fun θ => |coreArithmeticDef_940 θ d|) π := fun θ => by simp [norm_eq_lem_284]
  rw [hper.intervalIntegral_add_eq a φ, integral_eq_lem_170 (le_add_of_nonneg_right pi_pos.le)
    (g := fun θ => ‖d‖ * sin (θ - φ)) fun θ hθ => by
      rw [hφ, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])))],
    integral_const_mul, integral_comp_sub_right sin]
  simp [integral_sin]; ring

theorem integral_eq_lem_394 (p q : EuclideanPlaneR2) (a : ℝ) :
    ∫ θ in a..a + π, max (coreArithmeticDef_940 θ p) (coreArithmeticDef_940 θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have h : ∀ θ, max (coreArithmeticDef_940 θ p) (coreArithmeticDef_940 θ q) =
      (coreArithmeticDef_940 θ (p + q) + |coreArithmeticDef_940 θ (p - q)|) / 2 := fun θ => by
    rw [tensor_liouville_eq_lem_776, tensor_liouville_eq_lem_486]; grind
  simp only [h]
  rw [integral_div, integral_add ((cont_eq_lem_104 _).intervalIntegrable _ _)
    ((cont_eq_lem_104 _).abs.intervalIntegrable _ _), integral_eq_lem_332, norm_abs_integral_eq_lem,
    dist_eq_norm]
  simp [sin_add_pi, cos_add_pi]; ring

theorem integral_eq_lem_306 (p q : EuclideanPlaneR2) :
    ∫ θ in (0 : ℝ)..2 * π, max (coreArithmeticDef_940 θ p) (coreArithmeticDef_940 θ q) = 2 * dist p q := by
  have hc := ((cont_eq_lem_104 p).max (cont_eq_lem_104 q)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have h0 := integral_eq_lem_394 p q 0
  have h1 := integral_eq_lem_394 p q π
  rw [zero_add] at h0
  rw [← two_mul] at h1
  rw [← integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π)), h0, h1]
  simp; ring

theorem integral_eq_lem_384 {K : Set EuclideanPlaneR2} (hK : IsBounded K) (a : ℝ) :
    2 * integralDef_36 K = (∫ θ in a..a + π, coreArithmeticDef_100 K θ) + ∫ θ in a + π..a + π + π, coreArithmeticDef_100 K θ := by
  rw [integral_add_adjacent_intervals (matrix_linear_eq_zero_lem_2 hK _ _) (matrix_linear_eq_zero_lem_2 hK _ _),
    add_assoc, ← two_mul, ← (tensor_liouville_eq_lem_98 K).intervalIntegral_add_eq 0 a, zero_add, integralDef_36]
  ring

theorem integral_eq_lem_374 {K : Set EuclideanPlaneR2} (hK : IsBounded K) :
    2 * integralDef_36 K = ∫ θ in (0 : ℝ)..0 + π, (coreArithmeticDef_100 K θ + coreArithmeticDef_100 K (θ + π)) := by
  have hc := cont_abs_eq_lem_2 hK
  rw [integral_add (g := fun θ => coreArithmeticDef_100 K (θ + π)) (matrix_linear_eq_zero_lem_2 hK _ _)
    ((hc.comp (continuous_add_const π)).intervalIntegrable _ _),
    integral_comp_add_right (coreArithmeticDef_100 K), integral_eq_lem_384 hK 0]

theorem convex_measure_le_lem_1544 {K K' : Set EuclideanPlaneR2} (hK : IsBounded K) (hK' : IsBounded K') (p : EuclideanPlaneR2)
    (δ : ℝ) (h : ∀ θ, coreArithmeticDef_100 K θ ≤ coreArithmeticDef_100 K' θ + coreArithmeticDef_940 θ p + δ) : integralDef_36 K ≤ integralDef_36 K' + π * δ := by
  have hd := (cont_eq_lem_104 p).intervalIntegrable (μ := MeasureTheory.volume)
  have := integral_le_of_cont_lem_10 (a := 0) (b := 2 * π) (by positivity) (cont_abs_eq_lem_2 hK)
    (((cont_abs_eq_lem_2 hK').add (cont_eq_lem_104 p)).add continuous_const) fun θ _ => h θ
  simp only [Pi.add_apply] at this
  rw [integral_add ((matrix_linear_eq_zero_lem_2 hK' _ _).add (hd _ _)) intervalIntegrable_const,
    integral_add (matrix_linear_eq_zero_lem_2 hK' _ _) (hd _ _), integral_eq_zero_lem_34, integral_const] at this
  simp only [integralDef_36, smul_eq_mul] at this ⊢
  linarith

theorem convex_measure_le_lem_424 {A B C D : Set EuclideanPlaneR2} (hA : IsBounded A) (hB : IsBounded B)
    (hC : IsBounded C) (hD : IsBounded D) (h : ∀ θ, coreArithmeticDef_100 A θ - coreArithmeticDef_100 B θ ≤ coreArithmeticDef_100 C θ - coreArithmeticDef_100 D θ) :
    integralDef_36 A - integralDef_36 B ≤ integralDef_36 C - integralDef_36 D := by
  have := integral_le_of_cont_lem_10 (a := 0) (b := 2 * π) (by positivity)
    ((cont_abs_eq_lem_2 hA).sub (cont_abs_eq_lem_2 hB)) ((cont_abs_eq_lem_2 hC).sub (cont_abs_eq_lem_2 hD))
    fun θ _ => h θ
  simp only [Pi.sub_apply] at this
  rw [integral_sub (matrix_linear_eq_zero_lem_2 hA _ _) (matrix_linear_eq_zero_lem_2 hB _ _), integral_sub (matrix_linear_eq_zero_lem_2 hC _ _) (matrix_linear_eq_zero_lem_2 hD _ _)] at this
  simp only [integralDef_36]
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3408
