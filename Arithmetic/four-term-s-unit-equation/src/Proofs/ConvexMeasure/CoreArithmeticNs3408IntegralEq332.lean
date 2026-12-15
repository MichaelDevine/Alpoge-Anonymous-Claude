module

public import Proofs.TensorLiouville.CoreArithmeticNs3408SetsTensorLiouvilleEq

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3408

theorem integral_eq_lem_332 (p : EuclideanPlaneR2) (a b : ℝ) :
    ∫ θ in a..b, coreArithmeticDef_940 θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  unfold coreArithmeticDef_940
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul, integral_const_mul, integral_cos,
    integral_sin]

theorem integral_eq_zero_lem_34 (p : EuclideanPlaneR2) : ∫ θ in (0 : ℝ)..2 * π, coreArithmeticDef_940 θ p = 0 := by
  simp [integral_eq_lem_332]

theorem integral_eq_lem_216 (p : EuclideanPlaneR2) : ∫ θ in (0 : ℝ)..π, coreArithmeticDef_940 θ p = 2 * p 1 := by
  rw [integral_eq_lem_332]; simp; ring

theorem norm_integral_exists_lem_2 (p : EuclideanPlaneR2) : ∫ θ in π..2 * π, coreArithmeticDef_940 θ p = -(2 * p 1) := by
  rw [integral_eq_lem_332]; simp; ring

theorem norm_eq_lem_34 (d : EuclideanPlaneR2) : ∃ φ : ℝ, ∀ θ, coreArithmeticDef_940 θ d = ‖d‖ * sin (θ - φ) := by
  let z : ℂ := ⟨d 1, -d 0⟩
  have hz : ‖z‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, norm_abs_le_lem_144]
    congr 1
    simp only [z]; ring
  refine ⟨z.arg, fun θ => ?_⟩
  have h1 : ‖d‖ * cos z.arg = d 1 := hz ▸ Complex.norm_mul_cos_arg z
  have h2 : ‖d‖ * sin z.arg = -d 0 := hz ▸ Complex.norm_mul_sin_arg z
  rw [sin_sub, coreArithmeticDef_940]
  linear_combination -sin θ * h1 + cos θ * h2

theorem norm_abs_integral_eq_lem (d : EuclideanPlaneR2) (a : ℝ) : ∫ θ in a..a + π, |coreArithmeticDef_940 θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := norm_eq_lem_34 d
  have hper : Function.Periodic (fun θ => |coreArithmeticDef_940 θ d|) π := fun θ => by
    simp only [norm_eq_lem_284, abs_neg]
  rw [hper.intervalIntegral_add_eq a φ]
  have h_integral_hyp_50 : ∫ θ in φ..φ + π, |coreArithmeticDef_940 θ d| = ∫ θ in φ..φ + π, ‖d‖ * sin (θ - φ) := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    simp only [hφ]
    exact abs_of_nonneg (mul_nonneg (norm_nonneg d)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [h_integral_hyp_50, integral_const_mul, integral_comp_sub_right (fun x => sin x) φ, integral_sin]
  simp; ring

theorem integral_eq_lem_394 (p q : EuclideanPlaneR2) (a : ℝ) :
    ∫ θ in a..a + π, max (coreArithmeticDef_940 θ p) (coreArithmeticDef_940 θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have hmax : ∀ θ, max (coreArithmeticDef_940 θ p) (coreArithmeticDef_940 θ q) = (coreArithmeticDef_940 θ (p + q) + |coreArithmeticDef_940 θ (p - q)|) / 2 := fun θ => by
    rw [tensor_liouville_eq_lem_776, tensor_liouville_eq_lem_486]
    rcases le_total (coreArithmeticDef_940 θ p) (coreArithmeticDef_940 θ q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmax]
  rw [intervalIntegral.integral_div, integral_add ((cont_eq_lem_104 _).intervalIntegrable _ _)
    ((cont_eq_lem_104 _).abs.intervalIntegrable _ _), norm_abs_integral_eq_lem, integral_eq_lem_332, dist_eq_norm,
    sin_add_pi, cos_add_pi, PiLp.add_apply, PiLp.add_apply]
  ring

theorem integral_eq_lem_306 (p q : EuclideanPlaneR2) :
    ∫ θ in (0 : ℝ)..2 * π, max (coreArithmeticDef_940 θ p) (coreArithmeticDef_940 θ q) = 2 * dist p q := by
  have hc : Continuous fun θ => max (coreArithmeticDef_940 θ p) (coreArithmeticDef_940 θ q) :=
    (cont_eq_lem_104 p).max (cont_eq_lem_104 q)
  have h1 := integral_eq_lem_394 p q 0
  have h2 := integral_eq_lem_394 p q π
  rw [zero_add] at h1
  rw [two_mul π, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable _ _), h1, h2]
  simp; ring

theorem integral_eq_lem_384 {K : Set EuclideanPlaneR2} (hK : IsBounded K) (a : ℝ) :
    2 * integralDef_36 K = (∫ θ in a..a + π, coreArithmeticDef_100 K θ) + ∫ θ in a + π..a + π + π, coreArithmeticDef_100 K θ := by
  have hc := cont_abs_eq_lem_2 hK
  have h := (tensor_liouville_eq_lem_98 K).intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), integralDef_36, h, add_assoc,
    ← two_mul π]
  ring

theorem integral_eq_lem_374 {K : Set EuclideanPlaneR2} (hK : IsBounded K) :
    2 * integralDef_36 K = ∫ θ in (0 : ℝ)..0 + π, (coreArithmeticDef_100 K θ + coreArithmeticDef_100 K (θ + π)) := by
  have hc := cont_abs_eq_lem_2 hK
  rw [integral_eq_lem_384 hK 0, integral_add (hc.intervalIntegrable _ _)
    ((hc.comp' (continuous_add_const π)).intervalIntegrable _ _), integral_comp_add_right (coreArithmeticDef_100 K) π]

theorem integral_le_of_cont_lem_10 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem integral_eq_lem_170 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr fun θ hθ => h θ (Set.uIcc_of_le hab ▸ hθ)

theorem integral_le_of_cont_lem_4 {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using integral_le_of_cont_lem_10 hab continuous_const hf h

theorem convex_measure_le_lem_1544 {K K' : Set EuclideanPlaneR2} (hK : IsBounded K) (hK' : IsBounded K') (p : EuclideanPlaneR2) (δ : ℝ)
    (h : ∀ θ, coreArithmeticDef_100 K θ ≤ coreArithmeticDef_100 K' θ + coreArithmeticDef_940 θ p + δ) : integralDef_36 K ≤ integralDef_36 K' + π * δ := by
  have hc := cont_abs_eq_lem_2 hK'
  have hp := cont_eq_lem_104 p
  have hint := integral_le_of_cont_lem_10 two_pi_pos.le (cont_abs_eq_lem_2 hK) ((hc.fun_add hp).fun_add continuous_const)
    fun θ _ => h θ
  rw [integral_add ((hc.fun_add hp).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _), integral_eq_zero_lem_34,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold integralDef_36
  linarith

theorem convex_measure_le_lem_424 {A B C D : Set EuclideanPlaneR2} (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hD : IsBounded D) (h : ∀ θ, coreArithmeticDef_100 A θ - coreArithmeticDef_100 B θ ≤ coreArithmeticDef_100 C θ - coreArithmeticDef_100 D θ) : integralDef_36 A - integralDef_36 B ≤ integralDef_36 C - integralDef_36 D := by
  have hint := integral_le_of_cont_lem_10 two_pi_pos.le ((cont_abs_eq_lem_2 hA).fun_sub (cont_abs_eq_lem_2 hB))
    ((cont_abs_eq_lem_2 hC).fun_sub (cont_abs_eq_lem_2 hD)) fun θ _ => h θ
  rw [integral_sub ((cont_abs_eq_lem_2 hA).intervalIntegrable _ _) ((cont_abs_eq_lem_2 hB).intervalIntegrable _ _),
    integral_sub ((cont_abs_eq_lem_2 hC).intervalIntegrable _ _) ((cont_abs_eq_lem_2 hD).intervalIntegrable _ _)] at hint
  unfold integralDef_36
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3408
