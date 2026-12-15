import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1022

variable {n : ℕ}

def convexMeasureDef_846 (ρ : Space2 n → ℝ) (s : ℝ) (y x : Space2 n) : ℝ := (s ^ (2 * n))⁻¹ * ρ (s⁻¹ • (x - y))

def IsIntegralLePred2 (ρ : Space2 n → ℝ) (s : ℝ) (f : Space2 n → ℂ) (y : Space2 n) : ℂ :=
  ∫ x, convexMeasureDef_846 ρ s y x • f x

theorem convex_measure_le_lem_1238 {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) (s : ℝ) (y x : Space2 n) :
    0 ≤ convexMeasureDef_846 ρ s y x :=
  mul_nonneg (inv_nonneg.2 ((even_two_mul n).pow_nonneg s)) (hρ.2.1 _)

theorem convex_measure_eq_zero_lem_870 {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) {s : ℝ} (hs : 0 < s) {y x : Space2 n}
    (h : s ≤ dist x y) : convexMeasureDef_846 ρ s y x = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have h0 : ρ (s⁻¹ • (x - y)) ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by simp [convexMeasureDef_846, h0])
  have hm := hρ.2.2.1 (subset_tsupport _ h0)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs] at hm
  rw [dist_eq_norm] at h
  have := (inv_mul_lt_iff₀ hs).1 hm
  linarith

theorem convex_measure_eq_lem_7660 {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) (s : ℝ) (y x : Space2 n) :
    convexMeasureDef_846 ρ s y x = convexMeasureDef_846 ρ s x y := by
  have h := hρ.2.2.2.2 (-1) (s⁻¹ • (x - y)) (by simp)
  rw [neg_one_smul, ← smul_neg, neg_sub] at h
  simp [convexMeasureDef_846, h]

theorem convex_measure_eq_of_cont_lem_30 {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) (s : ℝ) :
    Continuous fun p : Space2 n × Space2 n => convexMeasureDef_846 ρ s p.1 p.2 :=
  continuous_const.mul (hρ.1.continuous.comp
    ((continuous_snd.sub continuous_fst).const_smul s⁻¹))

theorem convex_measure_exists_lem_154 {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) (s : ℝ) :
    ∃ C, ∀ y x, convexMeasureDef_846 ρ s y x ≤ C := by
  have hcs : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  obtain ⟨C, hC⟩ := hρ.1.continuous.bddAbove_range_of_hasCompactSupport hcs
  refine ⟨(s ^ (2 * n))⁻¹ * C, fun y x => ?_⟩
  exact mul_le_mul_of_nonneg_left (hC ⟨_, rfl⟩) (inv_nonneg.2 ((even_two_mul n).pow_nonneg s))

theorem integral_eq_lem_376 {ρ : Space2 n → ℝ} {s : ℝ} (hs : 0 < s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space2 n → E) (y : Space2 n) :
    ∫ x, convexMeasureDef_846 ρ s y x • f x = ∫ ζ, ρ ζ • f (y + s • ζ) := by
  set G : Space2 n → E := fun w => convexMeasureDef_846 ρ s y (y + w) • f (y + w) with hG
  have hfin : Module.finrank ℝ (Space2 n) = 2 * n := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]; simp [mul_comm]
  have deriv_coeff_nat_deg_le_lem_6 : 0 < s ^ (2 * n) := pow_pos hs _
  have key : ∀ ζ : Space2 n, ρ ζ • f (y + s • ζ) = (s ^ (2 * n)) • G (s • ζ) := by
    intro ζ
    simp only [hG, convexMeasureDef_846, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [← mul_assoc, mul_inv_cancel₀ deriv_coeff_nat_deg_le_lem_6.ne', one_mul]
  have h1 : ∫ x, convexMeasureDef_846 ρ s y x • f x = ∫ w, G w := (integral_add_left_eq_self _ y).symm
  rw [h1, integral_congr_ae (Eventually.of_forall key), integral_smul,
    Measure.integral_comp_smul, hfin, smul_smul, abs_of_pos (inv_pos.2 deriv_coeff_nat_deg_le_lem_6), mul_inv_cancel₀ deriv_coeff_nat_deg_le_lem_6.ne',
    one_smul]

theorem integral_eq_lem_360 {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) {s : ℝ} (hs : 0 < s) (y : Space2 n) :
    ∫ x, convexMeasureDef_846 ρ s y x = 1 := by
  have := integral_eq_lem_376 (ρ := ρ) hs (fun _ => (1 : ℝ)) y
  simp only [smul_eq_mul, mul_one] at this
  rw [this, hρ.2.2.2.1]

theorem integral_eq_lem_378 {ρ : Space2 n → ℝ} (s t : ℝ) (y x : Space2 n) :
    ∫ z, convexMeasureDef_846 ρ t y z * convexMeasureDef_846 ρ s z x = ∫ z, convexMeasureDef_846 ρ s y z * convexMeasureDef_846 ρ t z x := by
  rw [← integral_sub_left_eq_self _ volume (y + x)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e1 : y + x - z - y = x - z := by abel
  have e2 : x - (y + x - z) = z - y := by abel
  simp only [convexMeasureDef_846, e1, e2]
  ring

end Arithmetic2.Hyperbolic.ConvexMeasureNs1022
