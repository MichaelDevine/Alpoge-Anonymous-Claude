module

public import Proofs.ConvexMeasure.MatrixLinearNs400ConvexMeasureEq
public import Proofs.CoreArithmetic.ConvexMeasureNs374SumLe272

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374.ConvexMeasureNs850

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem abs_integral_le_of_norm_lem {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (h_le_hyp_10234 : 0 < Δ) (h_abs_le_hyp_96 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    ∫ u in (0 : ℝ)..T, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤
      8 * (1 + |γ|) * Δ * (1 + logDef_12 u0 T) := by
  have h_ne_zero_hyp_1544 : 0 < u0 := by linarith
  have val_fld_2864 : 0 ≤ T := le_trans (by positivity) hRT
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ u, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤ 4 := by
    intro u
    obtain ⟨hS0, hS2⟩ := MatrixLinearNs400.convex_measure_le_of_norm_lem_2 hψ h_ne_zero_hyp_1544 T h_le_hyp_10234 R τ u
    obtain ⟨core_arithmetic_eq_zero_lem_46, -, hf2⟩ := MatrixLinearNs400.core_arithmetic_mem_lem_24 hψ h_ne_zero_hyp_1544 T τ u
    rw [abs_le]
    constructor <;> linarith
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun
      (continuous_abs.measurable.comp ((MatrixLinearNs400.measurable_prop_lem_26 γ ψ u0 T Δ R τ).sub
        (MatrixLinearNs400.measurable_prop_lem_48 γ ψ u0 T τ))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (supp_coeff_le_of_mvpoly_poly_lem_80 u).trans (le_abs_self _)
  have hsplit : (∫ u in (0 : ℝ)..(R : ℝ) * Δ, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) +
      (∫ u in (R : ℝ) * Δ..T, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) =
      ∫ u in (0 : ℝ)..T, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  have h_step_hyp_33396 : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) =
      ∫ u in (0 : ℝ)..(R : ℝ) * Δ, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun u => |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) (a := fun k : ℕ => (k : ℝ) * Δ) (n := R)
      (fun k _ => hint _ _)
    simpa only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] using h
  have hcell : ∀ r ∈ Finset.range R,
      (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤
        (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) := by
    intro r hr
    have hr' : r < R := Finset.mem_range.mp hr
    have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr'
    have h_mem_hyp_1330 : ((r : ℝ) + 1) * Δ ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right hrR h_le_hyp_10234.le) hRT
    calc (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
        ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hle (hint _ _)
            intervalIntegrable_const (fun u hu => ?_)
          rw [MatrixLinearNs400.integral_eq_lem_310 γ ψ u0 T h_le_hyp_10234 hr' τ hu.1.le hu.2]
          exact MatrixLinearNs400.abs_integral_le_of_norm_lem_2 hψ hu0 h_le_hyp_10234 h_mem_hyp_1330 τ hu.1.le hu.2.le
      _ = (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hM : 0 ≤ logDef_12 u0 T := by
    simp only [logDef_12]
    exact mul_nonneg h_ne_zero_hyp_1544.le (Real.log_nonneg (by
      have := div_nonneg val_fld_2864 h_ne_zero_hyp_1544.le
      linarith))
  have hsum : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤
      (2 + |γ|) * Δ * (Δ + logDef_12 u0 T) := by
    calc ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
        ≤ ∑ r ∈ Finset.range R, (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) :=
          Finset.sum_le_sum hcell
      _ = (2 + |γ|) * Δ * ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) := by
          rw [Finset.mul_sum]
      _ ≤ (2 + |γ|) * Δ * (Δ + logDef_12 u0 T) := by
          have hc : 0 ≤ (2 + |γ|) * Δ := mul_nonneg (by positivity) h_le_hyp_10234.le
          exact mul_le_mul_of_nonneg_left (sum_le_lem_1016 h_ne_zero_hyp_1544 h_le_hyp_10234 val_fld_2864 (by linarith)) hc
  have htail : (∫ u in (R : ℝ) * Δ..T, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤ 2 * (2 * Δ) := by
    calc (∫ u in (R : ℝ) * Δ..T, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤ ∫ u in (R : ℝ) * Δ..T, (2 : ℝ) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hRT (hint _ _)
            intervalIntegrable_const (fun u hu => ?_)
          have hz : IsSumIntegralLePred2 γ ψ u0 T Δ R τ u = 0 :=
            MatrixLinearNs400.convex_measure_eq_zero_lem_74 γ ψ u0 T Δ R τ (fun r hr h => by
              have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
              have := mul_le_mul_of_nonneg_right hrR h_le_hyp_10234.le
              linarith [hu.1, h.2])
          obtain ⟨core_arithmetic_eq_zero_lem_46, -, hf2⟩ := MatrixLinearNs400.core_arithmetic_mem_lem_24 hψ h_ne_zero_hyp_1544 T τ u
          rw [hz, zero_sub, abs_neg, abs_of_nonneg core_arithmetic_eq_zero_lem_46]
          exact hf2
      _ = (T - R * Δ) * 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 * (2 * Δ) := by nlinarith
  rw [← hsplit, ← h_step_hyp_33396]
  have hg := abs_nonneg γ
  have e1 : (2 + |γ|) * (Δ + logDef_12 u0 T) ≤ 2 * (1 + |γ|) * (1 + logDef_12 u0 T) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + |γ|) (by linarith : 0 ≤ 1 - Δ),
      mul_nonneg hg (by linarith : 0 ≤ 1 + logDef_12 u0 T)]
  have e2 : (4 : ℝ) ≤ 4 * (1 + |γ|) * (1 + logDef_12 u0 T) := by
    nlinarith [mul_nonneg hg hM]
  calc (∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)) +
        (∫ u in (R : ℝ) * Δ..T, |IsSumIntegralLePred2 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
      ≤ (2 + |γ|) * Δ * (Δ + logDef_12 u0 T) + 2 * (2 * Δ) := add_le_add hsum htail
    _ = Δ * ((2 + |γ|) * (Δ + logDef_12 u0 T) + 4) := by ring
    _ ≤ Δ * (2 * (1 + |γ|) * (1 + logDef_12 u0 T) + 4 * (1 + |γ|) * (1 + logDef_12 u0 T)) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) h_le_hyp_10234.le
    _ ≤ 8 * (1 + |γ|) * Δ * (1 + logDef_12 u0 T) := by
        nlinarith [mul_nonneg h_le_hyp_10234.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + |γ|)
          (by linarith : 0 ≤ 1 + logDef_12 u0 T))]

end ArtinDedekindLSeries.ConvexMeasureNs374.ConvexMeasureNs850
