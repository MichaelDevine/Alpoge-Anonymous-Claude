module
public import Proofs.ConvexMeasure.ConvexMeasureFrameNsIntegrableEqZero
public import Proofs.ConvexMeasure.MatrixLinearNs370RZmodEqCoprimePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12Part4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs

variable {p : ℕ} [Fact p.Prime]

theorem core_arithmetic_eq_of_zmod_lem_250 (N : Finset (OnePoint (ZMod p))) (n : ℕ) (ω : ℝ≥0) :
    zmodZmodDef_264 N ((p : ℝ≥0) ^ n * ω) = (p : ℝ≥0) ^ n * zmodZmodDef_264 N ω := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    have h := (convex_measure_lt_lem_240 N (fun _ => (p : ℝ≥0) ^ n * ω)).1
    rw [pow_succ', mul_assoc]
    rw [show zmodZmodDef_264 N ((p : ℝ≥0) * ((p : ℝ≥0) ^ n * ω)) = (p : ℝ≥0) * zmodZmodDef_264 N ((p : ℝ≥0) ^ n * ω) from h, ih,
      mul_assoc]

theorem core_arithmetic_eq_of_zmod_lem_112 (N : Finset (OnePoint (ZMod p))) (i : ℤ) (ω : ℝ≥0) :
    zmodZmodDef_264 N ((p : ℝ≥0) ^ i * ω) = (p : ℝ≥0) ^ i * zmodZmodDef_264 N ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using core_arithmetic_eq_of_zmod_lem_250 N n ω
  · have h := core_arithmetic_eq_of_zmod_lem_250 N n ((p : ℝ≥0) ^ (-(n : ℤ)) * ω)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul] at h
    rw [h, ← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul]

theorem core_arithmetic_le_lem_2216 (hp : 7 ≤ p) {ω : ℝ≥0} {i : ℤ} (h₁ : 2 * (p : ℝ) ^ i < 3 * ω)
    (h₂ : 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i) :
    (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) ≤ 3 * ω - 2 * (p : ℝ) ^ i ∧ (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) ≤ 4 * (p : ℝ) ^ i - 3 * ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : (0 : ℝ) < (p : ℝ) ^ i := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) i
  set ω' : ℝ≥0 := ((p : ℝ≥0) ^ i)⁻¹ * ω with h_step_hyp_25444
  have hω : ω = (p : ℝ≥0) ^ i * ω' := by
    rw [h_step_hyp_25444, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero i hp0), one_mul]
  have h_eq_hyp_2012 : (ω' : ℝ) = (ω : ℝ) / (p : ℝ) ^ i := by
    rw [h_step_hyp_25444, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_zpow, NNReal.coe_natCast, inv_mul_eq_div]
  have hd : (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) = (p : ℝ) ^ i * zmodZmodDef_264 (zmodDef_28 p) ω' := by
    conv_lhs => rw [hω]
    rw [core_arithmetic_eq_of_zmod_lem_112, NNReal.coe_mul, NNReal.coe_zpow, NNReal.coe_natCast]
  have e1 : (p : ℝ) ^ i * (ω' : ℝ) = ω := by rw [h_eq_hyp_2012]; field_simp
  have h_eq_hyp_8490 : 2 < 3 * (ω' : ℝ) := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have h2' : 3 * (ω' : ℝ) < 4 := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have hw := (ConvexMeasureFrameNs.contNormDef hp h_eq_hyp_8490 h2' OnePoint.infty).1
  constructor
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_left (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_right (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith

theorem core_arithmetic_le_lem_1718 (hp : 7 ≤ p) {η l μ : ℝ} (h_lt_hyp_1032 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hlo : 1 ≤ lo η l) (hhi : polynomial_rings_prop_lem_12 η l ≤ p) (hμ1 : 1 ≤ μ) (hμp : μ < p) (hμ : μ ∉ coreArithmeticDef_804 η l) {ω : ℝ≥0}
    (h_step_hyp_30160 : μ * ω ≤ l) : μ * ((3 * ω + zmodZmodDef_264 (zmodDef_28 p) ω) / 2) ≤ l * (2 - η / 2) := by
  have h_step_hyp_56588 : lo η l = l * (1 - η / 4) := rfl
  have h_eq_hyp_1618 : polynomial_rings_prop_lem_12 η l = l * (1 + η / 2) := rfl
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hw : ∃ i : ℤ, 2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i
  · obtain ⟨i, h₁, h₂⟩ := hw
    obtain ⟨d1, d2⟩ := core_arithmetic_le_lem_2216 hp h₁ h₂
    have m1 := mul_le_mul_of_nonneg_left d1 hμ0
    have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left d2 hμ0
    have A : μ * ((3 * ω + zmodZmodDef_264 (zmodDef_28 p) ω) / 2) ≤ 3 * l - μ * (p : ℝ) ^ i := by nlinarith
    have B : μ * ((3 * ω + zmodZmodDef_264 (zmodDef_28 p) ω) / 2) ≤ 2 * (μ * (p : ℝ) ^ i) := by nlinarith
    by_contra hcon
    push_neg at hcon
    have hlt : μ * (p : ℝ) ^ i < polynomial_rings_prop_lem_12 η l := by rw [h_eq_hyp_1618]; linarith
    have hgt : lo η l < μ * (p : ℝ) ^ i := by rw [h_step_hyp_56588]; linarith
    rcases lt_trichotomy i 0 with matrix_linear_eq_zero_lem_1390 | rfl | matrix_linear_eq_zero_lem_1390
    · have h3 : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp1 (by omega)
      have h4 : (p : ℝ) * (p : ℝ) ^ (-1 : ℤ) = 1 := by
        rw [zpow_neg_one, mul_inv_cancel₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      have core_arithmetic_eq_lem_23628 : μ * (p : ℝ) ^ (-1 : ℤ) < 1 := by
        have hq : (0 : ℝ) < (p : ℝ) ^ (-1 : ℤ) := zpow_pos (by linarith) _
        nlinarith
      linarith
    · simp only [zpow_zero, mul_one] at hlt hgt
      exact hμ ⟨hgt, hlt⟩
    · have h3 : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ hp1 (by omega)
      rw [zpow_one] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      nlinarith
  · push_neg at hw
    have h5 := convex_measure_le_of_card_lem_2 (zmodDef_28 p) ω (card_zmod_ne_lem_8 hp) (fun i h => not_lt.2 (hw i h.1) h.2)
    have h_step_hyp_6076 : 5 * (zmodZmodDef_264 (zmodDef_28 p) ω : ℝ) ≤ 3 * ω := by exact_mod_cast h5
    have m := mul_le_mul_of_nonneg_left h_step_hyp_6076 hμ0
    have m' := mul_le_mul_of_nonneg_left hη hl.le
    nlinarith

theorem core_arithmetic_eq_lem_13486 (hp : 7 ≤ p) {η l μ : ℝ} (h_lt_hyp_1032 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hμ : μ ∈ coreArithmeticDef_804 η l) {ω : ℝ≥0} (hω : μ * ω = l) :
    μ * ((3 * ω + zmodZmodDef_264 (zmodDef_28 p) ω) / 2) = min (3 * l - μ) (2 * μ) ∧ ∀ s, val_exists_lem (zmodDef_28 p) ω s = s := by
  obtain ⟨h1, h2⟩ := hμ
  have h_step_hyp_56588 : lo η l = l * (1 - η / 4) := rfl
  have h_eq_hyp_1618 : polynomial_rings_prop_lem_12 η l = l * (1 + η / 2) := rfl
  rw [h_step_hyp_56588] at h1
  rw [h_eq_hyp_1618] at h2
  have hμ0 : 0 < μ := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left hη hl.le
  have abelianHeightsDef_260 : 2 < 3 * (ω : ℝ) := by nlinarith
  have complexAnalyticDef_38 : 3 * (ω : ℝ) < 4 := by nlinarith
  have hw := (ConvexMeasureFrameNs.contNormDef hp abelianHeightsDef_260 complexAnalyticDef_38 OnePoint.infty).1
  refine ⟨?_, fun s => (ConvexMeasureFrameNs.contNormDef hp abelianHeightsDef_260 complexAnalyticDef_38 s).2⟩
  rw [hw]
  rcases le_total (3 * (ω : ℝ) - 2) (4 - 3 * ω) with h | h
  · rw [min_eq_left h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_left (by nlinarith)]
    linear_combination 3 * hω
  · rw [min_eq_right h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_right (by nlinarith)]
    ring

end AnalyticZeroFree
