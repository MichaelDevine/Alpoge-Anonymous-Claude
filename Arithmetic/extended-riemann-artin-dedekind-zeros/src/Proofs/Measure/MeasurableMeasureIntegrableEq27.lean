module

public import Proofs.Complex.ComplexCardSum
public import Proofs.Measure.MeasureIntegralGalois4
import Proofs.Measure.MeasureComplexDerivLe12
import Proofs.Measure.MeasureIntegrableIntegral74

@[expose] public section

namespace aux_sym_10207

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

namespace MeasurableMeasureNs64

theorem complex_eq_lem_712 (σ : G) (s : ℂ) (pj : ℕ × ℕ) :
    primeComplexLogDef_2 sh σ s pj = (primeLogFinsetDef_7 sh σ pj : ℂ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s)) := by
  unfold primeComplexLogDef_2 primeLogFinsetDef_7
  split_ifs with hp
  · congr
  · simp

theorem complex_eq_lem_462 (n m : ℕ) (s : ℂ) :
    (n : ℂ) ^ (-((m : ℂ) * s)) = (((n : ℝ) ^ m : ℝ) : ℂ) ^ (-s) := by
  rw [show -((m : ℂ) * s) = (m : ℂ) * (-s) by ring, Complex.natCast_cpow_natCast_mul]
  congr 1
  norm_cast

theorem norm_eq_lem_111 (σ : G) (t : ℝ) (pj : ℕ × ℕ) :
    ‖primeComplexLogDef_2 sh σ (2 + t * I) pj‖ = ‖primeComplexLogDef_2 sh σ 2 pj‖ := by
  rw [complex_eq_lem_712, complex_eq_lem_712, norm_mul, norm_mul]
  rcases Nat.eq_zero_or_pos pj.1 with h0 | hp0
  · by_cases hc : primeLogFinsetDef_7 sh σ pj = 0
    · simp [hc]
    · have aux_sym_8036 : ¬ (pj.1.Prime ∧ 1 ≤ pj.2) := fun hp => hp.1.ne_zero h0
      exact absurd (by unfold primeLogFinsetDef_7; exact if_neg aux_sym_8036) hc
  · rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.norm_natCast_cpow_of_pos hp0]
    congr 2
    simp

theorem norm_lem_14 (D : AuxNs208 sh) (σ : G) :
    Summable fun pj : ℕ × ℕ => ‖primeComplexLogDef_2 sh σ 2 pj‖ :=
  summable_norm_iff.2 (D.aux_sym_10313 σ 2 (by norm_num)).summable

theorem measurable_lem_124 (σ : G) (pj : ℕ × ℕ) :
    Measurable fun t : ℝ => primeComplexLogDef_2 sh σ (2 + t * I) pj := by
  simp only [complex_eq_lem_712]
  exact measurable_const.mul (measurable_const.pow
    (by fun_prop : Continuous fun t : ℝ => -((pj.2 : ℂ) * (2 + (t : ℂ) * I))).measurable)

theorem norm_le_lem_177 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (t : ℝ) :
    ‖complexDef_342 ξ h (2 + t * I)‖ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h * (1 + t ^ 2)⁻¹ := by
  have aux_sym_8919 : (2 + t * I : ℂ).re = 2 := by simp
  have hle := norm_le_of_complex_lem_46 hξ hh (s := 2 + t * I) (by rw [aux_sym_8919]; norm_num)
  rw [aux_sym_8919] at hle
  have aux_sym_2090 : ‖(2 + t * I : ℂ)‖ ^ 2 = 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hb2 : ‖(2 + t * I + 1 : ℂ)‖ ^ 2 = 9 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ha0 : 0 ≤ ‖(2 + t * I : ℂ)‖ := norm_nonneg _
  have aux_sym_989 : 0 ≤ ‖(2 + t * I + 1 : ℂ)‖ := norm_nonneg _
  have hab : ‖(2 + t * I : ℂ)‖ ≤ ‖(2 + t * I + 1 : ℂ)‖ := by nlinarith
  have h_step_45814 : 1 + t ^ 2 ≤ ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hab ha0]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hX : 0 ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h := by positivity
  calc ‖complexDef_342 ξ h (2 + t * I)‖
      ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / (h * ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := hle
    _ = 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := by
      rw [mul_assoc, div_mul_eq_div_div]
    _ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (1 + t ^ 2) := div_le_div_of_nonneg_left hX hpos h_step_45814
    _ = _ := div_eq_mul_inv _ _

theorem continuous_lem_111 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Continuous fun t : ℝ => complexDef_342 ξ h (2 + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hd := complex_deriv_lem_47 hξ hh (s := 2 + t * I) (by norm_num)
  exact hd.continuousAt.comp (f := fun t : ℝ => (2 : ℂ) + t * I) (by fun_prop)

theorem integrable_lem_94 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable fun t : ℝ => complexDef_342 ξ h (2 + t * I) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * (ξ + h) ^ ((2 : ℝ) + 1) / h))
    (continuous_lem_111 hξ hh).aestronglyMeasurable
    (ae_of_all _ fun t => norm_le_lem_177 hξ hh t)

theorem integral_complex_lem_14 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (σ : G) (pj : ℕ × ℕ) :
    1 / (2 * Real.pi) * ∫ t : ℝ, primeComplexLogDef_2 sh σ (2 + t * I) pj * complexDef_342 ξ h (2 + t * I) =
      ((primeLogFinsetDef_7 sh σ pj * auxDef_13879 ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ) := by
  by_cases hp : pj.1.Prime ∧ 1 ≤ pj.2
  · have hx : 0 < (pj.1 : ℝ) ^ pj.2 := pow_pos (Nat.cast_pos.2 hp.1.pos) _
    have e : ∀ t : ℝ, primeComplexLogDef_2 sh σ (2 + t * I) pj * complexDef_342 ξ h (2 + t * I) =
        (primeLogFinsetDef_7 sh σ pj : ℂ) *
          (complexDef_342 ξ h (2 + t * I) * (((pj.1 : ℝ) ^ pj.2 : ℝ) : ℂ) ^ (-(2 + t * I))) := by
      intro t
      rw [complex_eq_lem_712, complex_eq_lem_462]
      ring
    have aux_sym_1530 := integral_complex_lem_31 hξ hh (two_pos : (0 : ℝ) < 2) hx
    simp only [Complex.ofReal_ofNat] at aux_sym_1530
    simp_rw [e]
    rw [integral_const_mul, show ∀ a b c : ℂ, a * (b * c) = b * (a * c) from fun a b c => by ring, aux_sym_1530]
    push_cast
    ring
  · have h0 : primeLogFinsetDef_7 sh σ pj = 0 := by unfold primeLogFinsetDef_7; exact if_neg hp
    have e : ∀ t : ℝ, primeComplexLogDef_2 sh σ (2 + t * I) pj = 0 := fun t => by rw [complex_eq_lem_712, h0]; simp
    simp [e, h0]

end MeasurableMeasureNs64

theorem AuxNs208.integral_complex_lem_6 (D : AuxNs208 sh) (h_step_45126 : aux_sym_9833.AuxNs6334 sh) (σ : G) {ξ h : ℝ}
    (hξ : 0 < ξ) (hh : 0 < h) :
    HasSum (fun pj : ℕ × ℕ => ((primeLogFinsetDef_7 sh σ pj * auxDef_13879 ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, D.complexCardSumDef σ ξ h (2 + t * I)) := by
  have hW := MeasurableMeasureNs64.integrable_lem_94 hξ hh
  have hnorm : ∀ (pj : ℕ × ℕ) (t : ℝ),
      ‖primeComplexLogDef_2 sh σ (2 + t * I) pj * complexDef_342 ξ h (2 + t * I)‖ =
        ‖primeComplexLogDef_2 sh σ 2 pj‖ * ‖complexDef_342 ξ h (2 + t * I)‖ := by
    intro pj t
    rw [norm_mul, MeasurableMeasureNs64.norm_eq_lem_111]
  have hint : ∀ pj : ℕ × ℕ,
      Integrable fun t : ℝ => primeComplexLogDef_2 sh σ (2 + t * I) pj * complexDef_342 ξ h (2 + t * I) := by
    intro pj
    refine Integrable.mono' (hW.norm.const_mul ‖primeComplexLogDef_2 sh σ 2 pj‖) ?_
      (ae_of_all _ fun t => (hnorm pj t).le)
    exact (MeasurableMeasureNs64.measurable_lem_124 σ pj).aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hsum : Summable fun pj : ℕ × ℕ =>
      ∫ t : ℝ, ‖primeComplexLogDef_2 sh σ (2 + t * I) pj * complexDef_342 ξ h (2 + t * I)‖ := by
    have e : (fun pj : ℕ × ℕ =>
        ∫ t : ℝ, ‖primeComplexLogDef_2 sh σ (2 + t * I) pj * complexDef_342 ξ h (2 + t * I)‖) =
          fun pj => ‖primeComplexLogDef_2 sh σ 2 pj‖ * ∫ t : ℝ, ‖complexDef_342 ξ h (2 + t * I)‖ := by
      funext pj
      simp_rw [hnorm]
      exact integral_const_mul _ _
    rw [e]
    exact (MeasurableMeasureNs64.norm_lem_14 D σ).mul_right _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have aux_sym_2202 : ∀ t : ℝ, ∑' pj : ℕ × ℕ, primeComplexLogDef_2 sh σ (2 + t * I) pj * complexDef_342 ξ h (2 + t * I) =
      D.complexCardSumDef σ ξ h (2 + t * I) := by
    intro t
    have hs := D.aux_sym_10313 σ (2 + t * I) (by norm_num)
    rw [tsum_mul_right, hs.tsum_eq]
    simp only [AuxNs208.complexCardSumDef, logDeriv_apply]
  simp_rw [aux_sym_2202] at hS
  convert hS.mul_left (1 / (2 * (Real.pi : ℂ))) using 1
  funext pj
  exact (MeasurableMeasureNs64.integral_complex_lem_14 hξ hh σ pj).symm

end aux_sym_10207
