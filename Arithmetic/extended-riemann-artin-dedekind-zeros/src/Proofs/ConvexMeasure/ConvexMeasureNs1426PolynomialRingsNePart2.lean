module

public import Proofs.SchemesCurves.SpecAbelianHeightsEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs884Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1768
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

def polynomial_rings_ne_zero_of_card_lem (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem measurable_prime_lt_lem : Measurable (polynomial_rings_ne_zero_of_card_lem p) := by
  unfold polynomial_rings_ne_zero_of_card_lem
  exact Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)

omit [Fact p.Prime] in
theorem convex_measure_lt_lem_354 {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) :
    polynomial_rings_ne_zero_of_card_lem p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold polynomial_rings_ne_zero_of_card_lem
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), (div_lt_iff₀ hp).2 (by nlinarith [hx.2])⟩

def pull (γ : ConvexMeasureNs884 (p := p)) (x : ℝ) : ℝ := γ.1 (polynomial_rings_ne_zero_of_card_lem p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : ConvexMeasureNs34 a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (polynomial_rings_ne_zero_of_card_lem p)
theorem integral_eq_lem_48 (γ γ' : ConvexMeasureNs884 (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hγ : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) :=
    γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [Spec.m, integral_map measurable_prime_lt_lem.aemeasurable hγ.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul
      (show Measurable fun x : ℝ => (x⁻¹ * x⁻¹).toNNReal by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring

theorem convex_measure_eq_of_measurable_lem_144 [IsAlgClosed K] (hM : M.mass_2 = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).ConvexMeasureNs1760 := by
  have h1 : ConvexMeasureNs1540 S.n fun _ => (1 : ℝ) := .const zero_le_one
  refine ConvexMeasureNs1760.poly_tot_deg_mem_of_mvpoly_lem hM (S.J.convex_measure_prop_lem_1684 (h1.convex_measure_prop_of_measurable_lem_4 hA) (h1.convex_measure_prop_of_measurable_lem_4 hA.compl) h1
    (ae_of_all _ fun x => ?_)) ?_ S.injDef_56
  · by_cases hx : x ∈ A <;> simp [hx]
  · rw [S.J.tensorLiouvilleDef_126 (h1.convex_measure_prop_of_measurable_lem_4 hA) (h1.convex_measure_prop_of_measurable_lem_4 hA.compl)]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [hx])

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem convex_measure_eq_lem_4502 (γ : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs1540 S.n (pull γ) := by
  obtain ⟨B, hB⟩ := γ.2.2
  refine .measurable_le_lem ((γ.2.1.comp measurable_prime_lt_lem).coe_nnreal_real.mul measurable_inv) B
    (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hγ : γ.1 (polynomial_rings_ne_zero_of_card_lem p x) ≤ B := hB ⟨_, convex_measure_lt_lem_354 h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (NNReal.coe_nonneg _) (inv_nonneg.2 (by linarith)),
    (mul_le_of_le_one_right (NNReal.coe_nonneg _) (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem convex_measure_prop_lem_1240 [IsAlgClosed K] (hM : M.mass_2 = 1) (I : Set ℝ) (γ : ConvexMeasureNs884 (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).ConvexMeasureNs1760 := by
  set G := polynomial_rings_ne_zero_of_card_lem p ⁻¹' {μ | γ.1 μ ≠ 0}
  have hG : MeasurableSet G := measurable_prime_lt_lem (γ.2.1 (measurableSet_singleton 0)).compl
  have h1 : ConvexMeasureNs1540 S.n fun _ => (1 : ℝ) := .const zero_le_one
  set c : ℝ≥0 := (p : ℝ≥0) ^ (-1 : ℤ)
  have hP : MeasurableSet (Iio (p : ℝ)) := measurableSet_Iio
  have hA := h1.convex_measure_prop_of_measurable_lem_4 (hG.inter hP)
  have hB := h1.convex_measure_prop_of_measurable_lem_4 (hG.diff hP)
  have hB' := hB.smul c
  have hX := S.convex_measure_eq_of_measurable_lem_144 hM (hG.inter hP)
  refine ConvexMeasureNs1760.core_arithmetic_prop_lem_8 hM (S.J.convex_measure_prop_lem_1684 hA hB' (S.convex_measure_eq_lem_4502 h₁ h₂ γ) ?_) ?_ hX
    (ConvexMeasureNs1760.congr hM ((S.convex_measure_eq_of_measurable_lem_144 hM (hG.diff hP)).convex_measure_ne_zero_lem_150 hM (-1))
      (tensor_liouville_eq_lem_148 (S.J.convex_measure_eq_lem_2526 c hB hB' (ae_of_all _ fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hw := convex_measure_lt_lem_354 h₁ h₂ hx
    have hw0 : 0 < polynomial_rings_ne_zero_of_card_lem p x := by linarith [hw.1]
    have e : polynomial_rings_ne_zero_of_card_lem p x = if x < p then x else x / p := rfl
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases hI : polynomial_rings_ne_zero_of_card_lem p x ∈ I <;> by_cases hxp : x < p <;>
      simp [G, pull, c, h, hI, hxp, hw0, max_eq_left hw0.le] <;> simp [e, hxp] <;>
      field_simp
  · rw [S.J.tensorLiouvilleDef_126 hA hB']
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ G ∩ Iio (p : ℝ) <;> simp_all)

include S in
theorem convex_measure_nonempty_lem_14 [IsAlgClosed K] (hM : M.mass_2 = 1) : Nonempty (ConvexMeasureNs1978 X) := by
  have hlo : 0 < lo := by linarith
  have hi := S.integral_ne_zero_lem_2 hlo
  have : IsFiniteMeasure (S.n.withDensity fun x => ((x⁻¹ * x⁻¹).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal (hi.integrable_abs_integral_eq_lem hi).2
  have hadm := S.convex_measure_eq_lem_4502 h₁ h₂
  exact ⟨{
    m := S.m
    fin := by unfold Spec.m; infer_instance
    supp := by
      rw [Spec.m, Measure.map_apply measurable_prime_lt_lem measurableSet_Ico.compl]
      exact withDensity_absolutelyContinuous _ _
        (ae_iff.1 (S.supp.mono fun x hx => convex_measure_lt_lem_354 h₁ h₂ hx))
    convex_measure_ne_zero_lem_166 := fun γ => S.J.I (pull γ)
    add := fun γ γ' h_step_hyp_36504 h => S.J.convex_measure_prop_lem_1684 (hadm γ) (hadm γ') (hadm h_step_hyp_36504)
      (ae_of_all _ fun x => by simp [pull, h, add_mul])
    smul := fun c γ γ' h => S.J.convex_measure_eq_lem_2526 c (hadm γ) (hadm γ')
      (ae_of_all _ fun x => by simp [pull, h, mul_assoc])
    integral_eq_lem_164 := fun γ γ' => (S.J.tensorLiouvilleDef_126 (hadm γ) (hadm γ')).trans (S.integral_eq_lem_48 γ γ')
    one := tensor_liouville_eq_lem_122 (S.J.sum_eq_lem_4 (S.integral_ne_zero_lem_2 hlo) (hadm _)
      (ae_of_all _ fun x => by simp [pull, ConvexMeasureNs884.const])) (S.schemes_curves_eq_lem_1440 hlo)
    prop_fld_442 := fun I γ h => S.convex_measure_prop_lem_1240 h₁ h₂ hM I γ h }⟩

end Spec

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
