module

public import Proofs.SchemesCurves.SpecAbelianHeightsEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs884

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1768
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

def polynomial_rings_ne_zero_of_card_lem (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem measurable_prime_lt_lem : Measurable (polynomial_rings_ne_zero_of_card_lem p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
omit [Fact p.Prime] in
theorem convex_measure_lt_lem_354 {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) : polynomial_rings_ne_zero_of_card_lem p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold polynomial_rings_ne_zero_of_card_lem
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), ((div_le_iff₀' hp).2 hx.2).trans_lt h₂⟩
def pull (γ : ConvexMeasureNs884 (p := p)) (x : ℝ) : ℝ := γ.1 (polynomial_rings_ne_zero_of_card_lem p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : ConvexMeasureNs34 a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (polynomial_rings_ne_zero_of_card_lem p)
theorem integral_eq_lem_48 (γ γ' : ConvexMeasureNs884 (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hm : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [m, integral_map measurable_prime_lt_lem.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring
theorem convex_measure_eq_of_measurable_lem_144 [IsAlgClosed K] (hM : M.mass_2 = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).ConvexMeasureNs1760 := by
  have a₁ : ConvexMeasureNs1540 S.n fun _ => 1 := .const zero_le_one
  refine ConvexMeasureNs1760.poly_tot_deg_mem_of_mvpoly_lem hM (S.J.convex_measure_prop_lem_1684 (a₁.convex_measure_prop_of_measurable_lem_4 hA) (a₁.convex_measure_prop_of_measurable_lem_4 hA.compl) a₁
    (.of_forall fun x => (indicator_self_add_compl_apply A (fun _ => 1) x).symm)) ?_ S.injDef_56
  rw [S.J.tensorLiouvilleDef_126 (a₁.convex_measure_prop_of_measurable_lem_4 hA) (a₁.convex_measure_prop_of_measurable_lem_4 hA.compl)]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem convex_measure_eq_lem_4502 (γ : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs1540 S.n (pull γ) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine .measurable_le_lem ((γ.2.1.comp measurable_prime_lt_lem).coe_nnreal_real.mul measurable_inv) C (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hx0 : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx1)
  have hγ : (γ.1 (polynomial_rings_ne_zero_of_card_lem p x) : ℝ) ≤ C := hC ⟨_, convex_measure_lt_lem_354 h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (γ.1 _).2 hx0, (mul_le_of_le_one_right (γ.1 _).2 (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem convex_measure_prop_lem_1240 [IsAlgClosed K] (hM : M.mass_2 = 1) (I : Set ℝ) (γ : ConvexMeasureNs884 (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).ConvexMeasureNs1760 := by
  have hp : (0 : ℝ) < p := by linarith
  have a₁ : ConvexMeasureNs1540 S.n fun _ => 1 := .const zero_le_one
  let T := {x | γ.1 (polynomial_rings_ne_zero_of_card_lem p x) ≠ 0}
  have hT : MeasurableSet T := (γ.2.1.comp measurable_prime_lt_lem) (measurableSet_singleton 0).compl
  have hA : MeasurableSet (T ∩ Iio (p : ℝ)) := hT.inter measurableSet_Iio
  have hB : MeasurableSet (T ∩ Ici (p : ℝ)) := hT.inter measurableSet_Ici
  have core_arithmetic_mem_lem_248 := (a₁.convex_measure_prop_of_measurable_lem_4 hB).smul ((p : ℝ≥0) ^ (-1 : ℤ))
  refine ConvexMeasureNs1760.core_arithmetic_prop_lem_8 hM (S.J.convex_measure_prop_lem_1684 (a₁.convex_measure_prop_of_measurable_lem_4 hA) core_arithmetic_mem_lem_248 (S.convex_measure_eq_lem_4502 h₁ h₂ γ) ?_) ?_ (S.convex_measure_eq_of_measurable_lem_144 hM hA)
    (((S.convex_measure_eq_of_measurable_lem_144 hM hB).convex_measure_ne_zero_lem_150 hM (-1)).congr hM
      (tensor_liouville_eq_lem_148 (S.J.convex_measure_eq_lem_2526 _ (a₁.convex_measure_prop_of_measurable_lem_4 hB) core_arithmetic_mem_lem_248 (.of_forall fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases h_step_hyp_16180 : x ∈ T
    · have hw : (γ.1 (polynomial_rings_ne_zero_of_card_lem p x) : ℝ) = polynomial_rings_ne_zero_of_card_lem p x := by
        have hI : polynomial_rings_ne_zero_of_card_lem p x ∈ I := mem_of_indicator_ne_zero (h _ ▸ show γ.1 (polynomial_rings_ne_zero_of_card_lem p x) ≠ 0 from h_step_hyp_16180)
        rw [h, indicator_of_mem hI, Real.coe_toNNReal _ (zero_le_one.trans (convex_measure_lt_lem_354 h₁ h₂ hx).1)]
      rw [pull, hw, polynomial_rings_ne_zero_of_card_lem]
      by_cases hxp : x < p
      · simp [h_step_hyp_16180, hxp, hx0]
      · simp only [hxp, ite_false, mem_inter_iff, h_step_hyp_16180, mem_Iio, and_false, not_false_eq_true, indicator_of_notMem,
          mem_Ici, not_lt.1 hxp, and_self, indicator_of_mem, zpow_neg, zpow_one, NNReal.coe_inv, NNReal.coe_natCast]
        field_simp
        ring
    · have h0 : γ.1 (polynomial_rings_ne_zero_of_card_lem p x) = 0 := not_not.1 h_step_hyp_16180
      simp [pull, h_step_hyp_16180, h0]
  · rw [S.J.tensorLiouvilleDef_126 (a₁.convex_measure_prop_of_measurable_lem_4 hA) core_arithmetic_mem_lem_248]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x < p <;> simp [hx]

include S in
theorem convex_measure_nonempty_lem_14 [IsAlgClosed K] (hM : M.mass_2 = 1) : Nonempty (ConvexMeasureNs1978 X) := by
  have hlo : 0 < lo := zero_lt_one.trans h₁
  have hz := S.integral_ne_zero_lem_2 hlo
  have hγ := S.convex_measure_eq_lem_4502 h₁ h₂
  have hfin : IsFiniteMeasure (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal (hz.integrable_abs_integral_eq_lem hz).hasFiniteIntegral
  refine ⟨{ m := S.m
            fin := by unfold m; infer_instance
            supp := ?_
            convex_measure_ne_zero_lem_166 := fun γ => S.J.I (pull γ)
            add := fun γ γ' h_step_hyp_36504 h => S.J.convex_measure_prop_lem_1684 (hγ _) (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, add_mul])
            smul := fun c γ γ' h => S.J.convex_measure_eq_lem_2526 c (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, mul_assoc])
            integral_eq_lem_164 := fun γ γ' => (S.J.tensorLiouvilleDef_126 (hγ _) (hγ _)).trans (S.integral_eq_lem_48 γ γ')
            one := tensor_liouville_eq_lem_122 (S.J.sum_eq_lem_4 hz (hγ _) (.of_forall fun x => by simp [pull, ConvexMeasureNs884.const])) (S.schemes_curves_eq_lem_1440 hlo)
            prop_fld_442 := S.convex_measure_prop_lem_1240 h₁ h₂ hM }⟩
  rw [m, Measure.map_apply measurable_prime_lt_lem measurableSet_Ico.compl]
  exact withDensity_absolutelyContinuous _ _ (S.supp.mono fun x hx => convex_measure_lt_lem_354 h₁ h₂ hx)
end Spec

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
