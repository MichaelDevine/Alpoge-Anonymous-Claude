module

public import Proofs.Scheme.MeasureIntegralSchemeLe
public import Proofs.Measure.MeasurableMeasureIntegrable20

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4545
open aux_sym_10020 AuxNs355 AuxNs112 MeasurableMeasureNs103
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

def aux_decl_32 (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem measurable_lem_56 : Measurable (aux_decl_32 p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
omit [Fact p.Prime] in
theorem aux_mem_lem_2472 {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) : aux_decl_32 p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold aux_decl_32
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), ((div_le_iff₀' hp).2 hx.2).trans_lt h₂⟩
def pull (γ : aux_sym_4209 (p := p)) (x : ℝ) : ℝ := γ.1 (aux_decl_32 p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : AuxNs112 a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (aux_decl_32 p)
theorem integral_eq_lem_14 (γ γ' : aux_sym_4209 (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hm : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [m, integral_map measurable_lem_56.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring
theorem indicator_of_measurable_lem_4 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).AuxNs5483 := by
  have a₁ : aux_sym_7570 S.n fun _ => 1 := .const zero_le_one
  refine AuxNs5483.aux_decl_365 hM (S.J.aux_lem_30756 (a₁.aux_decl_155 hA) (a₁.aux_decl_155 hA.compl) a₁
    (.of_forall fun x => (indicator_self_add_compl_apply A (fun _ => 1) x).symm)) ?_ S.aux_sym_4357
  rw [S.J.aux_sym_6129 (a₁.aux_decl_155 hA) (a₁.aux_decl_155 hA.compl)]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem aux_lem_20089 (γ : aux_sym_4209 (p := p)) : aux_sym_7570 S.n (pull γ) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine .aux_lem_216 ((γ.2.1.comp measurable_lem_56).coe_nnreal_real.mul measurable_inv) C (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hx0 : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx1)
  have hγ : (γ.1 (aux_decl_32 p x) : ℝ) ≤ C := hC ⟨_, aux_mem_lem_2472 h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (γ.1 _).2 hx0, (mul_le_of_le_one_right (γ.1 _).2 (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem of_indicator_lem_3 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (I : Set ℝ) (γ : aux_sym_4209 (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).AuxNs5483 := by
  have hp : (0 : ℝ) < p := by linarith
  have a₁ : aux_sym_7570 S.n fun _ => 1 := .const zero_le_one
  let T := {x | γ.1 (aux_decl_32 p x) ≠ 0}
  have hT : MeasurableSet T := (γ.2.1.comp measurable_lem_56) (measurableSet_singleton 0).compl
  have hA : MeasurableSet (T ∩ Iio (p : ℝ)) := hT.inter measurableSet_Iio
  have hB : MeasurableSet (T ∩ Ici (p : ℝ)) := hT.inter measurableSet_Ici
  have aux_sym_2081 := (a₁.aux_decl_155 hB).smul ((p : ℝ≥0) ^ (-1 : ℤ))
  refine AuxNs5483.aux_sym_39 hM (S.J.aux_lem_30756 (a₁.aux_decl_155 hA) aux_sym_2081 (S.aux_lem_20089 h₁ h₂ γ) ?_) ?_ (S.indicator_of_measurable_lem_4 hM hA)
    (((S.indicator_of_measurable_lem_4 hM hB).nnreal_lem_42 hM (-1)).congr hM
      (aux_lem_5075 (S.J.of_nnreal_lem_157 _ (a₁.aux_decl_155 hB) aux_sym_2081 (.of_forall fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases h_step_14262 : x ∈ T
    · have hw : (γ.1 (aux_decl_32 p x) : ℝ) = aux_decl_32 p x := by
        have hI : aux_decl_32 p x ∈ I := mem_of_indicator_ne_zero (h _ ▸ show γ.1 (aux_decl_32 p x) ≠ 0 from h_step_14262)
        rw [h, indicator_of_mem hI, Real.coe_toNNReal _ (zero_le_one.trans (aux_mem_lem_2472 h₁ h₂ hx).1)]
      rw [pull, hw, aux_decl_32]
      by_cases hxp : x < p
      · simp [h_step_14262, hxp, hx0]
      · simp only [hxp, ite_false, mem_inter_iff, h_step_14262, mem_Iio, and_false, not_false_eq_true, indicator_of_notMem,
          mem_Ici, not_lt.1 hxp, and_self, indicator_of_mem, zpow_neg, zpow_one, NNReal.coe_inv, NNReal.coe_natCast]
        field_simp
        ring
    · have h0 : γ.1 (aux_decl_32 p x) = 0 := not_not.1 h_step_14262
      simp [pull, h_step_14262, h0]
  · rw [S.J.aux_sym_6129 (a₁.aux_decl_155 hA) aux_sym_2081]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x < p <;> simp [hx]

include S in
theorem aux_sym_8417 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) : Nonempty (AuxNs6157 X) := by
  have hlo : 0 < lo := zero_lt_one.trans h₁
  have hz := S.aux_lem_4628 hlo
  have hγ := S.aux_lem_20089 h₁ h₂
  have hfin : IsFiniteMeasure (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal (hz.aux_sym_75 hz).hasFiniteIntegral
  refine ⟨{ m := S.m
            fin := by unfold m; infer_instance
            supp := ?_
            aux_sym_8338 := fun γ => S.J.I (pull γ)
            add := fun γ γ' h_step_32211 h => S.J.aux_lem_30756 (hγ _) (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, add_mul])
            smul := fun c γ γ' h => S.J.of_nnreal_lem_157 c (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, mul_assoc])
            aux_sym_4277 := fun γ γ' => (S.J.aux_sym_6129 (hγ _) (hγ _)).trans (S.integral_eq_lem_14 γ γ')
            one := aux_lem_4045 (S.J.aux_decl_23 hz (hγ _) (.of_forall fun x => by simp [pull, aux_sym_4209.const])) (S.aux_lem_11743 hlo)
            indicator_fld := S.of_indicator_lem_3 h₁ h₂ hM }⟩
  rw [m, Measure.map_apply measurable_lem_56 measurableSet_Ico.compl]
  exact withDensity_absolutelyContinuous _ _ (S.supp.mono fun x hx => aux_mem_lem_2472 h₁ h₂ hx)
end Spec

end aux_sym_4249.aux_sym_1256.AuxNs4545
