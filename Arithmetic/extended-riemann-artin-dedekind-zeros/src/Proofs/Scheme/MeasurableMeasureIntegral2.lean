module

public import Proofs.Scheme.MeasureIntegralSchemeLe2
public import Proofs.Measure.MeasurableMeasureIntegrable98

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4545
open aux_sym_10020 AuxNs355 AuxNs112 MeasurableMeasureNs103
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

def aux_decl_32 (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem measurable_lem_56 : Measurable (aux_decl_32 p) := by
  unfold aux_decl_32
  exact Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)

omit [Fact p.Prime] in
theorem aux_mem_lem_2472 {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) :
    aux_decl_32 p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold aux_decl_32
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), (div_lt_iff₀ hp).2 (by nlinarith [hx.2])⟩

def pull (γ : aux_sym_4209 (p := p)) (x : ℝ) : ℝ := γ.1 (aux_decl_32 p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : AuxNs112 a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (aux_decl_32 p)
theorem integral_eq_lem_14 (γ γ' : aux_sym_4209 (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hγ : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) :=
    γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [Spec.m, integral_map measurable_lem_56.aemeasurable hγ.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul
      (show Measurable fun x : ℝ => (x⁻¹ * x⁻¹).toNNReal by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring

theorem indicator_of_measurable_lem_4 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).AuxNs5483 := by
  have h1 : aux_sym_7570 S.n fun _ => (1 : ℝ) := .const zero_le_one
  refine AuxNs5483.aux_decl_365 hM (S.J.aux_lem_30756 (h1.aux_decl_155 hA) (h1.aux_decl_155 hA.compl) h1
    (ae_of_all _ fun x => ?_)) ?_ S.aux_sym_4357
  · by_cases hx : x ∈ A <;> simp [hx]
  · rw [S.J.aux_sym_6129 (h1.aux_decl_155 hA) (h1.aux_decl_155 hA.compl)]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [hx])

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem aux_lem_20089 (γ : aux_sym_4209 (p := p)) : aux_sym_7570 S.n (pull γ) := by
  obtain ⟨B, hB⟩ := γ.2.2
  refine .aux_lem_216 ((γ.2.1.comp measurable_lem_56).coe_nnreal_real.mul measurable_inv) B
    (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hγ : γ.1 (aux_decl_32 p x) ≤ B := hB ⟨_, aux_mem_lem_2472 h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (NNReal.coe_nonneg _) (inv_nonneg.2 (by linarith)),
    (mul_le_of_le_one_right (NNReal.coe_nonneg _) (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem of_indicator_lem_3 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (I : Set ℝ) (γ : aux_sym_4209 (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).AuxNs5483 := by
  set G := aux_decl_32 p ⁻¹' {μ | γ.1 μ ≠ 0}
  have hG : MeasurableSet G := measurable_lem_56 (γ.2.1 (measurableSet_singleton 0)).compl
  have h1 : aux_sym_7570 S.n fun _ => (1 : ℝ) := .const zero_le_one
  set c : ℝ≥0 := (p : ℝ≥0) ^ (-1 : ℤ)
  have hP : MeasurableSet (Iio (p : ℝ)) := measurableSet_Iio
  have hA := h1.aux_decl_155 (hG.inter hP)
  have hB := h1.aux_decl_155 (hG.diff hP)
  have hB' := hB.smul c
  have hX := S.indicator_of_measurable_lem_4 hM (hG.inter hP)
  refine AuxNs5483.aux_sym_39 hM (S.J.aux_lem_30756 hA hB' (S.aux_lem_20089 h₁ h₂ γ) ?_) ?_ hX
    (AuxNs5483.congr hM ((S.indicator_of_measurable_lem_4 hM (hG.diff hP)).nnreal_lem_42 hM (-1))
      (aux_lem_5075 (S.J.of_nnreal_lem_157 c hB hB' (ae_of_all _ fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hw := aux_mem_lem_2472 h₁ h₂ hx
    have hw0 : 0 < aux_decl_32 p x := by linarith [hw.1]
    have e : aux_decl_32 p x = if x < p then x else x / p := rfl
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases hI : aux_decl_32 p x ∈ I <;> by_cases hxp : x < p <;>
      simp [G, pull, c, h, hI, hxp, hw0, max_eq_left hw0.le] <;> simp [e, hxp] <;>
      field_simp
  · rw [S.J.aux_sym_6129 hA hB']
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ G ∩ Iio (p : ℝ) <;> simp_all)

include S in
theorem aux_sym_8417 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) : Nonempty (AuxNs6157 X) := by
  have hlo : 0 < lo := by linarith
  have hi := S.aux_lem_4628 hlo
  have : IsFiniteMeasure (S.n.withDensity fun x => ((x⁻¹ * x⁻¹).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal (hi.aux_sym_75 hi).2
  have hadm := S.aux_lem_20089 h₁ h₂
  exact ⟨{
    m := S.m
    fin := by unfold Spec.m; infer_instance
    supp := by
      rw [Spec.m, Measure.map_apply measurable_lem_56 measurableSet_Ico.compl]
      exact withDensity_absolutelyContinuous _ _
        (ae_iff.1 (S.supp.mono fun x hx => aux_mem_lem_2472 h₁ h₂ hx))
    aux_sym_8338 := fun γ => S.J.I (pull γ)
    add := fun γ γ' h_step_32211 h => S.J.aux_lem_30756 (hadm γ) (hadm γ') (hadm h_step_32211)
      (ae_of_all _ fun x => by simp [pull, h, add_mul])
    smul := fun c γ γ' h => S.J.of_nnreal_lem_157 c (hadm γ) (hadm γ')
      (ae_of_all _ fun x => by simp [pull, h, mul_assoc])
    aux_sym_4277 := fun γ γ' => (S.J.aux_sym_6129 (hadm γ) (hadm γ')).trans (S.integral_eq_lem_14 γ γ')
    one := aux_lem_4045 (S.J.aux_decl_23 (S.aux_lem_4628 hlo) (hadm _)
      (ae_of_all _ fun x => by simp [pull, aux_sym_4209.const])) (S.aux_lem_11743 hlo)
    indicator_fld := fun I γ h => S.of_indicator_lem_3 h₁ h₂ hM I γ h }⟩

end Spec

end aux_sym_4249.aux_sym_1256.AuxNs4545
