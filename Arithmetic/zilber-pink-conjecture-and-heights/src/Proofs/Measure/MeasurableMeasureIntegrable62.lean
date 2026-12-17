module

public import Proofs.Measure.MeasurableMeasureIntegrable99
public import Proofs.Measure.MeasurableMeasureIntegrableEq42

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L] {χ ψ : L → ℝ} {x y : aux_sym_6440 L}

def auxDef_13798 (χ : L → ℝ) (x : aux_sym_6440 L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem integral_eq_of_integrable_lem_4 (int : Integrable (auxDef_13798 χ x)) :
    integralDef_6 χ x = ∫ a, auxDef_13798 χ x a :=
  integral_le_of_integrable_lem_4 int

theorem aux_eq_zero_lem_185 (h₀ : χ ⊥ = 0) : integralDef_6 χ (0 : aux_sym_6440 L) = 0 := by
  rw [integralDef_6, setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_,
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_, add_zero]
  · simp [aux_sym_8603, mem_Iic.1 ha]
  · simp [aux_sym_8603, not_le.2 (mem_Ioi.1 ha), h₀]

theorem aux_eq_lem_2115 (c : ℝ) (χ : L → ℝ) (x : aux_sym_6440 L) :
    integralDef_6 (fun S => c * χ S) x = c * integralDef_6 χ x := by
  simp only [integralDef_6, ← mul_sub, integral_const_mul, mul_add]

private theorem integral_eq_of_measurable_lem_2 {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (aux_sym_940 : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  have e : (s.indicator fun a => f (a / t)) = fun a => s.indicator f (a / t) := by
    ext a
    by_cases h : a ∈ s <;> simp [indicator, h, aux_sym_940]
  rw [← integral_indicator hs, ← integral_indicator hs, e, Measure.integral_comp_div, abs_of_pos ht,
    smul_eq_mul]

theorem eq_of_nnreal_lem_50 (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : aux_sym_6440 L) :
    integralDef_6 χ (t • x) = t * integralDef_6 χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [aux_eq_zero_lem_185 h₀]
  have ht' : (0 : ℝ) < t := by positivity
  simp only [integralDef_6, aux_sym_10291 ht]
  rw [integral_eq_of_measurable_lem_2 measurableSet_Ioi ht'
      (fun a => by simp [lt_div_iff₀ ht']) (fun a => χ (x.step a)),
    integral_eq_of_measurable_lem_2 measurableSet_Iic ht'
      (fun a => by simp [div_le_iff₀ ht']) (fun a => χ (x.step a) - χ ⊤),
    mul_add]

theorem integral_eq_of_ennreal_nnreal_lem_2 {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : aux_sym_6440 L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [aux_sym_8603, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 ht)
  have e := lintegral_map_equiv (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
    (μ := volume)
  rw [show ⇑(MeasurableEquiv.mulRight₀ _ ht') = (· * (t : ℝ)⁻¹) from rfl,
    Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv] at e
  simpa [aux_sym_10291 ht, div_eq_mul_inv] using e.symm

theorem dist_le_of_integrable_lem {C : ℝ} (hC : 0 ≤ C) (aux_sym_10973 : ∀ S T, χ S - χ T ≤ C * aux_decl_247 S T)
    (hx : Integrable (auxDef_13798 χ x)) (hy : Integrable (auxDef_13798 χ y)) :
    integralDef_6 χ x - integralDef_6 χ y ≤ C * √(aux_sym_127 L) * dist x y := by
  rw [integral_eq_of_integrable_lem_4 hx, integral_eq_of_integrable_lem_4 hy, ← integral_sub hx hy]
  have hd := integral_le_lem_29 x y
  calc _ ≤ ∫ a, C * aux_decl_247 (x.step a) (y.step a) :=
        integral_mono (hx.sub hy) (hd.1.const_mul C) fun a => by
          simp only [auxDef_13798, Pi.sub_apply]; linarith [aux_sym_10973 (x.step a) (y.step a)]
    _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hd.2 hC

theorem _root_.aux_sym_4249.AuxStruct315.aux_le_lem_6940 {C : ℝ}
    (aux_sym_700 : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T)) (S T : L) :
    χ S - χ T ≤ C * aux_decl_247 S T := by
  have hm : C * _ = C * _ := congrArg (C * ·) (AuxStruct315.aux_sym_4634 S T)
  rw [aux_decl_247]
  linarith [aux_sym_700 S (S ⊓ T) inf_le_left, aux_sym_700 T (S ⊓ T) inf_le_right,
    le_abs_self (χ S - χ (S ⊓ T)), neg_abs_le (χ T - χ (S ⊓ T))]

theorem integrable_of_measurable_lem_2 {lo hi : ℝ → ℝ} (aux_sym_8596 : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (auxDef_13798 χ x) := by
  refine integrable_of_le_of_le (aux_sym_8596.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => ?_) (.of_forall fun a => ?_)
    hlo hhi
  all_goals simp only [auxDef_13798]; linarith [le a]

theorem mem_of_nnreal_lem_10 (A : ℝ≥0) (x : aux_sym_6440 L) : x.aux_decl_133 A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> simp only [aux_eq_lem_5913, aux_eq_lem_760, aux_sym_8603, aux_sym_7525] <;>
    split_ifs <;> first
      | exact le_top | exact bot_le | exact inf_le_left | exact le_sup_left
      | (exfalso; linarith [A.coe_nonneg]) | simp

end aux_sym_6440
end aux_sym_4249
