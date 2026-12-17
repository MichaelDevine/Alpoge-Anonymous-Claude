module

public import Proofs.Measure.MeasurableMeasureIntegrable21
public import Proofs.Measure.MeasureIntegrableIntegralEq14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L] {χ ψ : L → ℝ} {x y : aux_sym_6440 L}

def auxDef_13798 (χ : L → ℝ) (x : aux_sym_6440 L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem integral_eq_of_integrable_lem_4 (int : Integrable (auxDef_13798 χ x)) : integralDef_6 χ x = ∫ a, auxDef_13798 χ x a :=
  integral_le_of_integrable_lem_4 int

theorem aux_eq_zero_lem_185 (h₀ : χ ⊥ = 0) : integralDef_6 χ (0 : aux_sym_6440 L) = 0 := by rw [← aux_eq_zero_lem_892, aux_eq_lem_6874 h₀, h₀]

theorem aux_eq_lem_2115 (c : ℝ) (χ : L → ℝ) (x : aux_sym_6440 L) : integralDef_6 (fun S => c * χ S) x = c * integralDef_6 χ x := by
  simp only [integralDef_6, ← mul_sub, integral_const_mul, mul_add]

private theorem integral_eq_of_measurable_lem_2 {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (aux_sym_940 : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  classical
  rw [← integral_indicator hs, ← integral_indicator hs, ← smul_eq_mul, ← abs_of_pos ht,
    ← Measure.integral_comp_div, abs_of_pos ht]
  exact integral_congr_ae (.of_forall fun a => by simp only [indicator_apply, aux_sym_940])

theorem eq_of_nnreal_lem_50 (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : aux_sym_6440 L) : integralDef_6 χ (t • x) = t * integralDef_6 χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_eq_zero_lem_185 h₀, NNReal.coe_zero, zero_mul]
  have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  simp only [integralDef_6, aux_sym_10291 ht, mul_add]
  rw [integral_eq_of_measurable_lem_2 measurableSet_Ioi pos (fun a => by simp [div_pos_iff_of_pos_right pos])
      fun a => χ (x.step a),
    integral_eq_of_measurable_lem_2 measurableSet_Iic pos (fun a => by simp [div_le_iff₀ pos]) fun a => χ (x.step a) - χ ⊤]

theorem integral_eq_of_ennreal_nnreal_lem_2 {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : aux_sym_6440 L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [aux_sym_8603, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := by simpa
  have := lintegral_map_equiv (μ := volume) (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
  rw [MeasurableEquiv.coe_mulRight₀, Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv,
    abs_of_nonneg t.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul] at this
  simp only [aux_sym_10291 ht, div_eq_mul_inv, this]

theorem dist_le_of_integrable_lem {C : ℝ} (hC : 0 ≤ C) (aux_sym_10973 : ∀ S T, χ S - χ T ≤ C * aux_decl_247 S T)
    (hx : Integrable (auxDef_13798 χ x)) (hy : Integrable (auxDef_13798 χ y)) :
    integralDef_6 χ x - integralDef_6 χ y ≤ C * √(aux_sym_127 L) * dist x y := by
  rw [integral_eq_of_integrable_lem_4 hx, integral_eq_of_integrable_lem_4 hy, ← integral_sub hx hy, mul_assoc]
  refine (integral_mono (hx.sub hy) ((integral_le_lem_29 x y).1.const_mul C) fun a => ?_).trans ?_
  · simpa only [Pi.sub_apply, auxDef_13798, sub_sub_sub_cancel_right] using aux_sym_10973 _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_le_lem_29 x y).2 hC

theorem _root_.aux_sym_4249.AuxStruct315.aux_le_lem_6940 {C : ℝ} (aux_sym_700 : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T))
    (S T : L) : χ S - χ T ≤ C * aux_decl_247 S T := by
  have h₁ := (abs_le.1 (aux_sym_700 S (S ⊓ T) inf_le_left)).2
  have h₂ := (abs_le.1 (aux_sym_700 T (S ⊓ T) inf_le_right)).1
  rw [aux_eq_lem_1684]
  linarith

theorem integrable_of_measurable_lem_2 {lo hi : ℝ → ℝ} (aux_sym_8596 : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (auxDef_13798 χ x) :=
  integrable_of_le_of_le (aux_sym_8596.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => sub_le_sub_right (le a).1 _)
    (.of_forall fun a => sub_le_sub_right (le a).2 _) hlo hhi

theorem mem_of_nnreal_lem_10 (A : ℝ≥0) (x : aux_sym_6440 L) : x.aux_decl_133 A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [aux_sym_7525, aux_eq_lem_5913, aux_sym_8603]
    split_ifs <;> first | exact le_top | exact inf_le_left | exact inf_le_right | linarith [A.coe_nonneg]
  · rw [aux_sym_7525, aux_eq_lem_760, aux_sym_8603]
    split_ifs <;> first | exact bot_le | exact le_sup_left | exact le_sup_right | linarith [A.coe_nonneg]

end aux_sym_6440
end aux_sym_4249
