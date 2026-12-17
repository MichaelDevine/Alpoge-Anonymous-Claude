module
public import Proofs.NumberField.NumberFieldPolyFinrankLe16
public import Proofs.NumberField.NumberFieldPlacePolyEq14
public import Proofs.NumberField.NumberFieldPolyMatrix15

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

theorem aux_lem_12819 : numberFieldRingHomDef_6 := by
  obtain ⟨C, hC, h⟩ := number_field_ne_zero_lem
  refine ⟨C, hC, fun F _ _ a b x y hy hΔ => ⟨aux_le_lem_9733 a b x, (h F a b x y hy hΔ).1,
    fun u hu => aux_eq_lem_900 hu a b x, (h F a b x y hy hΔ).2, fun E _ _ f => ?_⟩⟩
  have h := finrank_of_ring_hom_lem_2 f ![x ^ 6, a ^ 3, b ^ 2]
  have hf : f ∘ ![x ^ 6, a ^ 3, b ^ 2] = ![f x ^ 6, f a ^ 3, f b ^ 2] := by
    ext i; fin_cases i <;> simp
  rw [hf] at h
  simp only [auxDef_8140]
  rw [mul_comm (12 : ℝ), mul_comm (12 : ℝ), ← div_div, ← div_div, h]

end AuxNs3019.Integral
