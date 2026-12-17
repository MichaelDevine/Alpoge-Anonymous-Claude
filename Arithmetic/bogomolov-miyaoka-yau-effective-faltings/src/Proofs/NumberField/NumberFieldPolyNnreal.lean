import Proofs.Integration.IntegralNumberFieldPlace

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

theorem aux_lem_24344 : auxDef_6997 := by
  intro h_step_18731 aux_sym_2575 F K _ _ _ _ _ _ n C X Y g ν l hX hY hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨hc0, hD, hw⟩ := (aux_sym_2575 K X).2.2 Y
  have hcR : C.AuxNs243 F (Y.D X.x) := fun γ hγ => by rw [(h_step_18731 F K n C).1 Y hY γ X.x, hX γ hγ]
  refine ⟨fun w j => G w j * Y.D X.x ^ w, T, fun w aux_sym_5848 => ⟨(hw w).2.2 _ (G w) (h1 w aux_sym_5848).1, fun j γ hγ => by
    rw [map_mul, map_pow, (h1 w aux_sym_5848).2 j γ hγ, hcR γ hγ]⟩, fun v aux_sym_6589 => ?_⟩
  obtain ⟨hA, hB⟩ := h2 v aux_sym_6589
  refine ⟨fun w aux_sym_5848 a U ha aux_sym_4153 => ?_, fun V hV => ?_⟩
  · obtain ⟨V, hV, hU⟩ := hA w aux_sym_5848 a U ha aux_sym_4153
    refine ⟨V, hV, fun u hu => ?_⟩
    have hs : ∑ j, a j • (G w j * Y.D X.x ^ w) = (∑ j, a j • G w j) * Y.D X.x ^ w := by
      rw [Finset.sum_mul]; congr 1; funext j; rw [smul_mul_assoc]
    have e : (Y.D u / u) ^ w / ∑ j, a j • (G w j * Y.D X.x ^ w) = (X.D u / u) ^ w / ∑ j, a j • G w j := by
      rw [hD u, hs, mul_div_assoc, mul_pow, mul_comm (Y.D X.x ^ w),
        mul_div_mul_right _ _ (pow_ne_zero w hc0)]
    rw [e]; exact hU u hu
  · obtain ⟨θ, h_step_54337, h_step_14401, h_step_33481, h_step_24697⟩ := hB V hV
    have aux_sym_9303 := (hw 1).2.1 _ θ h_step_14401
    rw [pow_one] at aux_sym_9303
    refine ⟨θ * Y.D X.x, mul_ne_zero h_step_54337 hc0, aux_sym_9303, fun w aux_sym_5848 j => ?_, fun hT => ?_⟩
    · rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact h_step_33481 w aux_sym_5848 j
    · obtain ⟨h3, h4⟩ := h_step_24697 hT
      refine ⟨fun w aux_sym_5848 j => ?_, fun j hj => (hw 2).2.1 _ _ (h4 j hj)⟩
      rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact h3 w aux_sym_5848 j

end aux_sym_5167.AuxNs6225.AuxNs9
