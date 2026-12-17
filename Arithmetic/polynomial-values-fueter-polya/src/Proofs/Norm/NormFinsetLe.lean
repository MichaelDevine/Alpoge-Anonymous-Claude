module
public import Proofs.Complex.ComplexMod12

@[expose] public section

namespace aux_sym_5167.AuxNs6785.aux_sym_5642

private lemma aux_le_lem_887 {P Q : Prop} [Decidable P] [Decidable Q] {t : ℝ} (ht : 0 ≤ t) (h : P → Q) :
    (if P then t else 0) ≤ if Q then t else 0 := by
  split_ifs with hP hQ
  · exact le_rfl
  · exact absurd (h hP) hQ
  · exact ht
  · exact le_rfl

private lemma aux_le_lem_9673 {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} {_ : Decidable (P ∨ Q)} {t : ℝ} (ht : 0 ≤ t) :
    (if P ∨ Q then t else 0) ≤ (if P then t else 0) + if Q then t else 0 := by
  split_ifs <;> simp_all

theorem aux_lem_3720 : complexDef_111 := by
  classical
  intro d n R S a
  refine ⟨fun h => ?_, ?_, ?_⟩
  · unfold complexNormSumDef_9
    refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun x₃ _ =>
      Finset.sum_le_sum fun x₄ _ => aux_le_lem_887 (by positivity) (h x₁ x₂ x₃ x₄)
  · unfold complexNormSumDef_9
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun x₃ _ =>
      Finset.sum_le_sum fun x₄ _ => aux_le_lem_9673 (by positivity)
  · unfold complexNormSumDef_9
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
    rw [mul_right_comm (‖a x₁‖) (‖a x₃‖) (‖a x₂‖)]

end aux_sym_5167.AuxNs6785.aux_sym_5642
