import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
theorem core_arithmetic_eq_lem_4222 : IsSurjLePred := by
  intro h_step_hyp_4060 F₀ F _ _ _ _ 𝒢 𝒢' ε X L hsurj hX
  have h_step_hyp_46974 : 𝒢'.WittSubspaceNs64 X L 𝒢'.D := ((h_step_hyp_4060 F 𝒢' 0 X L).2.1 hX).1
  have hinj : Function.Injective (Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e) := by
    rintro (a | a) (b | b) h
    · exact a.elim0
    · exact a.elim0
    · exact b.elim0
    · exact congrArg Sum.inr (ε.e.injective h)
  have h_eq_hyp_9734 : (Sum.elim (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)) =
      𝒢'.D ∘ Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e := by
    funext a
    rcases a with a | a
    · exact a.elim0
    · rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [h_eq_hyp_9734]
    exact h_step_hyp_46974.1.comp _ hinj
  · rintro (a | a) i
    · exact a.elim0
    · exact h_step_hyp_46974.2 (ε.e a) i
  · have h := Fintype.card_of_bijective (⟨ε.e.injective, hsurj⟩ : Function.Bijective ε.e)
    simpa using h

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
