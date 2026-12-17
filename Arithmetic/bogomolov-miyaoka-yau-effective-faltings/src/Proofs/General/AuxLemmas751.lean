import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

theorem aux_lem_31684 : auxDef_10821 := by
  intro centre aux_sym_2757 aux_sym_7174 aux_sym_4082 aux_sym_10308 baseField
    L K _ _ _ _ X Δ n p m τ f hΔ
  constructor
  · rintro ⟨hp, hr, ht⟩
    refine ⟨hp, hr, fun i O hO => ?_⟩
    obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
    obtain ⟨z, ι, aux_sym_5150, h_step_5714⟩ := ht i b q hq
    exact aux_sym_4082 L K X Δ n p m b q z ι _ O hΔ.2.2.1 aux_sym_5150 h_step_5714 hsub
  · intro hF
    obtain ⟨E, τ₀, f₀, hE, -, h_step_13602, hτ, hf⟩ := baseField L K X Δ p m τ f hF
    obtain rfl : (fun a => (τ₀ a : K)) = τ := funext hτ
    obtain rfl : (fun i => (f₀ i : K)) = f := funext hf
    obtain ⟨Y, -, hY⟩ := aux_sym_2757 L K X E hΔ.2.1 hE
    refine ⟨hF.1, hF.2.1, fun i b q hq => ?_⟩
    obtain ⟨z, ι, aux_sym_5150⟩ := hΔ.2.2.2 b q hq
    exact ⟨z, ι, aux_sym_5150, aux_sym_7174 L K X Δ n p m E Y τ₀ (f₀ i) b q z ι hΔ hY h_step_13602
      (aux_sym_10308 L K X Δ p m E Y τ₀ f₀ ⟨τ₀, h_step_13602⟩ hF i) hq aux_sym_5150⟩

end aux_sym_5167.AuxNs4562
