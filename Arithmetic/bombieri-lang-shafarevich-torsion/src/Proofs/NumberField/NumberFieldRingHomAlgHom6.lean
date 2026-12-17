module
public import Proofs.NumberField.NumberFieldMvpolyRingHom4
public import Proofs.NumberField.NumberFieldIdealRingHomEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945
open NumberField IsDedekindDomain

private theorem of_number_field_lem_44 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop}
    (h : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], P L' K') :
    AuxNs50 L K P :=
  ⟨L, inferInstance, inferInstance, RingHom.id L, fun L' K' _ _ _ _ _ _ _ => h L' K'⟩

private theorem mem_of_number_field_finset_lem {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ι : Type} (S : Finset ι)
    (Q : ι → ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop)
    (h : ∀ i ∈ S, AuxNs50 L K (Q i)) :
    AuxNs50 L K fun L' K' _ _ _ _ _ => ∀ i ∈ S, Q i L' K' := by
  classical
  induction S using Finset.induction_on with
  | empty => exact of_number_field_lem_44 fun _ _ _ _ _ _ _ i hi => by simp at hi
  | @insert i S _ ih =>
    obtain ⟨L₁, _, _, a, hL⟩ :=
      (h i (Finset.mem_insert_self i S)).aux_decl_400 (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb k hk => ?_⟩
    obtain ⟨h₁, h₂⟩ := hL L' K' b hb
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h₁
    · exact h₂ k hk

public theorem aux_lem_8599 : numberFieldRingHomAlgHomDef_19 := by
  intro L K _ _ _ _ P S h₀ hS
  obtain ⟨L₁, _, _, a, hL⟩ := h₀.aux_decl_400 (mem_of_number_field_finset_lem S
    (fun w L' K' _ _ _ _ _ => ∀ j : L →+* L',
      (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
      ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlaceInternal L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') hS)
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb j hj w' => ?_⟩
  obtain ⟨h₁, h₂⟩ := hL L' K' b hb
  by_cases hw : ∃ w ∈ S, @IsAbovePlaceInternal L L' _ _ _ _ j.toAlgebra w w'
  · obtain ⟨w, h_step_53232, hww'⟩ := hw
    exact h₂ w h_step_53232 j hj w' hww'
  · exact h₁ j hj w' fun w h_step_53232 hww' => hw ⟨w, h_step_53232, hww'⟩

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945
