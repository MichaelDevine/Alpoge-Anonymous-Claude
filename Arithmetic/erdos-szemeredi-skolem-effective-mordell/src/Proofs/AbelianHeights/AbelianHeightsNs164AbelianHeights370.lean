module
public import Proofs.PolynomialRings.AbelianHeightsNs164MvpolyPolyPred146
public import Proofs.CoreArithmetic.NeronCoreArithmeticStruct492

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164
open NumberField IsDedekindDomain

private theorem abelian_heights_prop_lem_370 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop}
    (h : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], P L' K') :
    Eventually2 L K P :=
  ⟨L, inferInstance, inferInstance, RingHom.id L, fun L' K' _ _ _ _ _ _ _ => h L' K'⟩

private theorem abelian_heights_mem_lem_78 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ι : Type} (S : Finset ι)
    (Q : ι → ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop)
    (h : ∀ i ∈ S, Eventually2 L K (Q i)) :
    Eventually2 L K fun L' K' _ _ _ _ _ => ∀ i ∈ S, Q i L' K' := by
  classical
  induction S using Finset.induction_on with
  | empty => exact abelian_heights_prop_lem_370 fun _ _ _ _ _ _ _ i hi => by simp at hi
  | @insert i S _ ih =>
    obtain ⟨L₁, _, _, a, hL⟩ :=
      (h i (Finset.mem_insert_self i S)).core_arithmetic_eq_lem_264 (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb k hk => ?_⟩
    obtain ⟨h₁, h₂⟩ := hL L' K' b hb
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h₁
    · exact h₂ k hk

public theorem abelian_heights_eq_lem_844 : PrimeSpectrumStruct28 := by
  intro L K _ _ _ _ P S h₀ hS
  obtain ⟨L₁, _, _, a, hL⟩ := h₀.core_arithmetic_eq_lem_264 (abelian_heights_mem_lem_78 S
    (fun w L' K' _ _ _ _ _ => ∀ j : L →+* L',
      (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
      ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlace L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') hS)
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb j hj w' => ?_⟩
  obtain ⟨h₁, h₂⟩ := hL L' K' b hb
  by_cases hw : ∃ w ∈ S, @IsAbovePlace L L' _ _ _ _ j.toAlgebra w w'
  · obtain ⟨w, h_step_hyp_60128, hww'⟩ := hw
    exact h₂ w h_step_hyp_60128 j hj w' hww'
  · exact h₁ j hj w' fun w h_step_hyp_60128 hww' => hw ⟨w, h_step_hyp_60128, hww'⟩

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164
