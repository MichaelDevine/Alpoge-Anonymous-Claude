import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

theorem convex_measure_mem_lem_434 : IsCoreArithmeticEqPred2410 := by
  intro primePrimeDef_28 n X _ U _ C a hp
  have matrix_linear_exists_lem_288 : ∀ (x : U.Ω) (η : Hyperbolic.Space2 n), C.p x = IsCoreArithmeticEqPred10 a η →
      (x : X) ∈ (U.slice a).Ω ∧ (U.slice a).p (x : X) = η := by
    intro x η hx
    have h : U.p (x : X) = IsCoreArithmeticEqPred10 a η := by rw [← hp]; exact hx
    refine ⟨⟨x.2, ?_⟩, ?_⟩
    · rw [h]; simp [IsCoreArithmeticEqPred10]
    · show Fin.tail (U.p (x : X)) = η
      rw [h]; simp [IsCoreArithmeticEqPred10]
  refine ⟨fun f hf O σ hσ => ?_, fun g g' hg => ?_⟩
  · obtain ⟨hO, -, hc, h_step_hyp_35794⟩ := hσ
    have he : Continuous (IsCoreArithmeticEqPred10 a) := ((primePrimeDef_28 n a).2.1).continuous
    have hs : (U.slice a).IsDiffOnDiffMemPred (IsCoreArithmeticEqPred10 a ⁻¹' O) (fun η => (σ (IsCoreArithmeticEqPred10 a η) : X)) := by
      refine ⟨hO.preimage he, ?_, fun η hη => matrix_linear_exists_lem_288 _ η (h_step_hyp_35794 _ hη)⟩
      exact continuous_subtype_val.comp_continuousOn
        (hc.comp he.continuousOn (fun η hη => hη))
    exact hf _ _ hs
  · unfold CoreArithmeticNs1474.sumIntegralDef_6 MatrixLinearNs626.mass_2
    refine MeasureTheory.lintegral_mono fun η => ?_
    have hmem : ∀ x : C.p ⁻¹' {IsCoreArithmeticEqPred10 a η}, ((x : U.Ω) : X) ∈ (U.slice a).abs_le_lem_6 η := by
      intro x
      obtain ⟨h1, h2⟩ := matrix_linear_exists_lem_288 (x : U.Ω) η x.2
      exact ⟨h1, h2⟩
    let i : C.p ⁻¹' {IsCoreArithmeticEqPred10 a η} → (U.slice a).abs_le_lem_6 η := fun x => ⟨((x : U.Ω) : X), hmem x⟩
    have hi : Function.Injective i := by
      intro x y hxy
      simp only [i, Subtype.mk.injEq] at hxy
      exact Subtype.ext (Subtype.ext hxy)
    calc ∑' x : C.p ⁻¹' {IsCoreArithmeticEqPred10 a η}, g x
        ≤ ∑' x : C.p ⁻¹' {IsCoreArithmeticEqPred10 a η}, g' (i x : X) := ENNReal.tsum_le_tsum fun x => hg x
      _ ≤ ∑' y : (U.slice a).abs_le_lem_6 η, g' y :=
          ENNReal.tsum_comp_le_tsum_of_injective hi (fun y : (U.slice a).abs_le_lem_6 η => g' y)

end Arithmetic2.MilnorWood.CoreArithmeticNs144
