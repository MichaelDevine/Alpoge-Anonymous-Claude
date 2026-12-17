import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

theorem aux_lem_27387 : auxDef_11314 := by
  intro aux_sym_8456 n X _ U _ C a hp
  have aux_sym_2202 : ∀ (x : U.Ω) (η : AuxNs5459.AuxStruct22 n), C.p x = aux_sym_240 a η →
      (x : X) ∈ (U.slice a).Ω ∧ (U.slice a).p (x : X) = η := by
    intro x η hx
    have h : U.p (x : X) = aux_sym_240 a η := by rw [← hp]; exact hx
    refine ⟨⟨x.2, ?_⟩, ?_⟩
    · rw [h]; simp [aux_sym_240]
    · show Fin.tail (U.p (x : X)) = η
      rw [h]; simp [aux_sym_240]
  refine ⟨fun f hf O σ hσ => ?_, fun g g' hg => ?_⟩
  · obtain ⟨hO, -, hc, h_step_31567⟩ := hσ
    have he : Continuous (aux_sym_240 a) := ((aux_sym_8456 n a).2.1).continuous
    have hs : (U.slice a).auxDef_2664 (aux_sym_240 a ⁻¹' O) (fun η => (σ (aux_sym_240 a η) : X)) := by
      refine ⟨hO.preimage he, ?_, fun η hη => aux_sym_2202 _ η (h_step_31567 _ hη)⟩
      exact continuous_subtype_val.comp_continuousOn
        (hc.comp he.continuousOn (fun η hη => hη))
    exact hf _ _ hs
  · unfold AuxNs2555.aux_sym_7183 aux_sym_2191.aux_sym_127
    refine MeasureTheory.lintegral_mono fun η => ?_
    have hmem : ∀ x : C.p ⁻¹' {aux_sym_240 a η}, ((x : U.Ω) : X) ∈ (U.slice a).aux_sym_124 η := by
      intro x
      obtain ⟨h1, h2⟩ := aux_sym_2202 (x : U.Ω) η x.2
      exact ⟨h1, h2⟩
    let i : C.p ⁻¹' {aux_sym_240 a η} → (U.slice a).aux_sym_124 η := fun x => ⟨((x : U.Ω) : X), hmem x⟩
    have hi : Function.Injective i := by
      intro x y hxy
      simp only [i, Subtype.mk.injEq] at hxy
      exact Subtype.ext (Subtype.ext hxy)
    calc ∑' x : C.p ⁻¹' {aux_sym_240 a η}, g x
        ≤ ∑' x : C.p ⁻¹' {aux_sym_240 a η}, g' (i x : X) := ENNReal.tsum_le_tsum fun x => hg x
      _ ≤ ∑' y : (U.slice a).aux_sym_124 η, g' y :=
          ENNReal.tsum_comp_le_tsum_of_injective hi (fun y : (U.slice a).aux_sym_124 η => g' y)

end aux_sym_5167.aux_sym_7962.AuxNs289
