import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Proofs.MvPolynomial.MvpolyPolyPowerSeriesEq
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective

noncomputable section

open Polynomial aux_sym_5167.V

namespace aux_sym_5167.AuxNs5216.AuxNs6766

def aux_decl_258 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : AuxStruct13 K E) : AuxStruct13 F E where
  A := z.A.comap ι
  φ := z.φ.comp (ι.restrict (z.A.comap ι) z.A fun _ h => h)

theorem eq_of_ring_hom_lem_194 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : AuxStruct13 K E) (x : F) :
    (aux_decl_258 ι z).val x = z.val (ι x) := by
  by_cases h : ι x ∈ z.A
  · rw [aux_sym_6400 z h, aux_sym_6400 (aux_decl_258 ι z) (show x ∈ z.A.comap ι from h)]
    rfl
  · have h' : x ∉ (aux_decl_258 ι z).A := h
    simp only [AuxStruct13.val, h, h', dite_false]

theorem of_ring_hom_lem_68 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : AuxStruct13 K E)
    (hz : AuxNs3083 z) : AuxNs3083 (aux_decl_258 ι z) := by
  intro a
  rcases hz (ι a) with h | ⟨h, h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨show ι a⁻¹ ∈ z.A by rwa [map_inv₀], ?_⟩
    rw [eq_of_ring_hom_lem_194, map_inv₀, h']

end aux_sym_5167.AuxNs5216.AuxNs6766

namespace aux_sym_5167.AuxNs5216

theorem aux_lem_27356 : intermediateFieldMvpolyPolyDef_5 := by
  intro F E _ _ _ _ r t θ P t₀ aux_sym_10320 ht hgen hP hirr hθ aux_sym_5102 h_step_32982
  obtain ⟨K, _, _, z, ψ, hz, h_step_20690, hψ, aux_sym_10558⟩ := AuxNs6766.aux_sym_8097 E r t₀
  obtain ⟨ρ, h_step_32397, hρ, h_step_4450⟩ := aux_sym_10558 P aux_sym_10320 hP aux_sym_5102 h_step_32982
  obtain ⟨ι, h_step_49299, h_step_3491⟩ := AuxNs6766.mvpoly_ring_hom_eq_of_intermediate_field_lem r t θ P ψ h_step_20690 ρ ht hgen hP hirr hθ
    (by rwa [IsRoot, eval_map] at hρ)
  refine ⟨AuxNs6766.aux_decl_258 ι z, AuxNs6766.of_ring_hom_lem_68 ι z hz,
    show ι θ ∈ z.A from h_step_49299 ▸ h_step_32397, ?_, fun i => ⟨show ι (t i) ∈ z.A from (h_step_3491 i).symm ▸ (hψ _).1, ?_⟩⟩
  · rw [AuxNs6766.eq_of_ring_hom_lem_194, h_step_49299, h_step_4450]
  · rw [AuxNs6766.eq_of_ring_hom_lem_194, h_step_3491, (hψ _).2, MvPolynomial.eval_X]

end aux_sym_5167.AuxNs5216
