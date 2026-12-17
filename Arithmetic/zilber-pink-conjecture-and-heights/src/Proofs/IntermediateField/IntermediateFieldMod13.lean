import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe14
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open IntermediateField

theorem aux_decl_173 (aux_sym_4629 : finrankDef_51) (aux_sym_1033 : F.auxDef_6035) (S : aux_sym_10109) : auxDef_1748 := aux_lem_28321 fun D C x hx i j => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : aux_sym_10109, S.C D = C := ⟨⟨Function.update S.C D C⟩, Function.update_self D C S.C⟩
  have := adjoin.finiteDimensional ((S.C D).base 3 three_pos dvd_rfl).2.isIntegral
  refine isIntegral_trans (A := ℚ⟮(S.C D).ζ 3⟯) _ (IsAlgebraic.isIntegral ((aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728 ℚ⟮(S.C D).ζ 3⟯.toSubfield
    (Module.finBasis ℚ ℚ⟮(S.C D).ζ 3⟯).equivFun.injective.countable).2.1 _
    (((aux_sym_1033 D).1.image fun y => (S.C D).θ 3 y i / (S.C D).θ 3 y j).mono ?_)))
  rintro _ ⟨σ, f, rfl⟩
  obtain ⟨a, b⟩ := (S.C D).ex 3 σ three_pos dvd_rfl (f _ (mem_adjoin_simple_self ℚ _))
  obtain ⟨x', u, m, c⟩ := a x hx.1
  exact ⟨x', ((aux_sym_1033 D).2.1 x' (b _ _ _ m c).2.1).2 ((aux_sym_4629 S D σ x x' u m).1.trans (((aux_sym_1033 D).2.1 x hx.1).1 hx)),
    (eq_of_complex_lem_140 (b _ _ _ m c).2.2 i j).trans (map_div₀ σ _ _).symm⟩

end aux_sym_6671.AuxNs5964
