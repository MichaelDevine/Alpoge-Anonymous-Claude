import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem aux_lem_18820 : auxDef_7836 := by
  intro aux_sym_6199 E _ _ C m t t' hm ht ht'
  have hf : auxDef_3164 E C.field := (aux_sym_6199.aux_sym_4681 E C).1
  have hsep := aux_sym_6199.aux_sym_4098 E C.field hf.1
  have h_step_18539 : ∀ u : C.field, Transcendental E u → auxDef_12956 E u := by
    intro u hu
    have : FiniteDimensional E⟮u⟯ C.field := hsep.1 u hu
    exact ⟨hu, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩
  obtain ⟨d, hd⟩ := (hsep.2.2 t' (h_step_18539 t' ht')).2 (D E C.field t)
  have aux_sym_6653 : d ≠ 0 := by
    rintro rfl
    have aux_sym_3145 := (hsep.2.2 t (h_step_18539 t ht)).1
    have : (1 : C.field) = 0 := aux_sym_3145 (by simp only [one_smul, zero_smul] at hd ⊢; exact hd.symm)
    exact one_ne_zero this
  have aux_sym_5406 : aux_decl_196 E m (D E C.field t) = d ^ m • aux_decl_196 E m (D E C.field t') := by
    have h2 := ((aux_sym_6199.powers E C.field hf.1) t' m (h_step_18539 t' ht')).2 (fun _ => d)
    rw [← hd]
    simpa [aux_decl_196, Finset.prod_const] using h2
  refine ⟨d ^ m, pow_ne_zero _ aux_sym_6653, fun s => ⟨?_, fun σ => ?_⟩⟩
  · rw [aux_sym_5406, mul_smul]
  · rw [aux_sym_6199.fld_464 E C σ m s t]
    exact aux_sym_6199.fld_349 E C.field hf σ m t' t s d hm ht' hd.symm

end aux_sym_5167.AuxNs6225.Scheme
