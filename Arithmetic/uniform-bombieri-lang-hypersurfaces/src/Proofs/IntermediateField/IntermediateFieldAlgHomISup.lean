import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
import Proofs.Matrix.MatrixDetLinIndep5
set_option autoImplicit false

namespace aux_sym_9017.AuxNs5219

theorem aux_sym_2442 (aux_sym_9569 : aux_sym_9017.auxDef_12860) : aux_sym_9017.auxDef_3520 := by
  intro k Ω R _ _ _ _ _ _ _ _ fg aux_sym_3431 r ψ aux_sym_5256 Λ _ L _ _ _ _ ι hp
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have li := (aux_sym_9569.2 Ω R fg aux_sym_3431 L (Λ × Fin r) ι hp).2.2.2.2.1 _ ψ aux_sym_5256.2.1
  have ne := MatrixDetNs45.ne_zero_of_lin_indep_prod_lem (fun z b => ι z (ψ b)) ⟨0, aux_sym_5256.1⟩ li
  have hF : ∀ π : Equiv.Perm (Λ × Fin r), (∏ l, MatrixDetNs45.aux_sym_6869 (fun z b => ι z (ψ b)) fun a => π (l, a)) /
      (∏ l, MatrixDetNs45.aux_sym_6869 (fun z b => ι z (ψ b)) fun a => (l, a)) ∈ (Φ k ψ ι).toSubfield := fun π =>
    IntermediateField.subset_adjoin k _ ⟨π, rfl⟩
  refine ⟨MatrixDetNs45.prod_ne_zero_of_finset_lem ne (fun x => x) Function.injective_id _, fun Λ' _ e => IntermediateField.adjoin_le_iff.2 ?_, fun aux_sym_10046 e =>
    MatrixDetNs45.aux_sym_288 ⟨0, aux_sym_5256.1⟩ ne hF aux_sym_10046 e (⨆ i, (ι (e i)).fieldRange).toSubfield fun i b =>
      le_iSup (fun i => (ι (e i)).fieldRange) i ⟨ψ b, rfl⟩⟩
  rintro _ ⟨π, rfl⟩
  exact MatrixDetNs45.aux_sym_60 ⟨0, aux_sym_5256.1⟩ ne hF e e.injective π

end aux_sym_9017.AuxNs5219
