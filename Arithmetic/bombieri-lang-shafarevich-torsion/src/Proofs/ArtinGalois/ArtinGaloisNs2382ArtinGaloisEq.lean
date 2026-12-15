import Proofs.MatrixLinear.UniformBoundsDerivDvd
import Proofs.MatrixLinear.MatrixLinearNs2318MatrixLinear962
set_option autoImplicit false

namespace UniformBounds.ArtinGaloisNs2382

theorem artin_galois_eq_lem_2130 (tensorPower : UniformBounds.ArtinGaloisStruct596) : UniformBounds.IsMatrixDetCardExistsPred := by
  intro k Ω R _ _ _ _ _ _ _ _ fg polynomial_rings_eq_lem_2166 r ψ artin_galois_prop_of_mvpoly_poly_lem_186 Λ _ L _ _ _ _ ι hp
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have li := (tensorPower.2 Ω R fg polynomial_rings_eq_lem_2166 L (Λ × Fin r) ι hp).2.2.2.2.1 _ ψ artin_galois_prop_of_mvpoly_poly_lem_186.2.1
  have ne := MatrixLinearNs2318.matrix_linear_ne_zero_of_lin_indep_inj_lem (fun z b => ι z (ψ b)) ⟨0, artin_galois_prop_of_mvpoly_poly_lem_186.1⟩ li
  have hF : ∀ π : Equiv.Perm (Λ × Fin r), (∏ l, MatrixLinearNs2318.matrixLinearDef_962 (fun z b => ι z (ψ b)) fun a => π (l, a)) /
      (∏ l, MatrixLinearNs2318.matrixLinearDef_962 (fun z b => ι z (ψ b)) fun a => (l, a)) ∈ (Φ k ψ ι).toSubfield := fun π =>
    IntermediateField.subset_adjoin k _ ⟨π, rfl⟩
  refine ⟨MatrixLinearNs2318.inj_prod_ne_zero_lem ne (fun x => x) Function.injective_id _, fun Λ' _ e => IntermediateField.adjoin_le_iff.2 ?_, fun combinatoricsGraphDef_634 e =>
    MatrixLinearNs2318.matrixDef_10 ⟨0, artin_galois_prop_of_mvpoly_poly_lem_186.1⟩ ne hF combinatoricsGraphDef_634 e (⨆ i, (ι (e i)).fieldRange).toSubfield fun i b =>
      le_iSup (fun i => (ι (e i)).fieldRange) i ⟨ψ b, rfl⟩⟩
  rintro _ ⟨π, rfl⟩
  exact MatrixLinearNs2318.core_arithmetic_prop_lem_12 ⟨0, artin_galois_prop_of_mvpoly_poly_lem_186.1⟩ ne hF e e.injective π

end UniformBounds.ArtinGaloisNs2382
