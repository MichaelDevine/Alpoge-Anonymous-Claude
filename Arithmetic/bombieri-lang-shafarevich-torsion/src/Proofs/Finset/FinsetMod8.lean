import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero7
set_option autoImplicit false

theorem aux_sym_3085.P.aux_sym_4609 : aux_sym_3085.auxDef_8517 := by
  intro ι Z _ x β e K ne inj cut cl f
  lift K to Finset Z using f
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.2 (aux_sym_3085.P.MvpolyPolyNs30.aux_decl_21 x β e K inj cut (fun _ h => cl h) ne)
