import Proofs.Complex.ComplexMod23
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix20
import Proofs.MvPolynomial.MvpolyMatrixFinrank26

theorem aux_sym_4729.J.aux_sym_5212 {F : J.Sc} {S : aux_sym_6671.aux_sym_10109} (g : AuxStruct114 F) (h : M.auxDef_3853 F S) : X.auxDef_3853 F S := fun D R s e =>
  (h D R s e).imp fun _ c => ⟨c.1, D.n, s.2.1.1.trans (J.aux_le_lem_12 g R), c.2⟩
