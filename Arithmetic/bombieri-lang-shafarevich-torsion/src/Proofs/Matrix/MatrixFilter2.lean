import Proofs.MvPolynomial.MvpolyMatrixDetDefs
import Proofs.NumberField.NumberFieldSubmoduleRingHomDefs

namespace AuxNs372

open AuxNs1944 Filter Topology CategoryTheory AlgebraicGeometry Limits AuxNs3187 AuxNs774 Matrix TensorProduct aux_sym_5868
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem aux_lem_22947 : auxDef_11832 := fun _ X => by
  obtain ⟨C⟩ := aux_nonempty_lem_23 X
  exact ⟨⟨C.U, C.s, fun σ => (C.aux_sym_8325 σ).imp fun _ h => h.1⟩⟩

theorem aux_lem_14224 : submoduleRingHomComplexDef_6 := fun _ _ _ _ _ _ h => (aux_sym_5868.aux_decl_21 h).1

end AuxNs372
