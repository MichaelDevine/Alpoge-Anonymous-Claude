import Proofs.MvPolynomial.MvpolyMatrixSubfield
import Proofs.MvPolynomial.MvpolyPolyRingHomNeZero3

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.AuxNs6524
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem aux_lem_29101 (c0 : aux_sym_9078.aux_sym_5475.AuxNs195) (K : Subfield ℂ) : aux_sym_10409 K := by
  intro κ _ N x j hind halg
  exact aux_sym_2832.aux_sym_3199.aux_sym_7646.mvpoly_complex_eq_zero_of_poly_lem_5 (a := fun i => x (j i)) c0 x j (fun _ => rfl) hind
    (aux_sym_2832.aux_sym_3199.aux_sym_7646.poly_eval_ne_zero_of_complex_lem_2 hind x fun k h => (hind.option_iff_transcendental (x k)).1 h (halg k))

theorem aux_sym_7364 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 :=
  fun G L K B _ _ => aux_lem_2574 (aux_lem_29101 G.c0 _) L K B

end aux_sym_2832.AuxNs6524
