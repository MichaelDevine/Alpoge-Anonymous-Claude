import Proofs.MvPolynomial.MvpolyMatrixFinrankEq10
import Proofs.MvPolynomial.MvpolyMatrixComplex94
import Proofs.Scheme.SchemeMvpolyMatrix4
import Proofs.Scheme.SchemeDerivationMvpolyEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_sym_10352 (h5 : finrankComplexIInfDef) (h_step_256 : auxDef_2417) : auxDef_12682 := aux_lem_29377 h5 h_step_256
theorem aux_sym_2473 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (a : aux_sym_4146) (p : subfieldComplexEventuallyDef) (s : matrixComplexDerivDef_24) : auxDef_2668 :=
  aux_lem_4642 G l k b a.aux_sym_1078 p (aux_decl_441 G l k b s)
theorem aux_lem_1886 : (finrankComplexIInfDef → auxDef_2417 → auxDef_12682) ∧ (AuxNs382 → auxDef_11792 → auxDef_13014 → finrankComplexIInfDef → auxDef_1957 → SL → auxDef_4493) ∧
    ∀ (_ : AuxStruct184) (_ : aux_sym_3875) (_ : aux_sym_6675) (_ : aux_sym_10213), subfieldComplexEventuallyDef ∧ auxDef_4593 ∧ auxDef_2580 ∧ (aux_sym_4146 → matrixComplexDerivDef_24 → auxDef_2668 ∧ (auxDef_13518 → auxDef_3543)) :=
  ⟨aux_lem_29377, aux_lem_18037, fun G l k b => ⟨aux_lem_23681 G k b, aux_lem_29529 G l k b, aux_lem_29963 G l b (aux_lem_23681 G k b) (aux_lem_29529 G l k b),
    fun a s => ⟨aux_sym_2473 G l k b a (aux_lem_23681 G k b) s, aux_lem_17013 G l k b (aux_lem_23681 G k b) (aux_sym_2473 G l k b a (aux_lem_23681 G k b) s)⟩⟩⟩
end aux_sym_2832
