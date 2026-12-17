import Proofs.MvPolynomial.MvpolyMatrixEval
import Proofs.MvPolynomial.MvpolyMatrixTrace15
import Proofs.Scheme.SchemeNumberFieldMvpoly9

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open aux_sym_9078 Matrix MvPolynomial AuxNs893 AuxNs893.aux_sym_220
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le aux_eq_lem_9873 aux_le_lem_7464 aux_le_lem_9176 aux_le_lem_6896 aux_sym_8093 aux_sym_10407)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_483 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (aux_sym_10622 : complexDef_390) (go : auxDef_9242) (al : schemeFinrankDef_2 6) (mu' : auxDef_9830 6)
    (z : auxDef_2178) : mvpolySubgroupComplexDef_4 ∧ mvpolySubgroupComplexDef_10 :=
  have sp : auxDef_10148 := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨aux_lem_4269 G l k b aux_sym_10622 go sp z, aux_sym_1250 G l k b aux_sym_10622 go sp mu' z⟩
end aux_sym_2832.aux_sym_220
