import Proofs.General.AuxLemmas1659
import Proofs.General.Card33
import Proofs.MvPolynomial.MvpolyMatrixComplex66
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly163
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix68
import Proofs.Matrix.MatrixComplexFinsetMem2
import Proofs.Matrix.MatrixFinrankSubmoduleEq15
import Proofs.Matrix.MatrixSubmoduleLe2

set_option autoImplicit false

namespace AuxNs893.J
open aux_sym_9078 AuxNs3166

theorem aux_sym_7739 : aux_sym_2832.aux_sym_604.aux_sym_4553 := aux_sym_2832.aux_sym_604.aux_lem_23763 (aux_lem_13603 ⟨⟩)
theorem aux_lem_29566 : aux_sym_2832.aux_sym_604.subfieldComplexDef_7 := aux_sym_2832.aux_sym_604.AuxNs1402.aux_lem_29566 (aux_lem_6567 ⟨⟩) (aux_lem_12905 ⟨⟩) (aux_lem_16103 ⟨⟩) aux_sym_7739
theorem low : aux_sym_2832.aux_sym_604.auxDef_9967 :=
  aux_sym_2832.aux_sym_604.AuxNs1402.low (aux_lem_6567 ⟨⟩) (aux_lem_10203 ⟨⟩) (aux_lem_12905 ⟨⟩) (aux_lem_16103 ⟨⟩) aux_sym_7739 (aux_sym_2832.aux_sym_604.aux_sym_9769 (aux_lem_10203 ⟨⟩)) aux_lem_29566

theorem aux_lem_19255 (o : aux_sym_1782) (k : aux_sym_2832.aux_sym_604.aux_sym_4376) : aux_sym_2832.aux_sym_604.auxDef_3406 :=
  aux_sym_2832.aux_sym_604.aux_lem_19255 (aux_lem_10203 ⟨⟩) (aux_lem_16103 ⟨⟩) (G.aux_lem_29455 aux_sym_8625.alg o.size)
    (aux_sym_2832.aux_sym_604.AuxNs1402.aux_decl_389 (aux_lem_6567 ⟨⟩) (aux_lem_10203 ⟨⟩) (aux_lem_12905 ⟨⟩) (aux_lem_16103 ⟨⟩) aux_lem_23196 aux_sym_2362.alg aux_sym_6272.pair) o.aux_sym_6174 (aux_lem_5606 o.aux_sym_4293)
    (aux_lem_32984 o) (aux_sym_2832.aux_sym_604.aux_sym_403 (aux_lem_10203 ⟨⟩) (aux_lem_16103 ⟨⟩) aux_sym_3096.aux_sym_2249.aux_decl_287) k
    (aux_sym_2832.aux_sym_604.aux_sym_8235 aux_sym_3620.aux_decl_371 (aux_lem_31696 ⟨⟩) (aux_lem_10203 ⟨⟩) (aux_lem_20574 ⟨⟩))

theorem aux_lem_11626 (o : aux_sym_1782) (k : aux_sym_2832.aux_sym_604.aux_sym_4376) : mvpolySubgroupComplexDef_5 ∧ mvpolySubgroupComplexDef_17 :=
  aux_sym_2832.aux_sym_220.pass (aux_lem_6567 ⟨⟩) (aux_lem_10203 ⟨⟩) (aux_lem_12905 ⟨⟩) (aux_lem_16103 ⟨⟩) (aux_lem_16498 ⟨⟩) aux_lem_23196 aux_sym_2362.alg aux_sym_2362.aux_sym_3079
    (aux_lem_19255 o k)

end AuxNs893.J
