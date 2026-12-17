import Proofs.Matrix.MatrixTraceFinrankNeZero
import Proofs.Matrix.MatrixSubmoduleLinearMapLe15
import Proofs.Matrix.MatrixSubmoduleLinearMap93
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_sym_10276 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (red : auxDef_12687) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014)
    (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (aux_sym_5558 : auxDef_2417) (aux_sym_629 : auxDef_5463) (aux_sym_9096 : submoduleSumDef_6) (ms : aux_sym_4898) (aux_sym_3029 : traceSubmoduleComplexDef) (aux_sym_2417 : aux_sym_6570) :
    auxDef_10840 ∧ auxDef_11659 ∧ auxDef_5074 ∧ auxDef_8396 ∧ auxDef_4785 ∧ auxDef_14249 ∧ aux_sym_6662.submoduleDef_136 ∧ aux_sym_7279.auxDef_8500 :=
  have F : aux_sym_2504 := ⟨l1, aux_sym_1247, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, aux_sym_5558, aux_sym_629⟩
  ⟨aux_sym_3150 F, aux_sym_3635 F, aux_sym_5089 F aux_sym_2417, aux_lem_3183 F aux_sym_3490 aux_sym_10256 aux_sym_5791 red aux_sym_6905 ms aux_sym_3029 aux_sym_9096, aux_lem_27357 F aux_sym_2187, aux_lem_7626 F aux_sym_3490 aux_sym_6905, aux_lem_14729 F aux_sym_3490, aux_sym_2479 F⟩

end aux_sym_2832.aux_sym_7288.G
