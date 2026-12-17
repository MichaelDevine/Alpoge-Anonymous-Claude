import Proofs.Matrix.MatrixSubmoduleCard4
import Proofs.Matrix.MatrixFinsetEq6

set_option autoImplicit false
namespace AuxNs5875.AuxNs5273
open aux_sym_6671 AuxNs1671
theorem aux_lem_16811 (pd : aux_sym_2902.AuxNs217) (F : ℕ → ℕ) (g : aux_sym_4729.AuxStruct114 F) : auxDef_566 F := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, aux_lem_18196 (AuxNs5875.AuxNs3427.aux_lem_9167 h a b) (aux_sym_4729.K.aux_sym_5 (aux_sym_4729.K.aux_sym_6872 g a.1) (R + R) 1)⟩
theorem aux_lem_11696 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (l1 : finrankDef_40) (aux_sym_1573 : aux_sym_2832.auxDef_13305 8) (al : AuxNs5269.auxDef_11638 8)
    (fa : ∀ S, auxDef_37 S → ∀ g M, AuxNs893.AuxNs34 8 g M → ∀ i : aux_sym_6119 g M, Nonempty (aux_sym_4940 S i)) : auxDef_1808 :=
  aux_lem_25964 a x y l1 aux_sym_1573 al fa (aux_lem_16811 y.pd)
end AuxNs5875.AuxNs5273
