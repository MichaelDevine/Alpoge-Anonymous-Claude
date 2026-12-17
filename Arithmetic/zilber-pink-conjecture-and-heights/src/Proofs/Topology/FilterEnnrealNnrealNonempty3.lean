module

public import Proofs.Topology.TendstoEventuallyNhdsEqZero4
public import Proofs.Matrix.MatrixTendstoEventually15
import Proofs.Matrix.MatrixTendstoEventually10

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

theorem aux_nonempty_lem_84 {F : Flat} (hF : F.AuxNs5223) {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (h : AuxNs2945 F r)
    (h0 : AuxNs2687 r) {I I' : Finset auxDef_9505} (hd : Disjoint I I') : Nonempty (MatrixFinsetStruct r I I') := by
  obtain ⟨F', hF', hm⟩ := aux_exists_lem_235 F hF
  exact AuxNs113.AuxStruct10.aux_nonempty_lem_84 ⟨hm, hF, hF', h, h0⟩ hd

end aux_sym_4249.AuxNs65
