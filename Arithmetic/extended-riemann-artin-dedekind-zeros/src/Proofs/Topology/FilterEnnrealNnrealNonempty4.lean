module

public import Proofs.Matrix.MatrixTendstoNhdsDefs6
import Proofs.Matrix.MatrixEnnrealNnreal13
import Proofs.Matrix.MatrixSubmoduleLinearMap40

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

theorem AuxNs1445.aux_nonempty_lem_31 {C R : Type} [Preorder C] [Preorder R] (r : AuxNs1445 C R) :
    Nonempty (AuxNs2179 r) :=
  AuxNs2498.nonempty_of_finset_lem_6 r fun _ _ => AuxNs2498.aux_nonempty_lem_53 _

end aux_sym_4249.AuxNs65
