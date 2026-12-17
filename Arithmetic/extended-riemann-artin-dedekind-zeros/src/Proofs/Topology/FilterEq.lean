module

public import Proofs.Measure.MeasureTendstoEventuallyLe9
public import Proofs.Polynomial.PolyMatrixSubmoduleLe2
public import Proofs.Polynomial.PolyMatrixDetEq23
public import Proofs.Matrix.MatrixDetFinsetIff
public import Proofs.Matrix.MatrixEnnrealEqZero2
public import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 AuxStruct315

theorem aux_eq_lem_2339 {L L' : Type} [aux_sym_7861 L] [aux_sym_7861 L'] {x : aux_sym_6440 L} {y : aux_sym_6440 L'}
    (h : ∀ a, val (x.step a) = val (y.step a)) : x.aux_decl_3 = y.aux_decl_3 :=
  aux_sym_6440.eq_of_tendsto_nhds_lem_11 (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => h a

end aux_sym_9833
