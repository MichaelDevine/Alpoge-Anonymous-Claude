import Proofs.Galois.GaloisMvpolyMatrixDefs
import Proofs.Matrix.MatrixDetSubmoduleLe5

open Matrix

namespace aux_sym_7646.K

theorem aux_lem_31320 : aux_sym_141 := by
  intro L ι σ Λ _ _ _ _ _ v aux_sym_2268
  refine ⟨fun k S h => ⟨fun u => ⟨(iSup_congr fun I => congrArg v (AuxNs238.aux_decl_412 k S I)).trans (AuxNs238.aux_eq_lem_157 aux_sym_2268 u.1 u.2 fun J : σ → ι => (S.submatrix J id).det), AuxNs238.aux_lem_438 aux_sym_2268 u.1 u.2,
    fun m x => AuxNs238.aux_eq_lem_157 aux_sym_2268 u.1 u.2 x⟩, ?_, fun l => ?_, fun f z => ?_⟩, fun F κ n g b m => ?_⟩
  · refine Eq.trans (iSup_congr fun I => ?_) (Real.iSup_mul_of_nonneg (v.nonneg h.det) fun I : σ → ι => v (S.submatrix I id).det).symm
    rw [← map_mul, ← det_mul]
    rfl
  · obtain ⟨I, e⟩ := AuxNs238.aux_sym_14 l
    exact (v.pos e).trans_le (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) I)
  · exact (Real.iSup_le (AuxNs238.only z) (v.nonneg _)).antisymm (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) f)
  · obtain ⟨c, ⟨o, k, e, aux_sym_5336, aux_sym_5555⟩, z⟩ := AuxNs238.aux_sym_9805 (F := F) (κ := κ) aux_sym_2268 n Finset.univ (fun i _ _ _ => Finset.mem_univ i) g (fun i j => ⟨m i j, b i j⟩)
      fun _ j u => (u (Finset.mem_univ j)).elim
    exact ⟨k, c, e, aux_sym_5555, fun i j => (aux_sym_5336 i j).2, fun i j => (o i j).2, fun i j => ⟨(aux_sym_5336 i j).1, (o i j).1, z i j⟩⟩

end aux_sym_7646.K
