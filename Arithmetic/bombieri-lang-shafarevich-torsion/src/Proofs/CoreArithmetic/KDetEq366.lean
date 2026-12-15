import Proofs.MatrixLinear.KDefsLogSumAbs
import Proofs.MatrixLinear.ArtinGaloisNs46ProdLe

open Matrix

namespace ProjectiveVarieties.K

theorem det_eq_lem_366 : Local2 := by
  intro L ι σ Λ _ _ _ _ _ v sum_le_lem_288
  refine ⟨fun k S h => ⟨fun u => ⟨(iSup_congr fun I => congrArg v (ArtinGaloisNs46.sum_exists_lem_8 k S I)).trans (ArtinGaloisNs46.witt_subspace_eq_of_fin_place_val_lem sum_le_lem_288 u.1 u.2 fun J : σ → ι => (S.submatrix J id).det), ArtinGaloisNs46.matrix_det_le_lem sum_le_lem_288 u.1 u.2,
    fun m x => ArtinGaloisNs46.witt_subspace_eq_of_fin_place_val_lem sum_le_lem_288 u.1 u.2 x⟩, ?_, fun l => ?_, fun f z => ?_⟩, fun F κ n g b m => ?_⟩
  · refine Eq.trans (iSup_congr fun I => ?_) (Real.iSup_mul_of_nonneg (v.nonneg h.det) fun I : σ → ι => v (S.submatrix I id).det).symm
    rw [← map_mul, ← det_mul]
    rfl
  · obtain ⟨I, e⟩ := ArtinGaloisNs46.mvpolyPolyMvpolyDef l
    exact (v.pos e).trans_le (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) I)
  · exact (Real.iSup_le (ArtinGaloisNs46.only z) (v.nonneg _)).antisymm (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) f)
  · obtain ⟨c, ⟨o, k, e, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, z⟩ := ArtinGaloisNs46.det_eq_lem_342 (F := F) (κ := κ) sum_le_lem_288 n Finset.univ (fun i _ _ _ => Finset.mem_univ i) g (fun i j => ⟨m i j, b i j⟩)
      fun _ j u => (u (Finset.mem_univ j)).elim
    exact ⟨k, c, e, linear_recurrence_eq_lem_500, fun i j => (linear_recurrence_eq_lem_486 i j).2, fun i j => (o i j).2, fun i j => ⟨(linear_recurrence_eq_lem_486 i j).1, (o i j).1, z i j⟩⟩

end ProjectiveVarieties.K
