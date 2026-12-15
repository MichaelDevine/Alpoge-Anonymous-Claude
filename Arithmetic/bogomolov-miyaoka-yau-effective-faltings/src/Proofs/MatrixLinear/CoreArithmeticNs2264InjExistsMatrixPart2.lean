import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem MatrixLinearNs1960.inj_exists_of_matrix_lem {L V ι : Type} [Field L] [AddCommGroup V] [Module L V] [Fintype ι] {W : ι → Submodule L V}
    (h : iSupIndep W) [∀ i, Module.Finite L (W i)] : finrank L ↥(⨆ i, W i) = ∑ i, finrank L (W i) := by
  rw [Submodule.iSup_eq_range_dfinsupp_lsum, LinearMap.finrank_range_of_inj h.dfinsupp_lsum_injective]
  exact finrank_directSum L _

theorem finrank_submodule_eq_lem_40 : IsMatrixLinearEqPred990 := by
  intro L V ι _ _ _ _ ζ T W ind fin hT j
  refine Eq.trans (congrArg (fun U : Submodule L V => finrank L U) ?_)
    (MatrixLinearNs1960.inj_exists_of_matrix_lem (W := fun i => W i ⊓ T.eigenspace (ζ ^ j)) (ind.mono fun _ => inf_le_left))
  refine le_antisymm (fun v core_arithmetic_eq_lem_15176 => ?_) (iSup_le fun i => inf_le_inf_right _ (le_iSup W i))
  obtain ⟨w, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := univ) W v).1 (by simpa using core_arithmetic_eq_lem_15176.1)
  have := (iSupIndep_iff_finset_sum_eq_zero_imp_eq_zero W).1 ind univ (fun i => T (w i) - ζ ^ j • (w i).1)
    (fun i _ => sub_mem (hT i _ (w i).2) ((W i).smul_mem _ (w i).2))
    (by rw [sum_sub_distrib, ← map_sum, ← smul_sum, End.mem_eigenspace_iff.1 core_arithmetic_eq_lem_15176.2, sub_self])
  exact sum_mem fun i hi => Submodule.mem_iSup_of_mem i ⟨(w i).2, End.mem_eigenspace_iff.2 (sub_eq_zero.1 (this i hi))⟩

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
