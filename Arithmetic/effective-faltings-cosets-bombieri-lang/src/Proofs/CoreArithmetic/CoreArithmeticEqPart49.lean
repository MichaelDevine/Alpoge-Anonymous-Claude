module
public import Proofs.WittSubspace.WittSubspaceNs344WittSubspaceNs12

@[expose] public section

theorem Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.core_arithmetic_eq_lem_12400 : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.IsWittSubspaceEqPred74 := by
  intro h_step_hyp_378 h_step_hyp_46282 h_le_hyp_3290 hCD h_step_hyp_1424 hPR h_step_hyp_14024 hIn h_step_hyp_15982 h_step_hyp_32154 σ ν ζ φ _ _ _ _ n k hn hk
  classical
  obtain ⟨k', hk'⟩ := hIn h_step_hyp_15982 h_step_hyp_46282 σ ν ζ φ n k hn hk
  have h_abs_le_hyp_130 : 0 < Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.wittSubspaceDef_552 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ)
      (Fintype.card φ) := by
    unfold Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.wittSubspaceDef_552
    positivity
  obtain ⟨κ, hκ⟩ :=
    h_step_hyp_32154 (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.WittSubspaceNs64 σ ν φ) (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.CoreArithmeticNs818 ζ φ) (Option σ) φ n _ hn h_abs_le_hyp_130
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨h_step_hyp_34928, h_step_hyp_48642, hM⟩ := hκ m
  exact ⟨_, _, h_step_hyp_378 h_step_hyp_46282 h_le_hyp_3290 hCD h_step_hyp_1424 hPR h_step_hyp_14024 σ ν ζ φ n k k' _ κ m h_step_hyp_34928 h_step_hyp_48642 hn hk hk' hM le_rfl⟩
