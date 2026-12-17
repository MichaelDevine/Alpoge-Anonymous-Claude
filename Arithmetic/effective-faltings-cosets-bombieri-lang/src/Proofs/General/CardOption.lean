module
public import Proofs.WittVector.WittMvpolyMatrix12

@[expose] public section

theorem aux_sym_5167.aux_sym_10678.AuxNs2143.aux_lem_16096 : aux_sym_5167.aux_sym_10678.AuxNs2143.auxDef_877 := by
  intro h_step_292 h_step_40869 h_step_12022 hCD h_step_1210 hPR h_step_12375 hIn h_step_14103 h_step_28358 σ ν ζ φ _ _ _ _ n k hn hk
  classical
  obtain ⟨k', hk'⟩ := hIn h_step_14103 h_step_40869 σ ν ζ φ n k hn hk
  have h_step_24474 : 0 < aux_sym_5167.aux_sym_10678.AuxNs2143.auxDef_7235 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ)
      (Fintype.card φ) := by
    unfold aux_sym_5167.aux_sym_10678.AuxNs2143.auxDef_7235
    positivity
  obtain ⟨κ, hκ⟩ :=
    h_step_28358 (aux_sym_5167.aux_sym_10678.AuxNs2143.aux_sym_311 σ ν φ) (aux_sym_5167.aux_sym_10678.AuxNs2143.aux_sym_2032 ζ φ) (Option σ) φ n _ hn h_step_24474
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨h_step_30794, h_step_43046, hM⟩ := hκ m
  exact ⟨_, _, h_step_292 h_step_40869 h_step_12022 hCD h_step_1210 hPR h_step_12375 σ ν ζ φ n k k' _ κ m h_step_30794 h_step_43046 hn hk hk' hM le_rfl⟩
