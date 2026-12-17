import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace15

namespace aux_sym_5167.aux_sym_10058.aux_sym_5681

theorem aux_sym_7352 : AuxNs690 := by
  intro hT hV P m k N f hf ε hε
  obtain ⟨U, B, hU⟩ := hV P m k N f hf ε hε
  refine ⟨U, ((9 * B * B.factorial : ℕ) : ℝ), fun d => ?_⟩
  intro F _ _ hd φ
  have h1 := hU d F hd φ
  have h2 := hT B F
  subst hd
  simp only [auxDef_26, numberFieldFinrankLogDef_102] at h2
  beta_reduce at h1 ⊢
  linarith

end aux_sym_5167.aux_sym_10058.aux_sym_5681
