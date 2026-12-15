import Proofs.WittSubspace.WittSubspaceNs612DescentMvpolyPolyIdeal

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612

theorem core_arithmetic_eq_lem_17028 : CoreArithmeticNs350 := by
  intro hT hV P m k N f hf ε hε
  obtain ⟨U, B, hU⟩ := hV P m k N f hf ε hε
  refine ⟨U, ((9 * B * B.factorial : ℕ) : ℝ), fun d => ?_⟩
  intro F _ _ hd φ
  have h1 := hU d F hd φ
  have h2 := hT B F
  subst hd
  simp only [artinGaloisDef_10, discrFinrankLogDef_4] at h2
  beta_reduce at h1 ⊢
  linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs612
