import Proofs.Matrix.MatrixZmodPrime9

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs4096

theorem aux_lem_16517 : auxDef_7036 := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.aux_eq_lem_5389 hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.aux_sym_9678; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129
