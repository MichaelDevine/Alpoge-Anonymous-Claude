module

public import Proofs.MvPolynomial.MvpolyMatrixDet32

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

private lemma of_matrix_complex_lem_89 {g : ℕ} (a : ℂ) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : matrixComplexDerivDef_11 F) : matrixComplexDerivDef_11 (fun τ => a * F τ) :=
  fun τ hτ D => (hF τ hτ D).const_mul a

private lemma mem_of_matrix_complex_lem_2 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    τ ∈ matrixComplexDef_18 g := by
  have hT : τᵀ = τ := hτ.1
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hT]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma continuous_of_complex_lem_23 (hG : continuousDef_22) {g M : ℕ}
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ)
    (s : aux_sym_10374 g M ⊕ Frame g M) :
    matrixComplexDerivDef_11 (fun τ => matrixComplexProdDef_2 σ ζ τ s) ∧
      ContinuousOn (fun τ => matrixComplexProdDef_2 σ ζ τ s) (matrixComplexDef_18 g) := by
  rcases s with c | f
  · obtain ⟨h₁, h₂⟩ := (hG g M).1 (σ c)
    exact ⟨of_matrix_complex_lem_89 (ζ c) h₁, continuousOn_const.mul h₂⟩
  · obtain ⟨h₁, h₂⟩ := (hG g M).2 (fun s => σ (f s))
    exact ⟨of_matrix_complex_lem_89 (∏ s, ζ (f s)) h₁, continuousOn_const.mul h₂⟩

theorem aux_lem_10231 : auxDef_5800 := by
  intro hG hP g M σ ζ G
  have h := (hP g (aux_sym_10374 g M ⊕ Frame g M) (fun s τ => matrixComplexProdDef_2 σ ζ τ s)
    (continuous_of_complex_lem_23 hG σ ζ) G).2
  exact h.mono fun τ hτ => mem_of_matrix_complex_lem_2 hτ

end aux_sym_5167.aux_sym_6953
