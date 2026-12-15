module

public import Proofs.WittSubspace.AbelianHeightsConvexMeasureNs624

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

private lemma matrix_linear_eq_of_matrix_lem_936 {g : ℕ} (a : ℂ) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : IsDiffMatrixMatrixMemPred F) : IsDiffMatrixMatrixMemPred (fun τ => a * F τ) :=
  fun τ hτ D => (hF τ hτ D).const_mul a

private lemma matrix_linear_mem_of_matrix_lem_2 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    τ ∈ matrixAbsDef g := by
  have hT : τᵀ = τ := hτ.1
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hT]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma cont_eq_lem_184 (hG : IsContEqPred12) {g M : ℕ}
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ)
    (s : CoreArithmeticNs3768 g M ⊕ Frame g M) :
    IsDiffMatrixMatrixMemPred (fun τ => matrixDef_870 σ ζ τ s) ∧
      ContinuousOn (fun τ => matrixDef_870 σ ζ τ s) (matrixAbsDef g) := by
  rcases s with c | f
  · obtain ⟨h₁, h₂⟩ := (hG g M).1 (σ c)
    exact ⟨matrix_linear_eq_of_matrix_lem_936 (ζ c) h₁, continuousOn_const.mul h₂⟩
  · obtain ⟨h₁, h₂⟩ := (hG g M).2 (fun s => σ (f s))
    exact ⟨matrix_linear_eq_of_matrix_lem_936 (∏ s, ζ (f s)) h₁, continuousOn_const.mul h₂⟩

theorem matrix_linear_eq_lem_4308 : IsWittSubspaceEqPred672 := by
  intro hG hP g M σ ζ G
  have h := (hP g (CoreArithmeticNs3768 g M ⊕ Frame g M) (fun s τ => matrixDef_870 σ ζ τ s)
    (cont_eq_lem_184 hG σ ζ) G).2
  exact h.mono fun τ hτ => matrix_linear_mem_of_matrix_lem_2 hτ

end Arithmetic2.AbelianHeights
