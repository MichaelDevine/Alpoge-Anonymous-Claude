import Proofs.ArtinGalois.ArtinGaloisNs298MvpolyPolyMvpoly

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298
open MatrixLinearNs2372 OptimalSubvarieties MvPolynomial

def IsMvpolyPolyAbsExistsPred22 : Prop := ∀ g r M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r)), (∀ γ ∈ Γ, MatrixLinearNs1276 γ) →
  (∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed2 (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      V = {T ∈ absDef_574 g r | ∀ P ∈ 𝒢, eval (IsMvpolyPolyMvpolyLePred2 M T) P = 0} →
      {W | Optimal (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) (IsMatrixLinearExistsPred438 Γ) V W}.Finite ∧
      {W | Optimal (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) (IsMatrixLinearExistsPred438 Γ) V W}.ncard ≤ ack 8 (δ + M + r) ∧
      ∀ W, Optimal (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) (IsMatrixLinearExistsPred438 Γ) V W →
        PolynomialRingsLemmasNs M (dim (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) W) (ack 8 (δ + M + r)) W
def IsMvpolyPolyAbsIffPred2 : Prop := ∀ g n M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g),
  (∀ γ : IsMultiplicativeSpectrumPoint g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed2 (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (tensorLiouvilleDef_74 g (n + 1) M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      (∀ p ∈ convex_measure_eq_lem g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (matrixDef_298 p t)) P = 0) →
      {W | Optimal (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) (IsSubmoduleAbsExistsPred4 Γ) V W}.Finite ∧
      {W | Optimal (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) (IsSubmoduleAbsExistsPred4 Γ) V W}.ncard ≤ ack 8 (δ + M + 2 * n + 2) ∧
      ∀ W, Optimal (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) (IsSubmoduleAbsExistsPred4 Γ) V W →
        IsMvpolyPolyExistsPred56 M (dim (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) W) (ack 8 (δ + M + 2 * n + 2)) W
end ArtinGaloisNs298
