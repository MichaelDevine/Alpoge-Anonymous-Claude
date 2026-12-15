module
public import Proofs.CoreArithmetic.AbcStatementAbsExistsPred56

@[expose] public section

namespace AbcStatement

open NumberField Module

def IsDiscrFinrankAbsExistsPred22 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.IsSumProdExistsPred2 m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.PolynomialRingsNs1768 f, ∀ (d : ℕ) (Δ B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → |(discr F : ℝ)| ≤ Δ →
      {φ : U.A →ₐ[ℚ] F | P.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩) ≤ B}.Finite ∧
      {φ : U.A →ₐ[ℚ] F | P.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩) ≤ B}.ncard ≤ k

end AbcStatement
