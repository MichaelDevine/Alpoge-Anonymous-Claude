module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

namespace AbcStatement

open NumberField

def IsAbsExistsPred56 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.IsSumProdExistsPred2 m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.PolynomialRingsNs1768 f, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      {φ : U.A →ₐ[ℚ] F | P.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩) ≤ B}.Finite

end AbcStatement
