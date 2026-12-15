import Proofs.ArtinGalois.MatrixLinearNs1842SumStruct60
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs)

def IsValAbsSumExistsPred : Prop := ∃ e : ℕ, ∀ g r M (c₀ : MatrixLinearNs1568 g M), 64 ∣ M → 0 < M → ∀ T ∈ absDef_574 g r, ∀ (O : ValuationSubring ℂ)
  (B : O.ValueGroup), OptimalSubvarieties.co M T (none, c₀) ≠ 0 → O.valuation 2 = 1 → 1 ≤ B → (∀ c, F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c ∈ O) →
  (∃ U, IsAbsProdExistsPred U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (L n : ℕ) (a : ArtinGaloisFramesNs (g + r)), 0 < L →
  ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n → O.valuation (matrix_linear_le_lem_562 L c₀ T a) ≤ B ^ (e * (n ^ 2 + 1))
end OptimalSubvarieties.MatrixLinearNs1842
