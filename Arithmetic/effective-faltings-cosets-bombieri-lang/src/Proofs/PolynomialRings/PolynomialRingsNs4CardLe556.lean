import Proofs.AbelianHeights.PolynomialRingsNs4PolynomialRingsLe

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4

open MvPolynomial

namespace PolynomialRingsNs2234

theorem card_le_lem_556 {q D : ℕ} (ν : Fin q →₀ ℕ) (h : ν.degree = D) : ν ∈ IsPolynomialRingsLePred30 q D := by
  refine Finset.mem_map.2 ⟨⇑ν, Finset.Nat.mem_antidiagonalTuple.2 ?_, ?_⟩
  · rw [← h, Finsupp.degree_eq_sum]
  · ext i
    rfl

end PolynomialRingsNs2234

theorem matrix_eq_lem_1072 : PolynomialRingsNs2234 := by
  intro F _ q D β e IsCoreArithmeticExistsPred526 he g hg
  set M : Matrix (IsPolynomialRingsLePred30 q D) (IsPolynomialRingsLePred30 q D) F := Matrix.of fun μ ν => (e (IsCoreArithmeticExistsPred526 μ)).coeff ν with hM
  set r : IsPolynomialRingsLePred30 q D → F := fun ν => g.coeff ν with hr
  ext ν
  rw [coeff_C_mul, coeff_sum]
  simp only [coeff_C_mul]
  by_cases hν : ν.degree = D
  · have key := congrFun (Matrix.vecMul_vecMul r M.adjugate M) ⟨ν, PolynomialRingsNs2234.card_le_lem_556 ν hν⟩
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one] at key
    simpa [Matrix.vecMul, dotProduct, hM, hr] using key.symm
  · rw [hg.coeff_eq_zero hν, mul_zero]
    refine (Finset.sum_eq_zero fun μ _ => ?_).symm
    rw [(he (IsCoreArithmeticExistsPred526 μ)).coeff_eq_zero hν, mul_zero]

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4
