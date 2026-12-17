import Proofs.NumberField.NumberFieldMvpolyMatrix103

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs8

open MvPolynomial

namespace AuxNs6588

theorem aux_mem_lem_1255 {q D : ℕ} (ν : Fin q →₀ ℕ) (h : ν.degree = D) : ν ∈ auxDef_1897 q D := by
  refine Finset.mem_map.2 ⟨⇑ν, Finset.Nat.mem_antidiagonalTuple.2 ?_, ?_⟩
  · rw [← h, Finsupp.degree_eq_sum]
  · ext i
    rfl

end AuxNs6588

theorem aux_lem_11438 : AuxNs6588 := by
  intro F _ q D β e aux_sym_10991 he g hg
  set M : Matrix (auxDef_1897 q D) (auxDef_1897 q D) F := Matrix.of fun μ ν => (e (aux_sym_10991 μ)).coeff ν with hM
  set r : auxDef_1897 q D → F := fun ν => g.coeff ν with hr
  ext ν
  rw [coeff_C_mul, coeff_sum]
  simp only [coeff_C_mul]
  by_cases hν : ν.degree = D
  · have key := congrFun (Matrix.vecMul_vecMul r M.adjugate M) ⟨ν, AuxNs6588.aux_mem_lem_1255 ν hν⟩
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one] at key
    simpa [Matrix.vecMul, dotProduct, hM, hr] using key.symm
  · rw [hg.coeff_eq_zero hν, mul_zero]
    refine (Finset.sum_eq_zero fun μ _ => ?_).symm
    rw [(he (aux_sym_10991 μ)).coeff_eq_zero hν, mul_zero]

end aux_sym_5167.AuxNs409.AuxNs8
