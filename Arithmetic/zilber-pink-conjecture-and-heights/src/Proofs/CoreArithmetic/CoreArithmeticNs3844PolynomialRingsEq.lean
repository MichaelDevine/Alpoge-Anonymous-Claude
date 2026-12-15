import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGaloisNs1188
import Proofs.CombinatoricsGraph.CoreArithmeticNs3844ArtinGaloisNs2372
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticNs3844
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 MatrixLinearNs2372.ComplexAnalyticNs108 OptimalSubvarieties.MatrixLinearNs1842
variable {g M : ℕ}

theorem polynomial_rings_eq_lem_206 : @MatrixLinearSizeNs g = artin_galois_eq_lem_1714 := by
  funext M τ c z
  rw [MatrixLinearSizeNs, sumDef_130, artin_galois_eq_lem_1714, core_arithmetic_eq_lem_5630, sum_eq_lem_1952]
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, complex_analytic_eq_lem_268, linearRecurrenceDef_38, sub_eq_add_neg, neg_div, div_eq_inv_mul]

theorem core_arithmetic_eq_lem_1810 : IsSumExistsPred106 := fun g M h4 h a b c d e => by
  rw [polynomial_rings_eq_lem_206]
  exact artin_galois_prop_lem_2030 (.trans ⟨2, rfl⟩ h4) h a b c d fun i => by have := e i; simp only [Pi.add_apply, linearRecurrenceDef_38]; omega

theorem core_arithmetic_eq_lem_10262 : MatrixLinearNs1842.IsMvpolyPolyAbsExistsPred4 := fun g M h4 h Z c₀ c₁ => by
  obtain ⟨D, a⟩ := ideal_deg_exists_of_mvpoly_poly_lem h4 h Z c₀ c₁
  obtain ⟨W, b⟩ := mvpoly_poly_lin_indep_iff_lem_2 h4 h Z c₀ c₁
  unfold derivDef_10 deriv_eq_lem_18
  rw [polynomial_rings_eq_lem_206]
  exact ⟨D, W, fun τ p q s z v t => ⟨a τ p q s z v 0 t, b τ p q s z v t⟩⟩

theorem core_arithmetic_eq_lem_10448 : IsMatrixExpSumExistsPred := fun g M h4 h => (matrix_exp_sum_le_lem h4 h).imp fun n H τ hτ k c₀ c₁ z u x v κ hζ => by
  unfold derivDef_10
  rw [polynomial_rings_eq_lem_206]
  exact H τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v κ ⟨_, hζ⟩ rfl

end OptimalSubvarieties.CoreArithmeticNs3844
