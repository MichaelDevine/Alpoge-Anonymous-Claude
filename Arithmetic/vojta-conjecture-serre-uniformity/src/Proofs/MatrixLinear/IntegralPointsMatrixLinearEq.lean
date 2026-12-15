import Proofs.WittSubspace.IntegralPointsWittSubspace888
import Proofs.WittSubspace.DDegreesWittSubspaceMem
import Proofs.PolynomialRings.DPolynomialRingsEqPart8

noncomputable section
namespace Arithmetic2.IntegralPoints
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open D

theorem matrix_linear_eq_lem_7062 : WittSubspaceNs12 := by
  intro p hp K hK h_eq_hyp_3408 r m P A PolynomialRingsNs1206 CoreArithmeticNs3744 e n c k hm hr1 hP hA h_step_hyp_4904 val_fld_2826 hrel schemes_curves_mem_lem_272 hk
  have hL := witt_subspace_mem_of_mvpoly_poly_lem_122 (p := p) (K := K) mvpoly_poly_eq_lem_558 (isHomogeneous_X K (1 : Fin 2))
    (by simp) (T := e) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hη
  have hg := sum_mem_lem_1786 (p := p) m (e * 1 + n + 1)
  have h1 : (C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ p - (X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ p)
    ((X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ p) (e * 1 + n + 1)
  have matrix_linear_eq_lem_5150 : (C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ (p * (e * 1 + n + 1)) =
      (X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ (p * (e * 1 + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ p) ^ i *
        ((X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : CoreArithmeticNs16 K wittPrimeDef_4) * h2 + (∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ p) ^ i *
      ((X (mvpolyPolySuppDef_10 3 0) * X (mvpolyPolySuppDef_10 0 0) + X (mvpolyPolySuppDef_10 4 0) * X (mvpolyPolySuppDef_10 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i)) * h1
  have coreArithmeticDef_2274 := witt_subspace_eq_lem_340 matrix_linear_eq_lem_5150 hη hrel
  have hk' : 2 * ((n : ℝ) + 1 + ((e * 1 : ℕ) : ℝ)) + c ≤ k := by
    rw [mul_one]
    exact_mod_cast hk
  have hLr : ((e * 1 + n + 1 : ℕ) : ℝ) = ((e * 1 : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have log_le_fld_16 : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((e * 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := coeff_mem_of_witt_lem_38 r schemes_curves_mem_lem_272 0
  have he := (coeff_mem_of_witt_lem_38 r schemes_curves_mem_lem_272 1).1
  have hmem : (C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ (p * (e * 1 + n + 1)) * P ∈
      (Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 k r) * IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 k := by
    rw [coreArithmeticDef_2274]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 ha hA) ?_) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 ha h_step_hyp_4904) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 ha val_fld_2826) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hg hP) (by linarith))
  have hu : (m ^ (p * (e * 1 + n + 1)))⁻¹ • ((C m : CoreArithmeticNs16 K wittPrimeDef_4) ^ (p * (e * 1 + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end Arithmetic2.IntegralPoints
