import Proofs.PolynomialRings.SmoothHypersurfacesMvpolyPolyIdeal
import Proofs.MatrixLinear.PolynomialRingsNs1896Den

open MvPolynomial Arithmetic2 Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic

namespace SmoothHypersurfaces

theorem polynomial_rings_eq_lem_430 : Log2.PolynomialRingsNs2212 → PolynomialRingsStruct350 → MatrixDetValStruct2 := by
  intro lm artin_galois_eq_lem_276 k E _ _ _ _ p τ T fg tb t
  obtain ⟨M, x, x0, polynomial_rings_exists_lem_116, coreArithmeticDef_134, sqrtDef_2⟩ := PolynomialRingsNs1896.first fg t
  obtain ⟨δ, hδ⟩ := (artin_galois_eq_lem_276 k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm k E ⟨M, x, x0, polynomial_rings_exists_lem_116, coreArithmeticDef_134⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (polynomial_rings_exists_lem_116 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.artin_galois_eq_lem_7100 b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, aeval x (X 0 : MvPolynomial (Fin (M + 1)) k) / x (b₀ b) ^ 1 = x 0 / x (b₀ b) := fun b => by rw [aeval_X, pow_one]
  choose S s IsNormLePred22 using fun b => PolynomialRingsNs1896.abs_sum_le_of_matrix_det_lem (A := Y.artin_galois_eq_lem_7100 b) (P := fun σ => PolynomialRingsNs1896.MatrixLinearNs718 p (Y.artin_galois_eq_lem_7100 b) (x 0 / x (b₀ b)) σ) fun q u => by
    obtain ⟨z, a, l, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := h b q u
    rw [← w]
    exact PolynomialRingsNs1896.core_arithmetic_eq_lem_236 rfl (PolynomialRingsNs1896.matrix_linear_eq_zero_of_det_lem Y.adjoin_x Y.x_zero (Y.x_ne b)) hδ q ((w b).trans_ne (div_ne_zero (polynomial_rings_exists_lem_116 _) (polynomial_rings_exists_lem_116 _))) (fun i => ⟨(matrix_linear_mem_lem_1776 i).1, (matrix_linear_mem_lem_1776 i).2.1⟩) matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 (polynomialRingsDef_754 0)
  choose D z d using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  refine ⟨q, fun ν => Y.artin_galois_eq_lem_7100 (e.symm ν).1, fun ν => x 0 / x (b₀ (e.symm ν).1), fun ν => D (e.symm ν), fun ν => z (e.symm ν), fun ν =>
    ⟨⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩, m _ 0, div_ne_zero (polynomial_rings_exists_lem_116 _) (polynomial_rings_exists_lem_116 _), fun a u => ?_, (d _).1⟩, (d _).2.1,
      (d _).2.2.trans_ne (pow_ne_zero _ (s _ _ (e.symm ν).2.2).1)⟩, fun O o => ?_⟩
  · rcases eq_or_ne a 0 with rfl | n
    · rw [mul_zero]
      exact zero_mem _
    · obtain ⟨i, rfl⟩ := sqrtDef_2 a u n
      show x 0 / x (b₀ (e.symm ν).1) * x i ∈ Y.artin_galois_eq_lem_7100 (e.symm ν).1
      rw [x0, one_div, ← div_eq_inv_mul]
      exact m _ i
  · obtain ⟨b, c⟩ := PolynomialRingsNs1896.matrix_linear_exists_lem_14 Y.x_ne O o
    obtain ⟨σ, u, v⟩ := IsNormLePred22 b O c
    refine e.symm.surjective.exists (p := fun ν => (∀ a ∈ Y.artin_galois_eq_lem_7100 ν.1, a ∈ O) ∧ O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1) |>.1 ⟨⟨b, σ, u⟩, c, ?_⟩
    exact (congrArg O.valuation (d ⟨b, σ, u⟩).2.2).trans ((map_pow _ _ _).trans ((congrArg (· ^ p) v).trans (one_pow p)))

end SmoothHypersurfaces
