module
public import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMem750Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace PolynomialRingsNs356
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {n : ℕ}

abbrev PolynomialRingsNs662 (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def matrix_linear_prop_of_mvpoly_poly_lem_16 (l : Fin 3 → K) : PolynomialRingsNs662 K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def prodMatrixDef (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : PolynomialRingsNs662 K := ∏ r, matrix_linear_prop_of_mvpoly_poly_lem_16 (g r) ^ m r
def prod_eq_lem_2 (K : Type) [Field K] (m : Fin 3 → ℕ) : PolynomialRingsNs662 K := ∏ r, MvPolynomial.X r ^ m r
def matrixCoeffDef_18 {ι : Type} (f : ι → PolynomialRingsNs662 K) (n : ℕ) : Matrix (CombinatoricsGraphNs4 n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem polynomial_rings_eq_of_matrix_lem_156 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : mvpolyPolyMatrixDef_74 g n = matrixCoeffDef_18 (fun m : CombinatoricsGraphNs4 n => prodMatrixDef g m.1) n := rfl

theorem mvpoly_poly_eq_lem_348 (m : CombinatoricsGraphNs4 n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem mvpoly_poly_eq_lem_74 (m : Fin 3 → ℕ) : prod_eq_lem_2 K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  simp [prod_eq_lem_2, MvPolynomial.monomial_eq, Finsupp.prod_fintype]

theorem mvpoly_poly_eq_lem_660 (l : Fin 3 → K) : (matrix_linear_prop_of_mvpoly_poly_lem_16 l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X (l i) i

theorem matrix_eq_lem_2906 (l : Fin 3 → K) (j : ℕ) : (matrix_linear_prop_of_mvpoly_poly_lem_16 l ^ j).IsHomogeneous j := by simpa using (mvpoly_poly_eq_lem_660 l).pow j

theorem polynomial_rings_eq_of_matrix_lem_6 (g : Matrix (Fin 3) (Fin 3) K) (m : CombinatoricsGraphNs4 n) : (prodMatrixDef g m.1).IsHomogeneous n := by
  simpa [prodMatrixDef, Fin.sum_univ_three, mvpoly_poly_eq_lem_348 m] using
    MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun r => m.1 r) fun r _ => matrix_eq_lem_2906 (g r) (m.1 r)

private def coeffDegSumDef (d : Fin 3 →₀ ℕ) (hd : d.degree = n) : CombinatoricsGraphNs4 n :=
  ⟨fun i => d i, Finset.mem_piAntidiag.2 ⟨by rw [← hd, Finsupp.degree_eq_sum], fun _ _ => Finset.mem_univ _⟩⟩

theorem coeff_finite_of_sum_lem {F : PolynomialRingsNs662 K} (hF : F.IsHomogeneous n) :
    F = ∑ m : CombinatoricsGraphNs4 n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • prod_eq_lem_2 K m.1 := by
  ext d
  simp only [mvpoly_poly_eq_lem_74, MvPolynomial.smul_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = n
  · rw [Fintype.sum_eq_single (coeffDegSumDef d hd) fun m hm =>
      ite_eq_right fun h => hm (Subtype.ext (funext fun i => by simp [coeffDegSumDef, ← h]))]
    simp [coeffDegSumDef]
  · rw [hF.coeff_eq_zero hd, eq_comm]
    refine Finset.sum_eq_zero fun m _ => ite_eq_right ?_
    rintro rfl
    exact hd (by simpa [Finsupp.degree_eq_sum] using (Finset.mem_piAntidiag.1 m.2).1)

theorem coeff_eq_of_sum_lem_2 (T : PolynomialRingsNs662 K →ₗ[K] K) {F : PolynomialRingsNs662 K} (hF : F.IsHomogeneous n) :
    ∑ m : CombinatoricsGraphNs4 n, T (prod_eq_lem_2 K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [coeff_finite_of_sum_lem hF]
  simp [map_sum, mul_comm]

theorem mvpoly_poly_prod_eq_lem_10 {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (prod_eq_lem_2 K m) = ∏ r, f r ^ m r := by simp [prod_eq_lem_2, map_prod, _root_.map_pow]

theorem mvpoly_poly_matrix_eq_lem_40 (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => matrix_linear_prop_of_mvpoly_poly_lem_16 (γ r)) (matrix_linear_prop_of_mvpoly_poly_lem_16 l) = matrix_linear_prop_of_mvpoly_poly_lem_16 (Matrix.vecMul l γ) := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem mvpoly_poly_eq_of_matrix_lem_20 (g γ : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) :
    MvPolynomial.aeval (fun r => matrix_linear_prop_of_mvpoly_poly_lem_16 (γ r)) (prodMatrixDef g a) = prodMatrixDef (g * γ) a := by
  simp only [prodMatrixDef, map_prod, _root_.map_pow, mvpoly_poly_matrix_eq_lem_40]; rfl

theorem polynomial_rings_eq_of_matrix_lem_10 (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : mvpolyPolyMatrixDef_74 (g * γ) n = mvpolyPolyMatrixDef_74 γ n * mvpolyPolyMatrixDef_74 g n := by
  ext m m'
  rw [Matrix.mul_apply, polynomial_rings_eq_of_matrix_lem_156, matrixCoeffDef_18, ← mvpoly_poly_eq_of_matrix_lem_20, coeff_finite_of_sum_lem (polynomial_rings_eq_of_matrix_lem_6 g m'),
    map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, mvpoly_poly_prod_eq_lem_10, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
  rfl

theorem matrix_eq_lem_2904 (n : ℕ) : mvpolyPolyMatrixDef_74 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  rw [polynomial_rings_eq_of_matrix_lem_156, matrixCoeffDef_18, show prodMatrixDef 1 m'.1 = prod_eq_lem_2 K m'.1 by simp [prodMatrixDef, prod_eq_lem_2, matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply],
    mvpoly_poly_eq_lem_74, MvPolynomial.coeff_monomial, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff, eq_comm]

theorem polynomial_rings_eq_of_matrix_det_lem_8 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    tensorLiouvilleDef_10 (mvpolyPolyMatrixDef_74 g n) (⊥ : M.Sub (CombinatoricsGraphNs4 n)) = ⊥ := by
  refine le_antisymm (fun y hy => ?_) bot_le
  have h : arithmeticAction M.W (mvpolyPolyMatrixDef_74 g⁻¹ n) (arithmeticAction M.W (mvpolyPolyMatrixDef_74 g n) y) = y := by
    rw [core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_10, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), matrix_eq_lem_2904, polynomial_rings_mem_lem_82]; rfl
  simpa [show arithmeticAction M.W (mvpolyPolyMatrixDef_74 g n) y = 0 from hy] using h.symm

theorem sum_mem_lem_148 (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : CombinatoricsGraphNs4 n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun x hx => ⟨![x.2, x.1 - x.2, n - x.1], Finset.mem_piAntidiag.2 ⟨?_, fun _ _ => Finset.mem_univ _⟩⟩)
    (fun m _ => ?_) (fun _ _ => Finset.mem_univ _) (fun m _ => ?_) (fun x hx => ?_) fun _ _ => rfl
  · simp [Fin.sum_univ_three] at hx ⊢
    omega
  · have := mvpoly_poly_eq_lem_348 m
    simp
    omega
  · have := mvpoly_poly_eq_lem_348 m
    refine Subtype.ext (funext fun k => ?_)
    fin_cases k <;> simp <;> omega
  · simp at hx ⊢
    congr 1
    omega

theorem card_eq_lem_268 (n : ℕ) : (Fintype.card (CombinatoricsGraphNs4 n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  simpa [← Nat.sum_range_add_choose] using sum_mem_lem_148 (fun _ => (1 : ℝ)) n

theorem polynomial_rings_eq_of_matrix_det_lem_6 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R)
    (hn : 2 * R ≤ n + 1) :
    matrixLinearDef_900 (⊤ : M.Sub (CombinatoricsGraphNs4 n)) - matrixLinearDef_900 (matrixDef_664 g z R n) = (n + 1) * polynomialRingsDef_558 z R - matrixPrimeZmodDef z R := by
  rw [show matrixDef_664 g z R n = (sum_eq_of_has_deriv_lem fun m : CombinatoricsGraphNs4 n => z.step (R - m.1 0)).map (mvpolyPolyMatrixDef_74 g n) from rfl,
    MatrixLinearNs254.core_arithmetic_prop_of_matrix_lem_88 (polynomial_rings_eq_of_matrix_det_lem_8 hg n), sum_eq_lem_2432, card_eq_lem_38, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
    sum_mem_lem_148 (fun j => M.mass_2 - matrixLinearDef_900 (z.step (R - j))) n]
  exact_mod_cast sum_mem_lem_1460 hz (q := n + 1) hn

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370
