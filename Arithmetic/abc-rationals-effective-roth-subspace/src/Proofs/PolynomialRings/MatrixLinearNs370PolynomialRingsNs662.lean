module

public import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMem750
public import Proofs.MatrixLinear.PlacedTensorLiouvilleBlocksMatrixLinearIff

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

theorem polynomial_rings_eq_of_matrix_lem_156 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : mvpolyPolyMatrixDef_74 g n = matrixCoeffDef_18 (fun m : CombinatoricsGraphNs4 n => prodMatrixDef g m.1) n :=
  rfl

theorem mvpoly_poly_eq_lem_348 (m : CombinatoricsGraphNs4 n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem mvpoly_poly_eq_lem_74 (m : Fin 3 → ℕ) : prod_eq_lem_2 K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [prod_eq_lem_2]

theorem mvpoly_poly_eq_lem_660 (l : Fin 3 → K) : (matrix_linear_prop_of_mvpoly_poly_lem_16 l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i

theorem matrix_eq_lem_2906 (l : Fin 3 → K) (j : ℕ) : (matrix_linear_prop_of_mvpoly_poly_lem_16 l ^ j).IsHomogeneous j := by
  simpa using (mvpoly_poly_eq_lem_660 l).pow j

theorem polynomial_rings_eq_of_matrix_lem_6 (g : Matrix (Fin 3) (Fin 3) K) (m : CombinatoricsGraphNs4 n) : (prodMatrixDef g m.1).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun r => matrix_linear_prop_of_mvpoly_poly_lem_16 (g r) ^ m.1 r) m.1
    fun r _ => matrix_eq_lem_2906 (g r) _
  rwa [(Finset.mem_piAntidiag.1 m.2).1] at h

theorem coeff_finite_of_sum_lem {F : PolynomialRingsNs662 K} (hF : F.IsHomogeneous n) :
    F = ∑ m : CombinatoricsGraphNs4 n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • prod_eq_lem_2 K m.1 := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, mvpoly_poly_eq_lem_74, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Equiv.symm_apply_eq]
  by_cases hd : d.degree = n
  · have hm : (d : Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ n := by
      simpa [Finsupp.degree_eq_sum] using hd
    rw [Finset.sum_eq_single (⟨d, hm⟩ : CombinatoricsGraphNs4 n)
      (fun m _ h => ite_eq_right fun e => h (by exact Subtype.ext e)) (by simp)]
    rw [ite_eq_left (by rfl), Finsupp.equivFunOnFinite_symm_coe]
  · rw [hF.coeff_eq_zero hd]
    refine (Finset.sum_eq_zero fun m _ => ite_eq_right fun e => hd ?_).symm
    have := (Finset.mem_piAntidiag.1 m.2).1
    rw [e] at this
    simpa [Finsupp.degree_eq_sum] using this

theorem coeff_eq_of_sum_lem_2 (T : PolynomialRingsNs662 K →ₗ[K] K) {F : PolynomialRingsNs662 K} (hF : F.IsHomogeneous n) :
    ∑ m : CombinatoricsGraphNs4 n, T (prod_eq_lem_2 K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [coeff_finite_of_sum_lem hF]
  simp [mul_comm]

theorem mvpoly_poly_prod_eq_lem_10 {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (prod_eq_lem_2 K m) = ∏ r, f r ^ m r := by
  simp [prod_eq_lem_2]

theorem mvpoly_poly_matrix_eq_lem_40 (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => matrix_linear_prop_of_mvpoly_poly_lem_16 (γ r)) (matrix_linear_prop_of_mvpoly_poly_lem_16 l) = matrix_linear_prop_of_mvpoly_poly_lem_16 (Matrix.vecMul l γ) := by
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem polynomial_rings_eq_of_matrix_lem_10 (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : mvpolyPolyMatrixDef_74 (g * γ) n = mvpolyPolyMatrixDef_74 γ n * mvpolyPolyMatrixDef_74 g n := by
  ext m m'
  have h := coeff_eq_of_sum_lem_2 ((MvPolynomial.lcoeff K (Finsupp.equivFunOnFinite.symm m.1)) ∘ₗ
    (MvPolynomial.aeval fun r => matrix_linear_prop_of_mvpoly_poly_lem_16 (γ r)).toLinearMap) (polynomial_rings_eq_of_matrix_lem_6 g m')
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, mvpoly_poly_prod_eq_lem_10, MvPolynomial.lcoeff_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [prodMatrixDef, map_prod, _root_.map_pow, mvpoly_poly_matrix_eq_lem_40]
  rfl

theorem matrix_eq_lem_2904 (n : ℕ) : mvpolyPolyMatrixDef_74 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : prodMatrixDef (1 : Matrix (Fin 3) (Fin 3) K) m'.1 = prod_eq_lem_2 K m'.1 := by
    simp [prodMatrixDef, prod_eq_lem_2, matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply, apply_ite MvPolynomial.C]
  rw [polynomial_rings_eq_of_matrix_lem_156, matrixCoeffDef_18, this, mvpoly_poly_eq_lem_74, MvPolynomial.coeff_monomial, Matrix.one_apply]
  exact if_congr ((Equiv.injective _).eq_iff.trans (Subtype.ext_iff.symm.trans eq_comm)) rfl rfl

theorem polynomial_rings_eq_of_matrix_det_lem_8 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    tensorLiouvilleDef_10 (mvpolyPolyMatrixDef_74 g n) (⊥ : M.Sub (CombinatoricsGraphNs4 n)) = ⊥ :=
  core_arithmetic_eq_of_matrix_lem_10 (s := mvpolyPolyMatrixDef_74 g⁻¹ n) (by rw [← polynomial_rings_eq_of_matrix_lem_10, Matrix.mul_nonsing_inv g hg.isUnit, matrix_eq_lem_2904])

theorem sum_mem_lem_148 (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : CombinatoricsGraphNs4 n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun a ha => ⟨![a.2, a.1 - a.2, n - a.1], ?_⟩) (fun m _ => ?_) (by simp) (fun m _ => ?_) (fun a ha => ?_)
    fun _ _ => rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_three, Finset.mem_univ, implies_true, and_true]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · have := mvpoly_poly_eq_lem_348 m
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · have := mvpoly_poly_eq_lem_348 m
    ext r
    fin_cases r <;> simp
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    obtain ⟨d, j⟩ := a
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sigma.mk.injEq, heq_eq_eq, and_true] at ha ⊢
    omega

theorem card_eq_lem_268 (n : ℕ) : (Fintype.card (CombinatoricsGraphNs4 n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  have h := sum_mem_lem_148 (fun _ => 1) n
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [h, Nat.cast_choose_two]
  push_cast
  rw [Finset.sum_add_distrib, abs_sum_le_lem_198]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem polynomial_rings_eq_of_matrix_det_lem_6 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R)
    (hn : 2 * R ≤ n + 1) :
    matrixLinearDef_900 (⊤ : M.Sub (CombinatoricsGraphNs4 n)) - matrixLinearDef_900 (matrixDef_664 g z R n) = (n + 1) * polynomialRingsDef_558 z R - matrixPrimeZmodDef z R := by
  have h := sum_mem_lem_1460 hz hn
  rw [← sum_mem_lem_148 fun j => M.mass_2 - matrixLinearDef_900 (z.step (R - j)), Finset.sum_sub_distrib] at h
  rw [matrixDef_664, MatrixLinearNs254.core_arithmetic_prop_of_matrix_lem_88 (polynomial_rings_eq_of_matrix_det_lem_8 hg n), sum_eq_lem_2432, card_eq_lem_38]
  simpa using h

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370
