module

public import Proofs.MatrixLinear.MatrixLinearNs326MvpolyPolySubmodule

@[expose] public section

noncomputable section

namespace Arithmetic2.AmpleCotangent.MatrixLinearNs326

open MvPolynomial Finset

abbrev degAbsDef (n N : ℕ) : Finset (Fin n →₀ ℕ) := finsuppAntidiag univ N

lemma deg_abs_eq_lem_2 (n N : ℕ) :
    (degAbsDef n N : Set (Fin n →₀ ℕ)) = {μ | μ.degree = N} := by
  ext μ
  simp [Finsupp.degree_eq_sum]

def submoduleDef_196 (K : Type) [Field K] (n N : ℕ) :
    Module.Basis (degAbsDef n N : Set (Fin n →₀ ℕ)) K (homogeneousSubmodule (Fin n) K N) :=
  Finsupp.basisSingleOne.map
    ((AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) _).symm ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [homogeneousSubmodule_eq_finsupp_supported, deg_abs_eq_lem_2]))

lemma mvpoly_poly_eq_lem_1190 (K : Type) [Field K] (n N : ℕ) (μ : (degAbsDef n N : Set (Fin n →₀ ℕ))) :
    (submoduleDef_196 K n N μ : MvPolynomial (Fin n) K) = monomial (μ : Fin n →₀ ℕ) 1 := by
  ext m
  simp only [submoduleDef_196, coeff_monomial, AddMonoidAlgebra.supportedEquivFinsupp]
  simp
  rw [Finsupp.supportedEquivFinsupp_symm_single, Finsupp.single_apply]

lemma matrix_prod_eq_lem_2 {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (μ : Fin n →₀ ℕ) :
    subst (Matrix.diagonal d) (monomial μ (1 : K)) = C (∏ i, d i ^ μ i) * monomial μ 1 := by
  have h : (fun i => ∑ j, C (Matrix.diagonal d i j) * X j) = fun i => C (d i) * (X i : MvPolynomial (Fin n) K) := by
    funext i
    simp [Matrix.diagonal_apply, apply_ite C, ite_mul]
  simp [subst, h, monomial_eq, Finsupp.prod_fintype, mul_pow, Finset.prod_mul_distrib]

lemma matrix_prod_eq_lem {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ)
    (μ : (degAbsDef n N : Set (Fin n →₀ ℕ))) :
    mvpolyPolyDef_306 (Matrix.diagonal d) N (submoduleDef_196 K n N μ) =
      (∏ i, d i ^ (μ : Fin n →₀ ℕ) i) • submoduleDef_196 K n N μ := by
  apply Subtype.ext
  change subst (Matrix.diagonal d) (submoduleDef_196 K n N μ : MvPolynomial (Fin n) K) = _
  rw [Submodule.coe_smul, mvpoly_poly_eq_lem_1190, matrix_prod_eq_lem_2, smul_eq_C_mul]

lemma matrix_det_sum_mem_lem_2 {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ) :
    LinearMap.det (mvpolyPolyDef_306 (Matrix.diagonal d) N) = ∏ i, d i ^ ∑ μ ∈ degAbsDef n N, μ i := by
  classical
  have hM : LinearMap.toMatrix (submoduleDef_196 K n N) (submoduleDef_196 K n N) (mvpolyPolyDef_306 (Matrix.diagonal d) N) =
      Matrix.diagonal fun μ : (degAbsDef n N : Set (Fin n →₀ ℕ)) => ∏ i, d i ^ (μ : Fin n →₀ ℕ) i := by
    ext μ ν
    rw [LinearMap.toMatrix_apply, matrix_prod_eq_lem, map_smul, Module.Basis.repr_self,
      Matrix.diagonal_apply, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : μ = ν
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← LinearMap.det_toMatrix (submoduleDef_196 K n N), hM, Matrix.det_diagonal, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_coe_sort (degAbsDef n N) fun μ => μ i

lemma sum_mem_lem_294 (n N : ℕ) (i j : Fin n) :
    ∑ μ ∈ degAbsDef n N, μ i = ∑ μ ∈ degAbsDef n N, μ j := by
  have hmem : ∀ μ ∈ degAbsDef n N, Finsupp.equivMapDomain (Equiv.swap i j) μ ∈ degAbsDef n N := by
    intro μ hμ
    simp only [mem_finsuppAntidiag, subset_univ, and_true] at hμ ⊢
    rw [← hμ]
    exact Equiv.sum_comp (Equiv.swap i j).symm μ
  refine Finset.sum_nbij' (fun μ => Finsupp.equivMapDomain (Equiv.swap i j) μ)
    (fun μ => Finsupp.equivMapDomain (Equiv.swap i j) μ) hmem hmem ?_ ?_ ?_
  · intro μ _
    ext k
    simp [Finsupp.equivMapDomain_apply]
  · intro μ _
    ext k
    simp [Finsupp.equivMapDomain_apply]
  · intro μ _
    simp [Finsupp.equivMapDomain_apply]

lemma sum_mem_lem_2042 (n N : ℕ) (i : Fin n) :
    n * ∑ μ ∈ degAbsDef n N, μ i = N * #(degAbsDef n N) := by
  calc n * ∑ μ ∈ degAbsDef n N, μ i = ∑ j, ∑ μ ∈ degAbsDef n N, μ j := by
        simp [sum_mem_lem_294 n N _ i]
    _ = ∑ μ ∈ degAbsDef n N, ∑ j, μ j := Finset.sum_comm
    _ = ∑ μ ∈ degAbsDef n N, N :=
        Finset.sum_congr rfl fun μ hμ => (mem_finsuppAntidiag.1 hμ).1
    _ = N * #(degAbsDef n N) := by simp [mul_comm]

theorem finrank_submodule_eq_lem_38 : FinrankSubmoduleMatrixStruct4 := by
  intro K _ n N d
  have hD : Module.finrank K (homogeneousSubmodule (Fin n) K N) = #(degAbsDef n N) := by
    rw [Module.finrank_eq_card_basis (submoduleDef_196 K n N)]
    simp
  rw [matrix_det_sum_mem_lem_2, hD, ← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm, sum_mem_lem_2042]

end Arithmetic2.AmpleCotangent.MatrixLinearNs326
