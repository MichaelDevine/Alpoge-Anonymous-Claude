module

public import Proofs.MvPolynomial.MvpolyMatrixDet161

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open MvPolynomial Finset

abbrev aux_sym_1395 (n N : ℕ) : Finset (Fin n →₀ ℕ) := finsuppAntidiag univ N

lemma aux_eq_lem_6065 (n N : ℕ) :
    (aux_sym_1395 n N : Set (Fin n →₀ ℕ)) = {μ | μ.degree = N} := by
  ext μ
  simp [Finsupp.degree_eq_sum]

def linearMapDef_74 (K : Type) [Field K] (n N : ℕ) :
    Module.Basis (aux_sym_1395 n N : Set (Fin n →₀ ℕ)) K (homogeneousSubmodule (Fin n) K N) :=
  Finsupp.basisSingleOne.map
    ((AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) _).symm ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [homogeneousSubmodule_eq_finsupp_supported, aux_eq_lem_6065]))

lemma mvpoly_eq_lem_100 (K : Type) [Field K] (n N : ℕ) (μ : (aux_sym_1395 n N : Set (Fin n →₀ ℕ))) :
    (linearMapDef_74 K n N μ : MvPolynomial (Fin n) K) = monomial (μ : Fin n →₀ ℕ) 1 := by
  ext m
  simp only [linearMapDef_74, coeff_monomial, AddMonoidAlgebra.supportedEquivFinsupp]
  simp
  rw [Finsupp.supportedEquivFinsupp_symm_single, Finsupp.single_apply]

lemma matrix_prod_eq_lem {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (μ : Fin n →₀ ℕ) :
    subst (Matrix.diagonal d) (monomial μ (1 : K)) = C (∏ i, d i ^ μ i) * monomial μ 1 := by
  have h : (fun i => ∑ j, C (Matrix.diagonal d i j) * X j) = fun i => C (d i) * (X i : MvPolynomial (Fin n) K) := by
    funext i
    simp [Matrix.diagonal_apply, apply_ite C, ite_mul]
  simp [subst, h, monomial_eq, Finsupp.prod_fintype, mul_pow, Finset.prod_mul_distrib]

lemma matrix_prod_lem {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ)
    (μ : (aux_sym_1395 n N : Set (Fin n →₀ ℕ))) :
    auxDef_2944 (Matrix.diagonal d) N (linearMapDef_74 K n N μ) =
      (∏ i, d i ^ (μ : Fin n →₀ ℕ) i) • linearMapDef_74 K n N μ := by
  apply Subtype.ext
  change subst (Matrix.diagonal d) (linearMapDef_74 K n N μ : MvPolynomial (Fin n) K) = _
  rw [Submodule.coe_smul, mvpoly_eq_lem_100, matrix_prod_eq_lem, smul_eq_C_mul]

lemma matrix_det_eq_lem_53 {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ) :
    LinearMap.det (auxDef_2944 (Matrix.diagonal d) N) = ∏ i, d i ^ ∑ μ ∈ aux_sym_1395 n N, μ i := by
  classical
  have hM : LinearMap.toMatrix (linearMapDef_74 K n N) (linearMapDef_74 K n N) (auxDef_2944 (Matrix.diagonal d) N) =
      Matrix.diagonal fun μ : (aux_sym_1395 n N : Set (Fin n →₀ ℕ)) => ∏ i, d i ^ (μ : Fin n →₀ ℕ) i := by
    ext μ ν
    rw [LinearMap.toMatrix_apply, matrix_prod_lem, map_smul, Module.Basis.repr_self,
      Matrix.diagonal_apply, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : μ = ν
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← LinearMap.det_toMatrix (linearMapDef_74 K n N), hM, Matrix.det_diagonal, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_coe_sort (aux_sym_1395 n N) fun μ => μ i

lemma sum_eq_lem_104 (n N : ℕ) (i j : Fin n) :
    ∑ μ ∈ aux_sym_1395 n N, μ i = ∑ μ ∈ aux_sym_1395 n N, μ j := by
  have hmem : ∀ μ ∈ aux_sym_1395 n N, Finsupp.equivMapDomain (Equiv.swap i j) μ ∈ aux_sym_1395 n N := by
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

lemma sum_eq_lem_882 (n N : ℕ) (i : Fin n) :
    n * ∑ μ ∈ aux_sym_1395 n N, μ i = N * #(aux_sym_1395 n N) := by
  calc n * ∑ μ ∈ aux_sym_1395 n N, μ i = ∑ j, ∑ μ ∈ aux_sym_1395 n N, μ j := by
        simp [sum_eq_lem_104 n N _ i]
    _ = ∑ μ ∈ aux_sym_1395 n N, ∑ j, μ j := Finset.sum_comm
    _ = ∑ μ ∈ aux_sym_1395 n N, N :=
        Finset.sum_congr rfl fun μ hμ => (mem_finsuppAntidiag.1 hμ).1
    _ = N * #(aux_sym_1395 n N) := by simp [mul_comm]

theorem aux_lem_23917 : matrixDetFinrankDef_6 := by
  intro K _ n N d
  have hD : Module.finrank K (homogeneousSubmodule (Fin n) K N) = #(aux_sym_1395 n N) := by
    rw [Module.finrank_eq_card_basis (linearMapDef_74 K n N)]
    simp
  rw [matrix_det_eq_lem_53, hD, ← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm, sum_eq_lem_882]

end aux_sym_5167.AuxNs3151.AuxNs963
