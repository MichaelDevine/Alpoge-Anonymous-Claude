import Proofs.WittSubspace.WittSubspaceNs1056Prime202

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace MatrixLinearNs1148

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem matrix_linear_mem_lem_974 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans hγ

theorem matrix_linear_eq_lem_3014 (m : ℕ) (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) (k : ℕ) :
    deg_ne_lem p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, val_iff_lem_160]
  congr 1
  simp only [primeDef_54, pow_succ]
  field_simp

theorem matrix_linear_mem_of_coeff_lem_12 (m : ℕ) (x : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ j / p ^ m)) (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ev K (primeDef_54 2 (m + 1)) x (monomial a 1) ∈ IsSubmoduleAbsLePred p dep K ω (Λ * deg_ne_lem p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, deg_ne_lem, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have core_arithmetic_eq_lem_15176 : ev K (primeDef_54 2 (m + 1)) x (X v) ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := witt_subspace_mem_lem_190 (abs_mem_lem_232 core_arithmetic_eq_lem_15176 k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [witt_subspace_le_lem_1044, matrix_linear_eq_lem_3014]
    refine matrix_linear_mem_lem_974 (le_of_eq ?_) h
    ring

theorem matrix_linear_mem_of_coeff_lem (m : ℕ) (x : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (Λ * p ^ j / p ^ m)) (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)))
    (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 δ) : ev K (primeDef_54 2 (m + 1)) x Q ∈ IsSubmoduleAbsLePred p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (matrix_linear_mem_lem_974 (mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hQ a ha) hΛ) (matrix_linear_mem_of_coeff_lem_12 m x Λ hx a))

end MatrixLinearNs1148

open MatrixLinearNs1148 in
theorem submodule_eq_lem_300 : MatrixLinearNs1148 := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := witt_subspace_mem_lem_190
    (matrix_linear_mem_of_coeff_lem m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (witt_subspace_mem_lem_516 I hP))
    (matrix_linear_mem_of_coeff_lem m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (supp_iff_lem_50.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
