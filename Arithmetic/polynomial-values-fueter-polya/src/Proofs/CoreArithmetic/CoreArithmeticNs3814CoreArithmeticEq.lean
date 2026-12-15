module
public import Proofs.WittSubspace.CoreArithmeticNs2000InfPlaceFin

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs3814
open Corollaries.Curves

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {M : Type} [DecidableEq M]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M)

theorem core_arithmetic_eq_zero_lem_606 (i : M) (u : K) : P.pd (.inr i) (P.x (.inr i) u) = P.x (.inr i) (𝓑.D u) := by
  rw [P.prop_fld_2364, if_pos rfl]

theorem core_arithmetic_eq_zero_lem_366 {i l : M} (h : l ≠ i) (u : K) : P.pd (.inr i) (P.x (.inr l) u) = 0 := by
  rw [P.prop_fld_2364, if_neg (by simpa [eq_comm] using h)]

theorem core_arithmetic_eq_zero_lem_500 {i l : M} (h : l ≠ i) : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
  rw [map_sub, core_arithmetic_eq_zero_lem_606, core_arithmetic_eq_zero_lem_366 P h, 𝓑.prop_fld_716, map_one, sub_zero]

theorem matrix_eq_zero_lem_212 {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.WittSubspaceNs16) : P.pd (.inr i) (matrixDef_28 P j a b) = 0 := by
  classical
  set A : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 P.L := Matrix.of fun b' c => suppCoeffDef P (.inr (j c)) b' with h_step_hyp_60346
  have hA : ∀ b' c, P.pd (.inr i) (A b' c) = 0 := fun b' c =>
    core_arithmetic_eq_zero_lem_366 P (fun h => hi ⟨c, h⟩) _
  show P.pd (.inr i) (A⁻¹ a b) = 0
  by_cases diff_det_eq_of_matrix_lem_6 : IsUnit A.det
  · set AbelianHeightsNs490 : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 P.L := Matrix.of fun a b => P.pd (.inr i) (A⁻¹ a b)
    have hDA : AbelianHeightsNs490 * A = 0 := by
      ext a c
      have h1 := congrArg (P.pd (.inr i)) (congrFun (congrFun (Matrix.nonsing_inv_mul A diff_det_eq_of_matrix_lem_6) a) c)
      rw [Matrix.mul_apply, map_sum] at h1
      have h2 : P.pd (.inr i) ((1 : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 P.L) a c) = 0 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      rw [h2] at h1
      simp only [Derivation.leibniz, hA, smul_eq_mul, mul_zero, zero_add] at h1
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h1]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hD : AbelianHeightsNs490 = 0 := by
      rw [← Matrix.mul_one AbelianHeightsNs490, ← Matrix.mul_nonsing_inv A diff_det_eq_of_matrix_lem_6, ← Matrix.mul_assoc, hDA, Matrix.zero_mul]
    exact congrFun (congrFun hD a) b
  · rw [Matrix.nonsing_inv_apply_not_isUnit A diff_det_eq_of_matrix_lem_6]
    simp

theorem core_arithmetic_eq_zero_lem_964 {i l : M} (hi : i ∉ Set.range j) (h : l ≠ i) (a : 𝓑.WittSubspaceNs16) :
    P.pd (.inr i) (combinatoricsGraphDef_376 P j a l) = 0 := by
  simp only [combinatoricsGraphDef_376, map_sum, Derivation.leibniz, matrix_eq_zero_lem_212 P j hi, suppCoeffDef, core_arithmetic_eq_zero_lem_366 P h, smul_zero, add_zero,
    Finset.sum_const_zero]

theorem sum_eq_lem_836 {i : M} (hi : i ∉ Set.range j) (a : 𝓑.WittSubspaceNs16) :
    P.pd (.inr i) (combinatoricsGraphDef_376 P j a i) = ∑ b, matrixDef_28 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)) := by
  simp only [combinatoricsGraphDef_376, map_sum, Derivation.leibniz, matrix_eq_zero_lem_212 P j hi, suppCoeffDef, core_arithmetic_eq_zero_lem_606, smul_eq_mul, mul_zero,
    add_zero]

theorem deriv_eq_of_mvpoly_poly_lem_192 {o i : M} (a₀ a₁ : 𝓑.WittSubspaceNs16) (hi : i ∉ Set.range j) (h_le_hyp_2316 : o ≠ i)
    (h_coeff_eq_zero_hyp_8 : combinatoricsGraphDef_376 P j a₀ i ≠ 0) (h_eq_hyp_4324 : combinatoricsGraphDef_376 P j a₀ o ≠ 0) (h_eq_hyp_1652 : combinatoricsGraphDef_376 P j a₁ o ≠ 0) :
    Corollaries.Curves.MatrixLinearNs108 P j o a₀ a₁ i = combinatoricsGraphDef_376 P j a₀ o / combinatoricsGraphDef_376 P j a₁ o *
      (combinatoricsGraphDef_376 P j a₀ i * P.pd (.inr i) (combinatoricsGraphDef_376 P j a₁ i) -
        combinatoricsGraphDef_376 P j a₁ i * P.pd (.inr i) (combinatoricsGraphDef_376 P j a₀ i)) / combinatoricsGraphDef_376 P j a₀ i ^ 3 := by
  have hr : artin_galois_eq_lem_56 P j o a₀ a₁ i =
      combinatoricsGraphDef_376 P j a₀ o / combinatoricsGraphDef_376 P j a₁ o * (combinatoricsGraphDef_376 P j a₁ i / combinatoricsGraphDef_376 P j a₀ i) := by
    unfold artin_galois_eq_lem_56
    field_simp
  have hc : P.pd (.inr i) (combinatoricsGraphDef_376 P j a₀ o / combinatoricsGraphDef_376 P j a₁ o) = 0 := by
    rw [Derivation.leibniz_div, core_arithmetic_eq_zero_lem_964 P j hi h_le_hyp_2316, core_arithmetic_eq_zero_lem_964 P j hi h_le_hyp_2316]
    simp
  unfold Corollaries.Curves.MatrixLinearNs108
  rw [hr, Derivation.leibniz, hc, smul_zero, add_zero, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  field_simp

end Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs3814
