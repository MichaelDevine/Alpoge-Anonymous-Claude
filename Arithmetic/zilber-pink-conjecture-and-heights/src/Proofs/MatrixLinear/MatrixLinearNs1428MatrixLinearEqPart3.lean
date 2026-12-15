import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

private lemma matrix_linear_eq_zero_of_matrix_lem_104 {n : Type} [Fintype n] {H z : Matrix n n ℝ}
    (hH : H.PosDef) (hz : zᵀ * H = H * z) (v : n → ℝ) (h : z *ᵥ (z *ᵥ v) = 0) :
    z *ᵥ v = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have hpos := hH.dotProduct_mulVec_pos coeff_ne_zero_of_val_lem
  have witt_subspace_eq_zero_lem_174 : star (z *ᵥ v) ⬝ᵥ H *ᵥ (z *ᵥ v) = 0 := by
    rw [star_trivial, mulVec_mulVec, ← hz, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, h, zero_dotProduct]
  linarith

private lemma matrix_linear_eq_zero_of_matrix_lem_108 {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (M : Matrix n n ℝ)
    (h : z * (z * M) = 0) : z * M = 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  apply matrix_linear_eq_zero_of_matrix_lem_104 hH hz
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, h, Matrix.zero_mulVec]

private lemma matrix_linear_eq_zero_of_matrix_lem_30 {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (k : ℕ) (M : Matrix n n ℝ)
    (h : z ^ (k + 1) * M = 0) : z * M = 0 := by
  induction k generalizing M with
  | zero => simpa using h
  | succ k ih =>
    apply matrix_linear_eq_zero_of_matrix_lem_108 hH hz
    apply ih
    rw [← mul_assoc, ← pow_succ]
    exact h

theorem matrix_linear_eq_lem_1338 : MatrixLinearNs2338 := by
  intro g J L matrix_eq_zero_lem_168 mvpoly_poly_submodule_exists_lem_6 h_lin_indep_hyp_32 h_step_hyp_32212 z hz
  obtain ⟨h_mem_hyp_3538, h_norm_lt_hyp_2⟩ := Submodule.mem_inf.mp hz
  have hanti : z * J + J * z = 0 := by simpa [pp] using h_norm_lt_hyp_2
  have hzJ : z * J = -(J * z) := eq_neg_of_add_eq_zero_left hanti
  obtain ⟨h_le_hyp_4674, -, hH⟩ := matrix_eq_zero_lem_168
  have ideal_mem_lem_130 : zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = (-(Matrix.J (Fin g) ℝ * J)) * z := by
    have h_matrix_hyp_42 : zᵀ * Matrix.J (Fin g) ℝ = -(Matrix.J (Fin g) ℝ * z) :=
      eq_neg_of_add_eq_zero_left (mvpoly_poly_submodule_exists_lem_6 z h_mem_hyp_3538)
    calc zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = -((zᵀ * Matrix.J (Fin g) ℝ) * J) := by
          rw [mul_neg, mul_assoc]
      _ = Matrix.J (Fin g) ℝ * (z * J) := by rw [h_matrix_hyp_42, neg_mul, neg_neg, mul_assoc]
      _ = (-(Matrix.J (Fin g) ℝ * J)) * z := by rw [hzJ, mul_neg, neg_mul, mul_assoc]
  have h_step_hyp_13238 : ∀ m : ℕ, J * z ^ (m + 1) ∈ L := by
    intro m
    induction m with
    | zero =>
      have h_le_hyp_1738 : J * z ^ (0 + 1) = (1 / 2 : ℝ) • (J * z - z * J) := by
        rw [hzJ, zero_add, pow_one]
        module
      rw [h_le_hyp_1738]
      exact L.smul_mem _ (h_step_hyp_32212 z h_mem_hyp_3538)
    | succ m ih =>
      have hright : (J * z ^ (m + 1)) * z = J * z ^ (m + 1 + 1) := by
        rw [mul_assoc, ← pow_succ]
      have hleft : z * (J * z ^ (m + 1)) = -(J * z ^ (m + 1 + 1)) := by
        rw [← mul_assoc, hzJ, neg_mul, mul_assoc, ← pow_succ']
      have h_le_hyp_1738 : J * z ^ (m + 1 + 1) =
          (1 / 2 : ℝ) • ((J * z ^ (m + 1)) * z - z * (J * z ^ (m + 1))) := by
        rw [hright, hleft]
        module
      rw [h_le_hyp_1738]
      exact L.smul_mem _ (h_lin_indep_hyp_32 _ ih z h_mem_hyp_3538)
  have h_step_hyp_31116 : Commute J (z * z) := by
    show J * (z * z) = z * z * J
    rw [mul_assoc z z J, hzJ, mul_neg, ← mul_assoc z J z, hzJ, neg_mul, neg_neg, mul_assoc]
  have hodd : ∀ n : ℕ, z * (z * z) ^ (n + 1) ∈ matrix_linear_exists_lem_284 (L : Set (AbelianHeightsNs14 g ℝ)) := by
    intro n
    set W := (z * z) ^ (n + 1) with hW
    have h_le_hyp_8676 : Commute J W := h_step_hyp_31116.pow_right _
    have h_step_hyp_59616 : Commute z W := ((Commute.refl z).mul_right (Commute.refl z)).pow_right _
    have h_mem_hyp_660 : J * W ∈ L := by
      have matrix_linear_eq_lem_5150 : W = z ^ (2 * n + 1 + 1) := by
        rw [hW, ← sq, ← pow_mul]
        congr 1
      rw [matrix_linear_eq_lem_5150]
      exact h_step_hyp_13238 _
    have h_mem_hyp_954 : J * z ∈ L := by simpa using h_step_hyp_13238 0
    have h_eq_hyp_6100 : (J * W) * (J * z) = -(z * W) := by
      calc (J * W) * (J * z) = J * (W * J) * z := by simp only [mul_assoc]
        _ = (J * J) * (W * z) := by rw [← h_le_hyp_8676.eq]; simp only [mul_assoc]
        _ = -(z * W) := by rw [h_le_hyp_4674, neg_one_mul, ← h_step_hyp_59616.eq]
    have h_mem_hyp_2252 : (J * z) * (J * W) = z * W := by
      calc (J * z) * (J * W) = J * (z * J) * W := by simp only [mul_assoc]
        _ = -((J * J) * (z * W)) := by rw [hzJ]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = z * W := by rw [h_le_hyp_4674, neg_one_mul, neg_neg]
    have h_step_hyp_61602 : z * W = (-1 / 2 : ℝ) • ((J * W) * (J * z) - (J * z) * (J * W)) := by
      rw [h_eq_hyp_6100, h_mem_hyp_2252]
      module
    rw [h_step_hyp_61602]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J * W, h_mem_hyp_660, J * z, h_mem_hyp_954, rfl⟩)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ s : Polynomial ℝ,
      z * ((z * z) * Polynomial.aeval (z * z) s) ∈ matrix_linear_exists_lem_284 (L : Set (AbelianHeightsNs14 g ℝ)) := by
    intro s
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← pow_succ']
    exact Submodule.smul_mem _ _ (hodd i)
  have hint : IsIntegral ℝ (z * z) := IsIntegral.of_finite ℝ (z * z)
  obtain ⟨q, hpq, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (minpoly.ne_zero hint) 0
  have polynomial_rings_eq_lem_1442 : q.coeff 0 ≠ 0 := by
    rw [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff] at hq
    exact hq
  have artin_galois_exists_of_submodule_matrix_lem : (z * z) ^ Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)) *
      Polynomial.aeval (z * z) q = 0 := by
    have := minpoly.aeval ℝ (z * z)
    rw [hpq] at this
    simpa using this
  set Q := Polynomial.aeval (z * z) q with h_step_hyp_55996
  have h_step_hyp_31988 : z * Q = 0 := by
    apply matrix_linear_eq_zero_of_matrix_lem_30 hH ideal_mem_lem_130 (2 * Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)))
    rw [pow_succ', pow_mul, sq, mul_assoc, artin_galois_exists_of_submodule_matrix_lem, mul_zero]
  have hQ : Q = (z * z) * Polynomial.aeval (z * z) (Polynomial.divX q) +
      algebraMap ℝ (AbelianHeightsNs14 g ℝ) (q.coeff 0) := by
    rw [h_step_hyp_55996]
    nth_rewrite 1 [← Polynomial.X_mul_divX_add q]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have hsum : z * ((z * z) * Polynomial.aeval (z * z) (Polynomial.divX q)) =
      -(q.coeff 0 • z) := by
    rw [hQ, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at h_step_hyp_31988
    exact eq_neg_of_add_eq_zero_left h_step_hyp_31988
  have hzeq : z = (-(q.coeff 0)⁻¹) • (z * ((z * z) *
      Polynomial.aeval (z * z) (Polynomial.divX q))) := by
    rw [hsum, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ polynomial_rings_eq_lem_1442, one_smul]
  rw [hzeq]
  exact Submodule.smul_mem _ _ (matrix_linear_eq_of_mvpoly_poly_lem_444 _)

end MatrixLinearNs2372.MatrixLinearNs1428
