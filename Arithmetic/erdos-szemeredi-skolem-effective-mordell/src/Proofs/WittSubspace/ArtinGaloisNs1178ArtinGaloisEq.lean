module
public import Proofs.WittSubspace.ArtinGaloisNs1178MvpolyPolyWeighted

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.ArtinGaloisNs1178
open MvPolynomial Arithmetic2.V.EffectiveForm Matrix

private theorem artin_galois_eq_of_mvpoly_poly_lem_294 {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

public theorem witt_subspace_ne_zero_lem_184 : IsMvpolyPolyMatrixNeZeroPred10 := by
  intro g M s R hR τ hτ E₀ h_step_hyp_40588 a κ μ B h_sum_hyp_86 hB h_step_hyp_18170
  have hκ : κ ≠ 0 := left_ne_zero_of_mul h_sum_hyp_86
  have h_step_hyp_3008 : matrixDef_668 M τ a ≠ 0 := right_ne_zero_of_mul h_sum_hyp_86
  have hQ : ∀ e e' : MatrixStruct28 g M, ∑ j, ∑ k, B j k *
      (matrixDef_900 {j} M τ 0 e.1 * matrixDef_900 {k} M τ 0 e'.1) = 0 := by
    intro e e'
    obtain ⟨hb, h_mem_hyp_616⟩ := hR a e e'
    have h := h_mem_hyp_616 τ hτ
    dsimp only at h
    obtain ⟨h1, h2⟩ := h
    simp only [mvpolyPolyMatrixDef] at h2
    set r := fun c => aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M) (matrixDef_668 M τ))
      (R a e e' c) with hr
    have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ c, aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M) fun b =>
        κ * matrixDef_668 M τ b) (R a e e' c) = κ ^ 3 * r c := by
      intro c
      rw [show (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M) fun b => κ * matrixDef_668 M τ b) =
        fun v => κ ^ (v.elim 0 fun _ => 1) * v.elim (matrixLinearDef_1310 M) (matrixDef_668 M τ) from
          funext fun o => by cases o <;> simp]
      exact artin_galois_eq_of_mvpoly_poly_lem_294 (hb c).2 κ _
    set S := fun c => ∑ j, ∑ k, B j k * matrixDef_900 {j, k} M τ 0 c with hS
    have hp := h_step_hyp_18170 e e'
    simp only [nat_deg_eq_of_mvpoly_poly_lem_12] at hp
    have matrix_linear_eq_lem_5150 : ∑ c, κ ^ 3 * r c * (μ * (κ * matrixDef_668 M τ c) + S c) =
        κ ^ 3 * μ * κ * ∑ c, r c * matrixDef_668 M τ c + κ ^ 3 * ∑ c, r c * S c := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hswap : ∑ c, r c * S c = ∑ j, ∑ k, B j k * ∑ c, r c * matrixDef_900 {j, k} M τ 0 c := by
      simp only [hS, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
    have hsym : ∑ j, ∑ k, B j k * (matrixDef_900 {k} M τ 0 e.1 * matrixDef_900 {j} M τ 0 e'.1) =
        ∑ j, ∑ k, B j k * (matrixDef_900 {j} M τ 0 e.1 * matrixDef_900 {k} M τ 0 e'.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hB.apply j k]
    have witt_subspace_eq_zero_lem_174 : κ ^ 3 * (2 ^ g * matrixDef_668 M τ a ^ 2) * (2 * ∑ j, ∑ k, B j k *
        (matrixDef_900 {j} M τ 0 e.1 * matrixDef_900 {k} M τ 0 e'.1)) = 0 := by
      rw [← hp, matrix_linear_eq_lem_5150, hswap, h1, mul_zero, zero_add]
      have h3 : ∑ j, ∑ k, B j k * ∑ c, r c * matrixDef_900 {j, k} M τ 0 c =
          ∑ j, ∑ k, B j k * (2 ^ g * matrixDef_668 M τ a ^ 2 *
            (matrixDef_900 {j} M τ 0 e.1 * matrixDef_900 {k} M τ 0 e'.1 +
              matrixDef_900 {k} M τ 0 e.1 * matrixDef_900 {j} M τ 0 e'.1)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [h2 j k]
      rw [h3]
      have hsplit : ∑ j, ∑ k, B j k * (2 ^ g * matrixDef_668 M τ a ^ 2 *
          (matrixDef_900 {j} M τ 0 e.1 * matrixDef_900 {k} M τ 0 e'.1 +
            matrixDef_900 {k} M τ 0 e.1 * matrixDef_900 {j} M τ 0 e'.1)) =
          2 ^ g * matrixDef_668 M τ a ^ 2 *
            ((∑ j, ∑ k, B j k * (matrixDef_900 {j} M τ 0 e.1 * matrixDef_900 {k} M τ 0 e'.1)) +
              ∑ j, ∑ k, B j k * (matrixDef_900 {k} M τ 0 e.1 * matrixDef_900 {j} M τ 0 e'.1)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hsym]
      ring
    have coeff_ne_zero_of_val_lem : κ ^ 3 * (2 ^ g * matrixDef_668 M τ a ^ 2) * 2 ≠ 0 := by
      have : (2 : ℂ) ≠ 0 := two_ne_zero
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ h_step_hyp_3008))) this
    rw [← mul_assoc] at witt_subspace_eq_zero_lem_174
    exact (mul_eq_zero.mp witt_subspace_eq_zero_lem_174).resolve_left coeff_ne_zero_of_val_lem
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => matrixDef_900 {j} M τ 0 (E₀ i).1 with hA
  have diff_det_eq_of_matrix_lem_6 : IsUnit A.det := isUnit_iff_ne_zero.mpr h_step_hyp_40588
  have h_step_hyp_44752 : A * B * Aᵀ = 0 := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← hQ (E₀ i) (E₀ i')]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hA, Matrix.of_apply]
    ring
  have h_step_hyp_57910 : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  calc B = A⁻¹ * (A * B * Aᵀ) * Aᵀ⁻¹ := by
        rw [Matrix.mul_assoc A, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A diff_det_eq_of_matrix_lem_6, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv Aᵀ h_step_hyp_57910, Matrix.mul_one]
    _ = 0 := by rw [h_step_hyp_44752, Matrix.mul_zero, Matrix.zero_mul]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.ArtinGaloisNs1178
