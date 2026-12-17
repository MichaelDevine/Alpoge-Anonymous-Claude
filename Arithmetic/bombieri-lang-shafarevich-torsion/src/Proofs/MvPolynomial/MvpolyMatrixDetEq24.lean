module
public import Proofs.NumberField.NumberFieldMvpolyMatrix12

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2675
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Matrix

private theorem aeval_eq_of_mvpoly_complex_lem_15 {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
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

public theorem aux_lem_20555 : mvpolyMatrixComplexDef_36 := by
  intro g M s R hR τ hτ E₀ h_step_35869 a κ μ B h_step_17674 hB h_step_16059
  have hκ : κ ≠ 0 := left_ne_zero_of_mul h_step_17674
  have h_step_2607 : matrixComplexDef_138 M τ a ≠ 0 := right_ne_zero_of_mul h_step_17674
  have hQ : ∀ e e' : auxDef_3815 g M, ∑ j, ∑ k, B j k *
      (matrixComplexMultisetDef_6 {j} M τ 0 e.1 * matrixComplexMultisetDef_6 {k} M τ 0 e'.1) = 0 := by
    intro e e'
    obtain ⟨hb, h_step_7584⟩ := hR a e e'
    have h := h_step_7584 τ hτ
    dsimp only at h
    obtain ⟨h1, h2⟩ := h
    simp only [matrixComplexDef] at h2
    set r := fun c => aeval (fun o : Option (aux_sym_10374 g M) => o.elim (auxDef_11426 M) (matrixComplexDef_138 M τ))
      (R a e e' c) with hr
    have aux_sym_3318 : ∀ c, aeval (fun o : Option (aux_sym_10374 g M) => o.elim (auxDef_11426 M) fun b =>
        κ * matrixComplexDef_138 M τ b) (R a e e' c) = κ ^ 3 * r c := by
      intro c
      rw [show (fun o : Option (aux_sym_10374 g M) => o.elim (auxDef_11426 M) fun b => κ * matrixComplexDef_138 M τ b) =
        fun v => κ ^ (v.elim 0 fun _ => 1) * v.elim (auxDef_11426 M) (matrixComplexDef_138 M τ) from
          funext fun o => by cases o <;> simp]
      exact aeval_eq_of_mvpoly_complex_lem_15 (hb c).2 κ _
    set S := fun c => ∑ j, ∑ k, B j k * matrixComplexMultisetDef_6 {j, k} M τ 0 c with hS
    have hp := h_step_16059 e e'
    simp only [aux_sym_3318] at hp
    have aux_sym_4200 : ∑ c, κ ^ 3 * r c * (μ * (κ * matrixComplexDef_138 M τ c) + S c) =
        κ ^ 3 * μ * κ * ∑ c, r c * matrixComplexDef_138 M τ c + κ ^ 3 * ∑ c, r c * S c := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hswap : ∑ c, r c * S c = ∑ j, ∑ k, B j k * ∑ c, r c * matrixComplexMultisetDef_6 {j, k} M τ 0 c := by
      simp only [hS, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
    have hsym : ∑ j, ∑ k, B j k * (matrixComplexMultisetDef_6 {k} M τ 0 e.1 * matrixComplexMultisetDef_6 {j} M τ 0 e'.1) =
        ∑ j, ∑ k, B j k * (matrixComplexMultisetDef_6 {j} M τ 0 e.1 * matrixComplexMultisetDef_6 {k} M τ 0 e'.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hB.apply j k]
    have aux_sym_6647 : κ ^ 3 * (2 ^ g * matrixComplexDef_138 M τ a ^ 2) * (2 * ∑ j, ∑ k, B j k *
        (matrixComplexMultisetDef_6 {j} M τ 0 e.1 * matrixComplexMultisetDef_6 {k} M τ 0 e'.1)) = 0 := by
      rw [← hp, aux_sym_4200, hswap, h1, mul_zero, zero_add]
      have h3 : ∑ j, ∑ k, B j k * ∑ c, r c * matrixComplexMultisetDef_6 {j, k} M τ 0 c =
          ∑ j, ∑ k, B j k * (2 ^ g * matrixComplexDef_138 M τ a ^ 2 *
            (matrixComplexMultisetDef_6 {j} M τ 0 e.1 * matrixComplexMultisetDef_6 {k} M τ 0 e'.1 +
              matrixComplexMultisetDef_6 {k} M τ 0 e.1 * matrixComplexMultisetDef_6 {j} M τ 0 e'.1)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [h2 j k]
      rw [h3]
      have hsplit : ∑ j, ∑ k, B j k * (2 ^ g * matrixComplexDef_138 M τ a ^ 2 *
          (matrixComplexMultisetDef_6 {j} M τ 0 e.1 * matrixComplexMultisetDef_6 {k} M τ 0 e'.1 +
            matrixComplexMultisetDef_6 {k} M τ 0 e.1 * matrixComplexMultisetDef_6 {j} M τ 0 e'.1)) =
          2 ^ g * matrixComplexDef_138 M τ a ^ 2 *
            ((∑ j, ∑ k, B j k * (matrixComplexMultisetDef_6 {j} M τ 0 e.1 * matrixComplexMultisetDef_6 {k} M τ 0 e'.1)) +
              ∑ j, ∑ k, B j k * (matrixComplexMultisetDef_6 {k} M τ 0 e.1 * matrixComplexMultisetDef_6 {j} M τ 0 e'.1)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hsym]
      ring
    have aux_sym_8036 : κ ^ 3 * (2 ^ g * matrixComplexDef_138 M τ a ^ 2) * 2 ≠ 0 := by
      have : (2 : ℂ) ≠ 0 := two_ne_zero
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ h_step_2607))) this
    rw [← mul_assoc] at aux_sym_6647
    exact (mul_eq_zero.mp aux_sym_6647).resolve_left aux_sym_8036
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => matrixComplexMultisetDef_6 {j} M τ 0 (E₀ i).1 with hA
  have aux_sym_6395 : IsUnit A.det := isUnit_iff_ne_zero.mpr h_step_35869
  have h_step_39506 : A * B * Aᵀ = 0 := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← hQ (E₀ i) (E₀ i')]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hA, Matrix.of_apply]
    ring
  have h_step_51243 : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  calc B = A⁻¹ * (A * B * Aᵀ) * Aᵀ⁻¹ := by
        rw [Matrix.mul_assoc A, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A aux_sym_6395, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv Aᵀ h_step_51243, Matrix.mul_one]
    _ = 0 := by rw [h_step_39506, Matrix.mul_zero, Matrix.zero_mul]

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2675
