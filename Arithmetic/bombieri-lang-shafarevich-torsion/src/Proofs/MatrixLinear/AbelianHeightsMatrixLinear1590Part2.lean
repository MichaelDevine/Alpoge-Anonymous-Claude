module
public import Proofs.TorusFourier.AbelianHeightsTorus2
public import Proofs.MatrixLinear.AbelianHeightsSumMatrix6

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private def matrixLinearDef_1590 {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma core_arithmetic_eq_lem_22706 (u v : Fin g → ℤ) : matrixDef_858 (u + v) = matrixDef_858 u + matrixDef_858 v := by
  ext j; simp [matrixDef_858]

private lemma matrix_linear_eq_lem_932 (u v : Fin g → ℤ) : matrixDef_858 (u - v) = matrixDef_858 u - matrixDef_858 v := by
  ext j; simp [matrixDef_858]

private lemma matrix_linear_eq_lem_2796 (m : ℤ) (u : Fin g → ℤ) :
    matrixDef_858 (m • u) = (m : ℂ) • matrixDef_858 u := by
  ext j; simp [matrixDef_858]

private lemma matrix_linear_eq_zero_lem_1004 (u : Fin g → ℤ) : matrixDef_858 (-u) = -matrixDef_858 u := by
  ext j; simp [matrixDef_858]

private lemma matrix_linear_eq_zero_lem_1202 : matrixDef_858 (0 : Fin g → ℤ) = 0 := by
  ext j; simp [matrixDef_858]

private lemma matrix_linear_eq_lem_4762 (u v : Fin g → ℤ) :
    matrixDef_858 u ⬝ᵥ matrixDef_858 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [matrixDef_858, dotProduct]

private lemma core_arithmetic_eq_lem_958 {M : ℕ} (a : Fin g → Fin M) :
    matrixDef_872 M a = (M : ℂ)⁻¹ • matrixDef_858 (matrixLinearDef_1590 a) := by
  ext j; simp [matrixDef_872, matrixDef_858, matrixLinearDef_1590, div_eq_inv_mul]

private lemma matrix_linear_eq_lem_1414 {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) :
    matrixDef_872 M a ⬝ᵥ matrixDef_858 (u + (M : ℤ) • m) =
      matrixDef_872 M a ⬝ᵥ matrixDef_858 u + ((matrixLinearDef_1590 a ⬝ᵥ m : ℤ) : ℂ) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [core_arithmetic_eq_lem_22706, matrix_linear_eq_lem_2796, dotProduct_add, dotProduct_smul]
  congr 1
  rw [core_arithmetic_eq_lem_958, smul_dotProduct, matrix_linear_eq_lem_4762]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma matrix_eq_lem_2032 (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma matrix_linear_dvd_of_sum_lem {M : ℕ} [NeZero M] (t : ℤ) :
    ∑ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) =
      if (M : ℤ) ∣ t then (M : ℂ) else 0 := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set ζ : ℂ := exp (2 * Real.pi * I * t / M) with hζ
  have h_abs_hyp_36 : ∀ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) = ζ ^ (k : ℕ) := by
    intro k
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [h_abs_hyp_36]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  split_ifs with hdvd
  · obtain ⟨s, hs⟩ := hdvd
    have h1 : ζ = 1 := by
      rw [hζ, show (2 * Real.pi * I * t / M : ℂ) = s * (2 * Real.pi * I) by
        rw [hs, div_eq_iff hM]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I s
    simp [h1]
  · have coeff_ne_zero_of_val_lem : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdvd
      refine ⟨n, ?_⟩
      have h2 : (2 * Real.pi * I) * (t : ℂ) = (2 * Real.pi * I) * ((M : ℂ) * n) := by
        rw [div_eq_iff hM] at hn
        rw [hn]
        ring
      exact_mod_cast mul_left_cancel₀ hpi h2
    have h_step_hyp_55724 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨t, by field_simp⟩
    rw [geom_sum_eq coeff_ne_zero_of_val_lem, h_step_hyp_55724, sub_self, zero_div]

private lemma matrix_linear_dvd_of_sum_lem_6 {M : ℕ} [NeZero M] (t : Fin g → ℤ) :
    ∑ a : Fin g → Fin M, exp (2 * Real.pi * I * (matrixDef_872 M a ⬝ᵥ matrixDef_858 t)) =
      if ∀ j, (M : ℤ) ∣ t j then (M : ℂ) ^ g else 0 := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ a : Fin g → Fin M, exp (2 * Real.pi * I * (matrixDef_872 M a ⬝ᵥ matrixDef_858 t)) =
      ∏ j, exp (2 * Real.pi * I * (((a j : ℕ) : ℂ) / M * t j)) := by
    intro a
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    rfl
  simp_rw [mvpoly_poly_tot_deg_le_lem_206]
  rw [← Fintype.prod_sum (fun j (k : Fin M) => exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t j)))]
  simp_rw [matrix_linear_dvd_of_sum_lem]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma matrix_linear_iff_lem_512 {M : ℕ} [NeZero M] (q : Fin g → Fin M) :
    (∀ j, (M : ℤ) ∣ matrixLinearDef_1590 q j) ↔ q = 0 := by
  constructor
  · intro h
    funext j
    have hlt : |matrixLinearDef_1590 q j| < M := by
      rw [abs_of_nonneg (by simp [matrixLinearDef_1590])]
      simp [matrixLinearDef_1590]
    have h0 := Int.eq_zero_of_abs_lt_dvd (h j) hlt
    apply Fin.ext
    simp only [matrixLinearDef_1590] at h0
    simp only [Pi.zero_apply, Fin.val_zero]
    exact_mod_cast h0
  · rintro rfl j
    simp [matrixLinearDef_1590]

private lemma matrix_linear_eq_lem_10614 {M : ℕ} (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    matrixLinearDef_1590 (polynomialRingsDef_1170 M hM u) j = u j % (M : ℤ) := by
  simp only [matrixLinearDef_1590, polynomialRingsDef_1170]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))

private lemma matrix_linear_prop_of_sum_lem_4 {M : ℕ} [NeZero M] (φ : (Fin g → ℤ) → ℂ)
    (hφ : ∀ u m, φ (u + (M : ℤ) • m) = φ u) (t : Fin g → ℤ) :
    ∑ q : Fin g → Fin M, φ (matrixLinearDef_1590 q + t) = ∑ q : Fin g → Fin M, φ (matrixLinearDef_1590 q) := by
  have hM : 0 < M := NeZero.pos M
  have key : ∀ u, φ u = φ (matrixLinearDef_1590 (polynomialRingsDef_1170 M hM u)) := by
    intro u
    have hu : u = matrixLinearDef_1590 (polynomialRingsDef_1170 M hM u) + (M : ℤ) • (fun j => u j / (M : ℤ)) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, matrix_linear_eq_lem_10614]
      exact (Int.emod_add_mul_ediv (u j) M).symm
    conv_lhs => rw [hu]
    exact hφ _ _
  refine Fintype.sum_bijective (fun q => polynomialRingsDef_1170 M hM (matrixLinearDef_1590 q + t)) ?_ _ _
    (fun q => key _)
  refine (Finite.injective_iff_bijective).mp fun q q' h => ?_
  funext j
  have h1 := congrArg (fun r : Fin g → Fin M => matrixLinearDef_1590 r j) h
  simp only [matrix_linear_eq_lem_10614, Pi.add_apply] at h1
  have h2 : matrixLinearDef_1590 q j % (M : ℤ) = matrixLinearDef_1590 q' j % (M : ℤ) :=
    Int.ModEq.add_right_cancel' (t j) h1
  have hq : ∀ r : Fin g → Fin M, 0 ≤ matrixLinearDef_1590 r j ∧ matrixLinearDef_1590 r j < M := fun r => by
    simp [matrixLinearDef_1590]
  rw [Int.emod_eq_of_lt (hq q).1 (hq q).2, Int.emod_eq_of_lt (hq q').1 (hq q').2] at h2
  apply Fin.ext
  simp only [matrixLinearDef_1590] at h2
  exact_mod_cast h2


private def matrixDef_286 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (q p : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (matrixDef_858 p ⬝ᵥ τ *ᵥ matrixDef_858 p) + 2 * Real.pi * I * M * (matrixDef_858 p ⬝ᵥ z)) *
    f (z + (M : ℂ)⁻¹ • (matrixDef_858 q + τ *ᵥ matrixDef_858 p))

private lemma matrix_linear_eq_of_matrix_lem_512 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ} (hf : IsDiffSubmoduleMatrixEqPred (M ^ 2) τ f) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    matrixDef_286 M τ f (q + (M : ℤ) • n) p z = matrixDef_286 M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold matrixDef_286
  have hz : z + (M : ℂ)⁻¹ • (matrixDef_858 (q + (M : ℤ) • n) + τ *ᵥ matrixDef_858 p) =
      (z + (M : ℂ)⁻¹ • (matrixDef_858 q + τ *ᵥ matrixDef_858 p)) + matrixDef_858 n := by
    rw [core_arithmetic_eq_lem_22706, matrix_linear_eq_lem_2796]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).1)]

private lemma matrix_linear_eq_of_matrix_lem_720 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) {f : (Fin g → ℂ) → ℂ} (hf : IsDiffSubmoduleMatrixEqPred (M ^ 2) τ f) (q p n : Fin g → ℤ)
    (z : Fin g → ℂ) :
    matrixDef_286 M τ f q (p + (M : ℤ) • n) z = matrixDef_286 M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold matrixDef_286
  have hz : z + (M : ℂ)⁻¹ • (matrixDef_858 q + τ *ᵥ matrixDef_858 (p + (M : ℤ) • n)) =
      (z + (M : ℂ)⁻¹ • (matrixDef_858 q + τ *ᵥ matrixDef_858 p)) + τ *ᵥ matrixDef_858 n := by
    rw [core_arithmetic_eq_lem_22706, matrix_linear_eq_lem_2796, mulVec_add, mulVec_smul]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).2), ← mul_assoc, ← Complex.exp_add]
  congr 1
  rw [← matrix_eq_lem_2032 _ ((M : ℤ) * (n ⬝ᵥ q))]
  congr 1
  have hs := matrix_linear_eq_of_matrix_lem_204 hτ (matrixDef_858 p) (matrixDef_858 n)
  rw [core_arithmetic_eq_lem_22706, matrix_linear_eq_lem_2796]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, Int.cast_natCast, Int.cast_mul,
    ← matrix_linear_eq_lem_4762, Nat.cast_pow]
  rw [hs]
  field_simp
  ring

private lemma matrix_linear_eq_of_matrix_lem_46 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (q p q₀ : Fin g → ℤ) (z : Fin g → ℂ) :
    matrixDef_286 M τ f q p (z + (M : ℂ)⁻¹ • matrixDef_858 q₀) = matrixDef_286 M τ f (q + q₀) p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold matrixDef_286
  have hz : z + (M : ℂ)⁻¹ • matrixDef_858 q₀ + (M : ℂ)⁻¹ • (matrixDef_858 q + τ *ᵥ matrixDef_858 p) =
      z + (M : ℂ)⁻¹ • (matrixDef_858 (q + q₀) + τ *ᵥ matrixDef_858 p) := by
    rw [core_arithmetic_eq_lem_22706]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz]
  congr 1
  rw [← matrix_eq_lem_2032 _ (-(p ⬝ᵥ q₀))]
  congr 1
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, matrix_linear_eq_lem_4762, Int.cast_neg]
  field_simp
  ring

private lemma matrix_linear_eq_of_matrix_lem_956 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (f : (Fin g → ℂ) → ℂ) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    matrixDef_286 M τ f q p (z + (M : ℂ)⁻¹ • (τ *ᵥ matrixDef_858 n)) =
      exp (-(Real.pi * I * (matrixDef_858 n ⬝ᵥ τ *ᵥ matrixDef_858 n) +
        2 * Real.pi * I * M * (matrixDef_858 n ⬝ᵥ z))) * matrixDef_286 M τ f q (p + n) z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold matrixDef_286
  have hz : z + (M : ℂ)⁻¹ • (τ *ᵥ matrixDef_858 n) + (M : ℂ)⁻¹ • (matrixDef_858 q + τ *ᵥ matrixDef_858 p) =
      z + (M : ℂ)⁻¹ • (matrixDef_858 q + τ *ᵥ matrixDef_858 (p + n)) := by
    rw [core_arithmetic_eq_lem_22706, mulVec_add]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hs := matrix_linear_eq_of_matrix_lem_204 hτ (matrixDef_858 p) (matrixDef_858 n)
  rw [core_arithmetic_eq_lem_22706]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, dotProduct_smul, smul_eq_mul]
  rw [hs]
  field_simp
  ring

private lemma diff_prop_of_matrix_lem_6 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (q p : Fin g → ℤ) :
    Differentiable ℂ (matrixDef_286 M τ f q p) := by
  have matrixLinearDef_1242 : Differentiable ℂ fun z : Fin g → ℂ => matrixDef_858 p ⬝ᵥ z := by
    unfold dotProduct; fun_prop
  unfold matrixDef_286
  exact (((matrixLinearDef_1242.const_mul _).const_add _).cexp).mul (hf.comp (differentiable_id.add_const _))

private def matrixLinearDef_1468 {M : ℕ} (a : Fin g → Fin M) (q : Fin g → ℤ) : ℂ :=
  exp (-(2 * Real.pi * I * (matrixDef_872 M a ⬝ᵥ matrixDef_858 q)))

private lemma matrix_linear_eq_lem_9688 {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) : matrixLinearDef_1468 a (u + (M : ℤ) • m) = matrixLinearDef_1468 a u := by
  unfold matrixLinearDef_1468
  rw [matrix_linear_eq_lem_1414, ← matrix_eq_lem_2032 _ (matrixLinearDef_1590 a ⬝ᵥ m)]
  congr 1
  ring

private lemma matrix_linear_eq_lem_3634 {M : ℕ} (a : Fin g → Fin M) (u n : Fin g → ℤ) :
    matrixLinearDef_1468 a (u - n) =
      exp (2 * Real.pi * I * (matrixDef_872 M a ⬝ᵥ matrixDef_858 n)) * matrixLinearDef_1468 a u := by
  unfold matrixLinearDef_1468
  rw [← Complex.exp_add, matrix_linear_eq_lem_932, dotProduct_sub]
  congr 1
  ring

private def matrixDef_470 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a b : Fin g → Fin M) (z : Fin g → ℂ) : ℂ :=
  ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
    matrixLinearDef_1468 a (matrixLinearDef_1590 q) * matrixLinearDef_1468 b (-matrixLinearDef_1590 p) *
      matrixDef_286 M τ f (matrixLinearDef_1590 q) (matrixLinearDef_1590 p) z

private lemma matrix_linear_eq_of_matrix_lem_588 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {f : (Fin g → ℂ) → ℂ} (hf : IsDiffSubmoduleMatrixEqPred (M ^ 2) τ f) (a b : Fin g → Fin M) :
    ∃ s : ℂ, ∀ z, matrixDef_470 M τ f a b z = s * matrixDef_362 M τ ((M : ℂ) • z) (a, b) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set H : (Fin g → ℂ) → ℂ := fun w => matrixDef_470 M τ f a b ((M : ℂ)⁻¹ • w) with hH
  have hdiff : Differentiable ℂ H := by
    have hS := fun q p => (diff_prop_of_matrix_lem_6 M τ hf.1 q p).comp
      (differentiable_id.const_smul ((M : ℂ)⁻¹))
    simp only [hH, matrixDef_470]
    refine Differentiable.fun_sum fun q _ => Differentiable.fun_sum fun p _ => ?_
    exact (hS _ _).const_mul _
  have h₁ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + matrixDef_858 n) =
      exp (2 * Real.pi * I * (matrixDef_872 M a ⬝ᵥ matrixDef_858 n)) * H w := by
    intro n w
    simp only [hH, matrixDef_470, smul_add, matrix_linear_eq_of_matrix_lem_46, Finset.mul_sum]
    have := matrix_linear_prop_of_sum_lem_4 (M := M) (fun u => ∑ p : Fin g → Fin M,
      matrixLinearDef_1468 a (u - n) * matrixLinearDef_1468 b (-matrixLinearDef_1590 p) *
        matrixDef_286 M τ f u (matrixLinearDef_1590 p) ((M : ℂ)⁻¹ • w)) (fun u m => by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [matrix_linear_eq_of_matrix_lem_512 hf, add_sub_right_comm, matrix_linear_eq_lem_9688]) n
    simp only [add_sub_cancel_right] at this
    rw [this]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [matrix_linear_eq_lem_3634]
    ring
  have h₂ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + τ *ᵥ matrixDef_858 n) =
      exp (-(Real.pi * I * (matrixDef_858 n ⬝ᵥ τ *ᵥ matrixDef_858 n)) -
        2 * Real.pi * I * (matrixDef_858 n ⬝ᵥ (w + matrixDef_872 M b))) * H w := by
    intro n w
    simp only [hH, matrixDef_470, smul_add, matrix_linear_eq_of_matrix_lem_956 hτ.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := matrix_linear_prop_of_sum_lem_4 (M := M) (fun u =>
      matrixLinearDef_1468 a (matrixLinearDef_1590 q) * matrixLinearDef_1468 b (-(u - n)) *
        matrixDef_286 M τ f (matrixLinearDef_1590 q) u ((M : ℂ)⁻¹ • w)) (fun u m => by
          rw [matrix_linear_eq_of_matrix_lem_720 hτ.1 hf, add_sub_right_comm, neg_add, ← smul_neg,
            matrix_linear_eq_lem_9688]) n
    simp only [add_sub_cancel_right] at this
    have matrix_linear_eq_lem_5150 : exp (-(Real.pi * I * (matrixDef_858 n ⬝ᵥ τ *ᵥ matrixDef_858 n)) -
        2 * Real.pi * I * (matrixDef_858 n ⬝ᵥ (w + matrixDef_872 M b))) =
        exp (-(Real.pi * I * (matrixDef_858 n ⬝ᵥ τ *ᵥ matrixDef_858 n) +
          2 * Real.pi * I * M * (matrixDef_858 n ⬝ᵥ (M : ℂ)⁻¹ • w))) *
        exp (2 * Real.pi * I * (matrixDef_872 M b ⬝ᵥ matrixDef_858 (-n))) := by
      rw [← Complex.exp_add]
      congr 1
      rw [matrix_linear_eq_zero_lem_1004, dotProduct_neg, dotProduct_add, dotProduct_smul, dotProduct_comm
        (matrixDef_872 M b)]
      simp only [smul_eq_mul]
      field_simp
      ring
    set E := exp (-(Real.pi * I * (matrixDef_858 n ⬝ᵥ τ *ᵥ matrixDef_858 n) +
      2 * Real.pi * I * M * (matrixDef_858 n ⬝ᵥ (M : ℂ)⁻¹ • w))) with hE
    calc _ = E * ∑ p : Fin g → Fin M, matrixLinearDef_1468 a (matrixLinearDef_1590 q) *
          matrixLinearDef_1468 b (-matrixLinearDef_1590 p) *
            matrixDef_286 M τ f (matrixLinearDef_1590 q) (matrixLinearDef_1590 p + n) ((M : ℂ)⁻¹ • w) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ = _ := by
          rw [this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [show -(matrixLinearDef_1590 p - n) = -matrixLinearDef_1590 p - -n by abel, matrix_linear_eq_lem_3634]
          rw [matrix_linear_eq_lem_5150]
          ring
  obtain ⟨s, hs⟩ := matrix_linear_eq_of_diff_matrix_lem torus_fourier_eq_lem_40 hτ (matrixDef_872 M a)
    (matrixDef_872 M b) hdiff h₁ h₂
  refine ⟨s, fun z => ?_⟩
  have hz := hs ((M : ℂ) • z)
  simp only [hH, smul_smul, inv_mul_cancel₀ hM, one_smul] at hz
  rw [hz, matrix_linear_eq_of_matrix_lem_1186]


private lemma matrix_linear_eq_of_matrix_sum_lem_6 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M, matrixDef_470 M τ f a b z =
      (M : ℂ) ^ g * (M : ℂ) ^ g * f z := by
  have hχ : ∀ q : Fin g → Fin M, ∑ a : Fin g → Fin M, matrixLinearDef_1468 a (matrixLinearDef_1590 q) =
      if q = 0 then (M : ℂ) ^ g else 0 := by
    intro q
    have h : ∀ a : Fin g → Fin M, matrixLinearDef_1468 a (matrixLinearDef_1590 q) =
        exp (2 * Real.pi * I * (matrixDef_872 M a ⬝ᵥ matrixDef_858 (-matrixLinearDef_1590 q))) := by
      intro a
      unfold matrixLinearDef_1468
      rw [matrix_linear_eq_zero_lem_1004, dotProduct_neg, mul_neg]
    simp_rw [h, matrix_linear_dvd_of_sum_lem_6]
    simp only [Pi.neg_apply, Int.dvd_neg, matrix_linear_iff_lem_512]
  have hψ : ∀ p : Fin g → Fin M, ∑ b : Fin g → Fin M, matrixLinearDef_1468 b (-matrixLinearDef_1590 p) =
      if p = 0 then (M : ℂ) ^ g else 0 := by
    intro p
    have h : ∀ b : Fin g → Fin M, matrixLinearDef_1468 b (-matrixLinearDef_1590 p) =
        exp (2 * Real.pi * I * (matrixDef_872 M b ⬝ᵥ matrixDef_858 (matrixLinearDef_1590 p))) := by
      intro b
      unfold matrixLinearDef_1468
      rw [matrix_linear_eq_zero_lem_1004, dotProduct_neg, mul_neg, neg_neg]
    simp_rw [h, matrix_linear_dvd_of_sum_lem_6, matrix_linear_iff_lem_512]
  have h0 : matrixDef_286 M τ f (matrixLinearDef_1590 (0 : Fin g → Fin M)) (matrixLinearDef_1590 (0 : Fin g → Fin M)) z =
      f z := by
    have hr : matrixLinearDef_1590 (0 : Fin g → Fin M) = 0 := by
      funext j
      simp [matrixLinearDef_1590]
    simp [matrixDef_286, hr, matrix_linear_eq_zero_lem_1202]
  calc _ = ∑ a : Fin g → Fin M, ∑ q : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          matrixLinearDef_1468 a (matrixLinearDef_1590 q) * matrixLinearDef_1468 b (-matrixLinearDef_1590 p) *
          matrixDef_286 M τ f (matrixLinearDef_1590 q) (matrixLinearDef_1590 p) z :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          matrixLinearDef_1468 a (matrixLinearDef_1590 q) * matrixLinearDef_1468 b (-matrixLinearDef_1590 p) *
          matrixDef_286 M τ f (matrixLinearDef_1590 q) (matrixLinearDef_1590 p) z := Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ p : Fin g → Fin M,
        ∑ b : Fin g → Fin M,
          matrixLinearDef_1468 a (matrixLinearDef_1590 q) * matrixLinearDef_1468 b (-matrixLinearDef_1590 p) *
          matrixDef_286 M τ f (matrixLinearDef_1590 q) (matrixLinearDef_1590 p) z :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
        (∑ a : Fin g → Fin M, matrixLinearDef_1468 a (matrixLinearDef_1590 q)) *
          (∑ b : Fin g → Fin M, matrixLinearDef_1468 b (-matrixLinearDef_1590 p)) *
            matrixDef_286 M τ f (matrixLinearDef_1590 q) (matrixLinearDef_1590 p) z := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        simp only [hχ, hψ]
        rw [Fintype.sum_eq_single 0 fun q hq => by simp [hq]]
        rw [Fintype.sum_eq_single 0 fun p hp => by simp [hp]]
        simp only [↓reduceIte, h0]

theorem submodule_mem_of_matrix_lem_8 {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {f : (Fin g → ℂ) → ℂ}
    (hf : IsDiffSubmoduleMatrixEqPred (M ^ 2) τ f) :
    f ∈ Submodule.span ℂ
      (Set.range fun c : CoreArithmeticNs3768 g M => fun z => matrixDef_362 M τ ((M : ℂ) • z) c) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  have deriv_coeff_nat_deg_le_lem_6 : (M : ℂ) ^ g * (M : ℂ) ^ g ≠ 0 := mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hM)
  choose s hs using matrix_linear_eq_of_matrix_lem_588 hτ hf
  have hf' : f = ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
      (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * s a b) •
        fun z => matrixDef_362 M τ ((M : ℂ) • z) (a, b) := by
    funext z
    have h := matrix_linear_eq_of_matrix_sum_lem_6 (M := M) τ f z
    simp only [hs] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc f z = (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ((M : ℂ) ^ g * (M : ℂ) ^ g)) * f z := by
          rw [inv_mul_cancel₀ deriv_coeff_nat_deg_le_lem_6, one_mul]
      _ = ((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
          s a b * matrixDef_362 M τ ((M : ℂ) • z) (a, b) := by rw [mul_assoc, ← h]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [hf']
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)


end Arithmetic2.AbelianHeights
