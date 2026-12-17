module
public import Proofs.Measure.MeasurableMeasureIntegrable3
public import Proofs.Matrix.MatrixSubmoduleComplex

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private def auxDef_13957 {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma aux_eq_lem_14636 (u v : Fin g → ℤ) : complexDef_594 (u + v) = complexDef_594 u + complexDef_594 v := by
  ext j; simp [complexDef_594]

private lemma aux_eq_lem_1150 (u v : Fin g → ℤ) : complexDef_594 (u - v) = complexDef_594 u - complexDef_594 v := by
  ext j; simp [complexDef_594]

private lemma complex_eq_lem_160 (m : ℤ) (u : Fin g → ℤ) :
    complexDef_594 (m • u) = (m : ℂ) • complexDef_594 u := by
  ext j; simp [complexDef_594]

private lemma aux_eq_lem_9851 (u : Fin g → ℤ) : complexDef_594 (-u) = -complexDef_594 u := by
  ext j; simp [complexDef_594]

private lemma aux_eq_zero_lem_1535 : complexDef_594 (0 : Fin g → ℤ) = 0 := by
  ext j; simp [complexDef_594]

private lemma complex_eq_lem_276 (u v : Fin g → ℤ) :
    complexDef_594 u ⬝ᵥ complexDef_594 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [complexDef_594, dotProduct]

private lemma complex_eq_lem_33 {M : ℕ} (a : Fin g → Fin M) :
    complexDef_611 M a = (M : ℂ)⁻¹ • complexDef_594 (auxDef_13957 a) := by
  ext j; simp [complexDef_611, complexDef_594, auxDef_13957, div_eq_inv_mul]

private lemma complex_lem_34 {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) :
    complexDef_611 M a ⬝ᵥ complexDef_594 (u + (M : ℤ) • m) =
      complexDef_611 M a ⬝ᵥ complexDef_594 u + ((auxDef_13957 a ⬝ᵥ m : ℤ) : ℂ) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [aux_eq_lem_14636, complex_eq_lem_160, dotProduct_add, dotProduct_smul]
  congr 1
  rw [complex_eq_lem_33, smul_dotProduct, complex_eq_lem_276]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma exp_eq_of_complex_lem_9 (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma complex_exp_lem_4 {M : ℕ} [NeZero M] (t : ℤ) :
    ∑ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) =
      if (M : ℤ) ∣ t then (M : ℂ) else 0 := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set ζ : ℂ := exp (2 * Real.pi * I * t / M) with hζ
  have h_step_12338 : ∀ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) = ζ ^ (k : ℕ) := by
    intro k
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [h_step_12338]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  split_ifs with hdvd
  · obtain ⟨s, hs⟩ := hdvd
    have h1 : ζ = 1 := by
      rw [hζ, show (2 * Real.pi * I * t / M : ℂ) = s * (2 * Real.pi * I) by
        rw [hs, div_eq_iff hM]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I s
    simp [h1]
  · have aux_sym_8036 : ζ ≠ 1 := by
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
    have h_step_49347 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨t, by field_simp⟩
    rw [geom_sum_eq aux_sym_8036, h_step_49347, sub_self, zero_div]

private lemma complex_exp_lem_34 {M : ℕ} [NeZero M] (t : Fin g → ℤ) :
    ∑ a : Fin g → Fin M, exp (2 * Real.pi * I * (complexDef_611 M a ⬝ᵥ complexDef_594 t)) =
      if ∀ j, (M : ℤ) ∣ t j then (M : ℂ) ^ g else 0 := by
  have aux_sym_8200 : ∀ a : Fin g → Fin M, exp (2 * Real.pi * I * (complexDef_611 M a ⬝ᵥ complexDef_594 t)) =
      ∏ j, exp (2 * Real.pi * I * (((a j : ℕ) : ℂ) / M * t j)) := by
    intro a
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    rfl
  simp_rw [aux_sym_8200]
  rw [← Fintype.prod_sum (fun j (k : Fin M) => exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t j)))]
  simp_rw [complex_exp_lem_4]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma aux_iff_lem_866 {M : ℕ} [NeZero M] (q : Fin g → Fin M) :
    (∀ j, (M : ℤ) ∣ auxDef_13957 q j) ↔ q = 0 := by
  constructor
  · intro h
    funext j
    have hlt : |auxDef_13957 q j| < M := by
      rw [abs_of_nonneg (by simp [auxDef_13957])]
      simp [auxDef_13957]
    have h0 := Int.eq_zero_of_abs_lt_dvd (h j) hlt
    apply Fin.ext
    simp only [auxDef_13957] at h0
    simp only [Pi.zero_apply, Fin.val_zero]
    exact_mod_cast h0
  · rintro rfl j
    simp [auxDef_13957]

private lemma aux_eq_lem_12460 {M : ℕ} (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    auxDef_13957 (aux_decl_974 M hM u) j = u j % (M : ℤ) := by
  simp only [auxDef_13957, aux_decl_974]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))

private lemma sum_eq_of_complex_lem_5 {M : ℕ} [NeZero M] (φ : (Fin g → ℤ) → ℂ)
    (hφ : ∀ u m, φ (u + (M : ℤ) • m) = φ u) (t : Fin g → ℤ) :
    ∑ q : Fin g → Fin M, φ (auxDef_13957 q + t) = ∑ q : Fin g → Fin M, φ (auxDef_13957 q) := by
  have hM : 0 < M := NeZero.pos M
  have key : ∀ u, φ u = φ (auxDef_13957 (aux_decl_974 M hM u)) := by
    intro u
    have hu : u = auxDef_13957 (aux_decl_974 M hM u) + (M : ℤ) • (fun j => u j / (M : ℤ)) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_eq_lem_12460]
      exact (Int.emod_add_mul_ediv (u j) M).symm
    conv_lhs => rw [hu]
    exact hφ _ _
  refine Fintype.sum_bijective (fun q => aux_decl_974 M hM (auxDef_13957 q + t)) ?_ _ _
    (fun q => key _)
  refine (Finite.injective_iff_bijective).mp fun q q' h => ?_
  funext j
  have h1 := congrArg (fun r : Fin g → Fin M => auxDef_13957 r j) h
  simp only [aux_eq_lem_12460, Pi.add_apply] at h1
  have h2 : auxDef_13957 q j % (M : ℤ) = auxDef_13957 q' j % (M : ℤ) :=
    Int.ModEq.add_right_cancel' (t j) h1
  have hq : ∀ r : Fin g → Fin M, 0 ≤ auxDef_13957 r j ∧ auxDef_13957 r j < M := fun r => by
    simp [auxDef_13957]
  rw [Int.emod_eq_of_lt (hq q).1 (hq q).2, Int.emod_eq_of_lt (hq q').1 (hq q').2] at h2
  apply Fin.ext
  simp only [auxDef_13957] at h2
  exact_mod_cast h2


private def matrixComplexExpDef_6 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (q p : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (complexDef_594 p ⬝ᵥ τ *ᵥ complexDef_594 p) + 2 * Real.pi * I * M * (complexDef_594 p ⬝ᵥ z)) *
    f (z + (M : ℂ)⁻¹ • (complexDef_594 q + τ *ᵥ complexDef_594 p))

private lemma eq_of_matrix_complex_lem_113 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ} (hf : matrixComplexDerivDef_6 (M ^ 2) τ f) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    matrixComplexExpDef_6 M τ f (q + (M : ℤ) • n) p z = matrixComplexExpDef_6 M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold matrixComplexExpDef_6
  have hz : z + (M : ℂ)⁻¹ • (complexDef_594 (q + (M : ℤ) • n) + τ *ᵥ complexDef_594 p) =
      (z + (M : ℂ)⁻¹ • (complexDef_594 q + τ *ᵥ complexDef_594 p)) + complexDef_594 n := by
    rw [aux_eq_lem_14636, complex_eq_lem_160]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).1)]

private lemma eq_of_matrix_complex_lem_157 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) {f : (Fin g → ℂ) → ℂ} (hf : matrixComplexDerivDef_6 (M ^ 2) τ f) (q p n : Fin g → ℤ)
    (z : Fin g → ℂ) :
    matrixComplexExpDef_6 M τ f q (p + (M : ℤ) • n) z = matrixComplexExpDef_6 M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold matrixComplexExpDef_6
  have hz : z + (M : ℂ)⁻¹ • (complexDef_594 q + τ *ᵥ complexDef_594 (p + (M : ℤ) • n)) =
      (z + (M : ℂ)⁻¹ • (complexDef_594 q + τ *ᵥ complexDef_594 p)) + τ *ᵥ complexDef_594 n := by
    rw [aux_eq_lem_14636, complex_eq_lem_160, mulVec_add, mulVec_smul]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).2), ← mul_assoc, ← Complex.exp_add]
  congr 1
  rw [← exp_eq_of_complex_lem_9 _ ((M : ℤ) * (n ⬝ᵥ q))]
  congr 1
  have hs := eq_of_complex_lem_152 hτ (complexDef_594 p) (complexDef_594 n)
  rw [aux_eq_lem_14636, complex_eq_lem_160]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, Int.cast_natCast, Int.cast_mul,
    ← complex_eq_lem_276, Nat.cast_pow]
  rw [hs]
  field_simp
  ring

private lemma complex_eq_of_matrix_lem_4 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (q p q₀ : Fin g → ℤ) (z : Fin g → ℂ) :
    matrixComplexExpDef_6 M τ f q p (z + (M : ℂ)⁻¹ • complexDef_594 q₀) = matrixComplexExpDef_6 M τ f (q + q₀) p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold matrixComplexExpDef_6
  have hz : z + (M : ℂ)⁻¹ • complexDef_594 q₀ + (M : ℂ)⁻¹ • (complexDef_594 q + τ *ᵥ complexDef_594 p) =
      z + (M : ℂ)⁻¹ • (complexDef_594 (q + q₀) + τ *ᵥ complexDef_594 p) := by
    rw [aux_eq_lem_14636]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz]
  congr 1
  rw [← exp_eq_of_complex_lem_9 _ (-(p ⬝ᵥ q₀))]
  congr 1
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, complex_eq_lem_276, Int.cast_neg]
  field_simp
  ring

private lemma complex_exp_of_matrix_lem_24 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (f : (Fin g → ℂ) → ℂ) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    matrixComplexExpDef_6 M τ f q p (z + (M : ℂ)⁻¹ • (τ *ᵥ complexDef_594 n)) =
      exp (-(Real.pi * I * (complexDef_594 n ⬝ᵥ τ *ᵥ complexDef_594 n) +
        2 * Real.pi * I * M * (complexDef_594 n ⬝ᵥ z))) * matrixComplexExpDef_6 M τ f q (p + n) z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold matrixComplexExpDef_6
  have hz : z + (M : ℂ)⁻¹ • (τ *ᵥ complexDef_594 n) + (M : ℂ)⁻¹ • (complexDef_594 q + τ *ᵥ complexDef_594 p) =
      z + (M : ℂ)⁻¹ • (complexDef_594 q + τ *ᵥ complexDef_594 (p + n)) := by
    rw [aux_eq_lem_14636, mulVec_add]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hs := eq_of_complex_lem_152 hτ (complexDef_594 p) (complexDef_594 n)
  rw [aux_eq_lem_14636]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, dotProduct_smul, smul_eq_mul]
  rw [hs]
  field_simp
  ring

private lemma complex_deriv_of_matrix_lem_42 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (q p : Fin g → ℤ) :
    Differentiable ℂ (matrixComplexExpDef_6 M τ f q p) := by
  have aux_sym_8385 : Differentiable ℂ fun z : Fin g → ℂ => complexDef_594 p ⬝ᵥ z := by
    unfold dotProduct; fun_prop
  unfold matrixComplexExpDef_6
  exact (((aux_sym_8385.const_mul _).const_add _).cexp).mul (hf.comp (differentiable_id.add_const _))

private def complexExpDef_22 {M : ℕ} (a : Fin g → Fin M) (q : Fin g → ℤ) : ℂ :=
  exp (-(2 * Real.pi * I * (complexDef_611 M a ⬝ᵥ complexDef_594 q)))

private lemma aux_eq_lem_11404 {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) : complexExpDef_22 a (u + (M : ℤ) • m) = complexExpDef_22 a u := by
  unfold complexExpDef_22
  rw [complex_lem_34, ← exp_eq_of_complex_lem_9 _ (auxDef_13957 a ⬝ᵥ m)]
  congr 1
  ring

private lemma exp_lem_18 {M : ℕ} (a : Fin g → Fin M) (u n : Fin g → ℤ) :
    complexExpDef_22 a (u - n) =
      exp (2 * Real.pi * I * (complexDef_611 M a ⬝ᵥ complexDef_594 n)) * complexExpDef_22 a u := by
  unfold complexExpDef_22
  rw [← Complex.exp_add, aux_eq_lem_1150, dotProduct_sub]
  congr 1
  ring

private def auxDef_6382 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a b : Fin g → Fin M) (z : Fin g → ℂ) : ℂ :=
  ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
    complexExpDef_22 a (auxDef_13957 q) * complexExpDef_22 b (-auxDef_13957 p) *
      matrixComplexExpDef_6 M τ f (auxDef_13957 q) (auxDef_13957 p) z

private lemma complex_eq_of_matrix_lem_43 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    {f : (Fin g → ℂ) → ℂ} (hf : matrixComplexDerivDef_6 (M ^ 2) τ f) (a b : Fin g → Fin M) :
    ∃ s : ℂ, ∀ z, auxDef_6382 M τ f a b z = s * aux_sym_3667 M τ ((M : ℂ) • z) (a, b) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set H : (Fin g → ℂ) → ℂ := fun w => auxDef_6382 M τ f a b ((M : ℂ)⁻¹ • w) with hH
  have hdiff : Differentiable ℂ H := by
    have hS := fun q p => (complex_deriv_of_matrix_lem_42 M τ hf.1 q p).comp
      (differentiable_id.const_smul ((M : ℂ)⁻¹))
    simp only [hH, auxDef_6382]
    refine Differentiable.fun_sum fun q _ => Differentiable.fun_sum fun p _ => ?_
    exact (hS _ _).const_mul _
  have h₁ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + complexDef_594 n) =
      exp (2 * Real.pi * I * (complexDef_611 M a ⬝ᵥ complexDef_594 n)) * H w := by
    intro n w
    simp only [hH, auxDef_6382, smul_add, complex_eq_of_matrix_lem_4, Finset.mul_sum]
    have := sum_eq_of_complex_lem_5 (M := M) (fun u => ∑ p : Fin g → Fin M,
      complexExpDef_22 a (u - n) * complexExpDef_22 b (-auxDef_13957 p) *
        matrixComplexExpDef_6 M τ f u (auxDef_13957 p) ((M : ℂ)⁻¹ • w)) (fun u m => by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [eq_of_matrix_complex_lem_113 hf, add_sub_right_comm, aux_eq_lem_11404]) n
    simp only [add_sub_cancel_right] at this
    rw [this]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [exp_lem_18]
    ring
  have h₂ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + τ *ᵥ complexDef_594 n) =
      exp (-(Real.pi * I * (complexDef_594 n ⬝ᵥ τ *ᵥ complexDef_594 n)) -
        2 * Real.pi * I * (complexDef_594 n ⬝ᵥ (w + complexDef_611 M b))) * H w := by
    intro n w
    simp only [hH, auxDef_6382, smul_add, complex_exp_of_matrix_lem_24 hτ.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := sum_eq_of_complex_lem_5 (M := M) (fun u =>
      complexExpDef_22 a (auxDef_13957 q) * complexExpDef_22 b (-(u - n)) *
        matrixComplexExpDef_6 M τ f (auxDef_13957 q) u ((M : ℂ)⁻¹ • w)) (fun u m => by
          rw [eq_of_matrix_complex_lem_157 hτ.1 hf, add_sub_right_comm, neg_add, ← smul_neg,
            aux_eq_lem_11404]) n
    simp only [add_sub_cancel_right] at this
    have aux_sym_4200 : exp (-(Real.pi * I * (complexDef_594 n ⬝ᵥ τ *ᵥ complexDef_594 n)) -
        2 * Real.pi * I * (complexDef_594 n ⬝ᵥ (w + complexDef_611 M b))) =
        exp (-(Real.pi * I * (complexDef_594 n ⬝ᵥ τ *ᵥ complexDef_594 n) +
          2 * Real.pi * I * M * (complexDef_594 n ⬝ᵥ (M : ℂ)⁻¹ • w))) *
        exp (2 * Real.pi * I * (complexDef_611 M b ⬝ᵥ complexDef_594 (-n))) := by
      rw [← Complex.exp_add]
      congr 1
      rw [aux_eq_lem_9851, dotProduct_neg, dotProduct_add, dotProduct_smul, dotProduct_comm
        (complexDef_611 M b)]
      simp only [smul_eq_mul]
      field_simp
      ring
    set E := exp (-(Real.pi * I * (complexDef_594 n ⬝ᵥ τ *ᵥ complexDef_594 n) +
      2 * Real.pi * I * M * (complexDef_594 n ⬝ᵥ (M : ℂ)⁻¹ • w))) with hE
    calc _ = E * ∑ p : Fin g → Fin M, complexExpDef_22 a (auxDef_13957 q) *
          complexExpDef_22 b (-auxDef_13957 p) *
            matrixComplexExpDef_6 M τ f (auxDef_13957 q) (auxDef_13957 p + n) ((M : ℂ)⁻¹ • w) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ = _ := by
          rw [this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [show -(auxDef_13957 p - n) = -auxDef_13957 p - -n by abel, exp_lem_18]
          rw [aux_sym_4200]
          ring
  obtain ⟨s, hs⟩ := complex_eq_of_matrix_deriv_lem_2 aux_lem_28445 hτ (complexDef_611 M a)
    (complexDef_611 M b) hdiff h₁ h₂
  refine ⟨s, fun z => ?_⟩
  have hz := hs ((M : ℂ) • z)
  simp only [hH, smul_smul, inv_mul_cancel₀ hM, one_smul] at hz
  rw [hz, eq_of_matrix_complex_lem_252]


private lemma complex_sum_of_matrix_lem_10 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M, auxDef_6382 M τ f a b z =
      (M : ℂ) ^ g * (M : ℂ) ^ g * f z := by
  have hχ : ∀ q : Fin g → Fin M, ∑ a : Fin g → Fin M, complexExpDef_22 a (auxDef_13957 q) =
      if q = 0 then (M : ℂ) ^ g else 0 := by
    intro q
    have h : ∀ a : Fin g → Fin M, complexExpDef_22 a (auxDef_13957 q) =
        exp (2 * Real.pi * I * (complexDef_611 M a ⬝ᵥ complexDef_594 (-auxDef_13957 q))) := by
      intro a
      unfold complexExpDef_22
      rw [aux_eq_lem_9851, dotProduct_neg, mul_neg]
    simp_rw [h, complex_exp_lem_34]
    simp only [Pi.neg_apply, Int.dvd_neg, aux_iff_lem_866]
  have hψ : ∀ p : Fin g → Fin M, ∑ b : Fin g → Fin M, complexExpDef_22 b (-auxDef_13957 p) =
      if p = 0 then (M : ℂ) ^ g else 0 := by
    intro p
    have h : ∀ b : Fin g → Fin M, complexExpDef_22 b (-auxDef_13957 p) =
        exp (2 * Real.pi * I * (complexDef_611 M b ⬝ᵥ complexDef_594 (auxDef_13957 p))) := by
      intro b
      unfold complexExpDef_22
      rw [aux_eq_lem_9851, dotProduct_neg, mul_neg, neg_neg]
    simp_rw [h, complex_exp_lem_34, aux_iff_lem_866]
  have h0 : matrixComplexExpDef_6 M τ f (auxDef_13957 (0 : Fin g → Fin M)) (auxDef_13957 (0 : Fin g → Fin M)) z =
      f z := by
    have hr : auxDef_13957 (0 : Fin g → Fin M) = 0 := by
      funext j
      simp [auxDef_13957]
    simp [matrixComplexExpDef_6, hr, aux_eq_zero_lem_1535]
  calc _ = ∑ a : Fin g → Fin M, ∑ q : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          complexExpDef_22 a (auxDef_13957 q) * complexExpDef_22 b (-auxDef_13957 p) *
          matrixComplexExpDef_6 M τ f (auxDef_13957 q) (auxDef_13957 p) z :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          complexExpDef_22 a (auxDef_13957 q) * complexExpDef_22 b (-auxDef_13957 p) *
          matrixComplexExpDef_6 M τ f (auxDef_13957 q) (auxDef_13957 p) z := Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ p : Fin g → Fin M,
        ∑ b : Fin g → Fin M,
          complexExpDef_22 a (auxDef_13957 q) * complexExpDef_22 b (-auxDef_13957 p) *
          matrixComplexExpDef_6 M τ f (auxDef_13957 q) (auxDef_13957 p) z :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
        (∑ a : Fin g → Fin M, complexExpDef_22 a (auxDef_13957 q)) *
          (∑ b : Fin g → Fin M, complexExpDef_22 b (-auxDef_13957 p)) *
            matrixComplexExpDef_6 M τ f (auxDef_13957 q) (auxDef_13957 p) z := by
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

theorem submodule_complex_mem_of_matrix_lem {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) {f : (Fin g → ℂ) → ℂ}
    (hf : matrixComplexDerivDef_6 (M ^ 2) τ f) :
    f ∈ Submodule.span ℂ
      (Set.range fun c : aux_sym_10374 g M => fun z => aux_sym_3667 M τ ((M : ℂ) • z) c) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  have aux_sym_5406 : (M : ℂ) ^ g * (M : ℂ) ^ g ≠ 0 := mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hM)
  choose s hs using complex_eq_of_matrix_lem_43 hτ hf
  have hf' : f = ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
      (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * s a b) •
        fun z => aux_sym_3667 M τ ((M : ℂ) • z) (a, b) := by
    funext z
    have h := complex_sum_of_matrix_lem_10 (M := M) τ f z
    simp only [hs] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc f z = (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ((M : ℂ) ^ g * (M : ℂ) ^ g)) * f z := by
          rw [inv_mul_cancel₀ aux_sym_5406, one_mul]
      _ = ((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
          s a b * aux_sym_3667 M τ ((M : ℂ) • z) (a, b) := by rw [mul_assoc, ← h]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [hf']
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)


end aux_sym_5167.aux_sym_6953
