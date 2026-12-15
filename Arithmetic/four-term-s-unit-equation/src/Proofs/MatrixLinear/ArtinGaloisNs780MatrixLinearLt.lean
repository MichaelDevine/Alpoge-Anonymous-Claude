import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticLtPart2

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
theorem matrix_linear_lt_lem_204 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c := by
  by_contra h'
  push_neg at h'
  have h2 := mul_le_mul' h' (le_refl c⁻¹)
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2
  exact absurd h (not_lt.2 h2)

theorem matrix_linear_lt_lem_458 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact matrix_linear_lt_lem_204 h hc

theorem matrix_linear_lt_lem_60 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra h'
  push_neg at h'
  exact absurd h (not_lt.2 (mul_le_mul' h' le_rfl))

theorem matrix_linear_ne_zero_lem_748 {a b c : Γ} (h : c * a < c * b) : a < b :=
  matrix_linear_lt_lem_60 (by rwa [mul_comm c a, mul_comm c b] at h)

theorem matrix_linear_le_lem_2446 {a b c : Γ} (h : c * a ≤ c * b) (hc : c ≠ 0) : a ≤ b := by
  rw [mul_comm c a, mul_comm c b] at h
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

theorem matrix_linear_lt_lem_70 {N y X : Γ} (hN : N ≠ 0) (n : ℕ) (h : N * (y / N ^ (n + 1)) < X) : y < X * N ^ n := by
  have e : N * (y / N ^ (n + 1)) = y / N ^ n := by
    first
    | (rw [pow_succ, mul_comm (N ^ n) N, mul_div_assoc', mul_div_mul_left y (N ^ n) hN])
    | field_simp
  rw [e] at h
  exact (div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero n hN))).1 h

theorem abs_eq_lem_1566 (M E N : Γ) : (M / N * (E / N ^ 2)) ^ 2 = (M * E) ^ 2 / N ^ 6 := by
  first
  | (rw [div_mul_div_comm, div_pow, ← pow_succ', ← pow_mul])
  | field_simp
theorem abs_eq_lem_498 (P E N : Γ) : P / N ^ 2 * (E / N ^ 2) = P * E / N ^ 4 := by
  first
  | (rw [div_mul_div_comm, ← pow_add])
  | field_simp
theorem abs_eq_lem_322 (m N : Γ) : (m / N ^ 3) ^ 2 = m ^ 2 / N ^ 6 := by
  first
  | (rw [div_pow, ← pow_mul])
  | field_simp
theorem abs_eq_lem_620 (X N : Γ) : N * N * (X * N ^ 4) = X * N ^ 6 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem abs_eq_lem_1178 (X N : Γ) : N ^ 7 * (X * N ^ 6) = X * N ^ 13 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem abs_eq_lem_1326 (M E : Γ) : E * (M ^ 8 * M * E) = M ^ 7 * (M * E) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem abs_eq_lem_570 (P Q N : Γ) : P * (N ^ 8 * N * Q) = P * Q * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem abs_eq_lem_278 (X N : Γ) : X * N ^ 13 = X * N ^ 4 * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem matrix_linear_eq_zero_lem_316 (a : Fin 4 → F) (i j : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D a j i = -mvpoly_poly_coeff_ne_zero_lem D a i j := by
  simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem matrix_linear_eq_zero_lem_1666 (a : Fin 4 → F) (i : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D a i i = 0 := by
  simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem matrix_linear_eq_lem_9532 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * mvpoly_poly_coeff_ne_zero_lem D a i j = a j * mvpoly_poly_coeff_ne_zero_lem D a i k - a i * mvpoly_poly_coeff_ne_zero_lem D a j k := by
  simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem abs_lt_lem_408 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  first
  | (rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; norm_num <;> ring)
  | (rw [Derivation.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring)
  | (simp [Derivation.leibniz_pow]; ring)

theorem matrix_linear_eq_lem_9622 [CharZero F] (b : Fin 4 → F) (e : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 = b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 3 - b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 := by
  have hQ : 8 * b 0 ^ 7 * D (b 0) + 8 * b 3 ^ 7 * D (b 3) = 8 * b 1 ^ 7 * D (b 1) + 8 * b 2 ^ 7 * D (b 2) := by
    have h := congrArg D e
    rw [map_add, map_add, abs_lt_lem_408 D, abs_lt_lem_408 D, abs_lt_lem_408 D, abs_lt_lem_408 D] at h
    exact h
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_dvd_hyp_98
  simp only [mvpoly_poly_coeff_ne_zero_lem]
  linear_combination (-8 * D (b 3)) * e + b 3 * hQ

theorem matrix_det_eq_lem_244 (a c : Fin 4 → F) :
    mvpolyPolyMvpolyDef D a c 0 = Matrix.det !![a 1, D (a 1), c 1; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold mvpolyPolyMvpolyDef; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem matrix_det_eq_lem_204 (a c : Fin 4 → F) :
    mvpolyPolyMvpolyDef D a c 2 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 3, D (a 3), c 3] := by
  unfold mvpolyPolyMvpolyDef; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem matrix_det_eq_lem_200 (a c : Fin 4 → F) :
    mvpolyPolyMvpolyDef D a c 3 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 2, D (a 2), c 2] := by
  unfold mvpolyPolyMvpolyDef; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matrix_linear_eq_lem_13248 (x y : Fin 4 → F) :
    mvpolyPolyMvpolyDef D ![x 2, x 3, x 0, x 1] ![y 2, y 3, y 0, y 1] 0 = mvpolyPolyMvpolyDef D x y 2 := by
  rw [matrix_det_eq_lem_244, matrix_det_eq_lem_204]; simp [Matrix.det_fin_three] <;> ring
theorem matrix_linear_eq_lem_3514 (x y : Fin 4 → F) :
    mvpolyPolyMvpolyDef D ![x 3, x 2, x 1, x 0] ![y 3, y 2, y 1, y 0] 0 = -mvpolyPolyMvpolyDef D x y 3 := by
  rw [matrix_det_eq_lem_244, matrix_det_eq_lem_200]; simp [Matrix.det_fin_three] <;> ring
theorem matrix_linear_eq_lem_7188 (x y : Fin 4 → F) :
    mvpolyPolyMvpolyDef D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 2 = -mvpolyPolyMvpolyDef D x y 3 := by
  rw [matrix_det_eq_lem_204, matrix_det_eq_lem_200]; simp [Matrix.det_fin_three] <;> ring

theorem matrix_linear_eq_lem_13702 (δ : F → F) (b : Fin 4 → F) (i j k l : Fin 4) :
    δ ∘ ![b i, b j, b k, b l] = ![(δ ∘ b) i, (δ ∘ b) j, (δ ∘ b) k, (δ ∘ b) l] := by
  funext x; fin_cases x <;> rfl

theorem matrix_linear_eq_lem_12466 (δ : F → F) (b : Fin 4 → F) : ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 2 b) 0 = ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 2 := by
  show 4 * mvpolyPolyMvpolyDef D ![b 2, b 3, b 0, b 1] (δ ∘ ![b 2, b 3, b 0, b 1]) 0 = 4 * mvpolyPolyMvpolyDef D b (δ ∘ b) 2
  rw [matrix_linear_eq_lem_13702 δ b 2 3 0 1, matrix_linear_eq_lem_13248]
theorem matrix_linear_eq_lem_2650 (δ : F → F) (b : Fin 4 → F) : ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 3 b) 0 = -ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 3 := by
  show 4 * mvpolyPolyMvpolyDef D ![b 3, b 2, b 1, b 0] (δ ∘ ![b 3, b 2, b 1, b 0]) 0 = -(4 * mvpolyPolyMvpolyDef D b (δ ∘ b) 3)
  rw [matrix_linear_eq_lem_13702 δ b 3 2 1 0, matrix_linear_eq_lem_3514]; ring
theorem matrix_linear_exists_lem_680 (δ : F → F) (b : Fin 4 → F) : ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 1 b) 2 = -ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 3 := by
  show 4 * mvpolyPolyMvpolyDef D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 2 = -(4 * mvpolyPolyMvpolyDef D b (δ ∘ b) 3)
  rw [matrix_linear_eq_lem_13702 δ b 1 0 3 2, matrix_linear_eq_lem_7188]; ring

theorem matrix_linear_eq_lem_4186 (w : Valuation F Γ) (x c : Fin 4 → F) (h1 : ∀ i, ∃ j, c i = x j)
    (h2 : ∀ j, ∃ i, c i = x j) : norm_le_lem w c = norm_le_lem w x := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ _
    apply Finset.sup_le; intro i _; obtain ⟨j, hj⟩ := h1 i; rw [hj]; exact core_arithmetic_le_lem_2832 w x j
  · show (Finset.univ.sup fun i => w (x i)) ≤ _
    apply Finset.sup_le; intro j _; obtain ⟨i, hi⟩ := h2 j; rw [← hi]; exact core_arithmetic_le_lem_2832 w c i
end

end Arithmetic2.ArtinGaloisNs780

namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem matrix_linear_lt_lem_250 [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (s : ArtinGaloisNs1284.CoreArithmeticOneNs D b)
    {X : Γ} (hem : ArtinGaloisNs1284.IsCoreArithmeticEqPred w b < 1) (h1 : (ArtinGaloisNs1284.IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2 ≤ X)
    (h2 : ArtinGaloisNs1284.suppCoeffSumDef_2 D w b * tensor_liouville_eq_lem D w b ≤ X) (h3 : ArtinGaloisNs1284.coreArithmeticDef_458 D w δ b < X) :
    ArtinGaloisNs1284.mvpolyPolySumDef_62 D w δ b 2 ^ 2 < X ∧ ArtinGaloisNs1284.suppCoeffSumDef_2 D w b * tensor_liouville_eq_lem D w b < X := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (s.ne i)
  obtain ⟨N, hNe⟩ : ∃ N, norm_le_lem w b = N := ⟨_, rfl⟩
  obtain ⟨E, h_le_hyp_11748⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) = E := ⟨_, rfl⟩
  obtain ⟨M, h_exp_hyp_50⟩ : ∃ M, max (w (b 0)) (w (b 1)) = M := ⟨_, rfl⟩
  have hle : ∀ i, w (b i) ≤ N := fun i => by rw [← hNe]; exact core_arithmetic_le_lem_2832 w b i
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hb 0)) (hle 0))
  have h_lt_hyp_628 : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.2 (pow_ne_zero n hN)
  have h_ne_zero_hyp_1314 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ E := fun i j => by
    rw [← h_le_hyp_11748]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_hyp_18944 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (s.core_arithmetic_exists_lem_1016 0 1 (by decide))
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_step_hyp_18944) (h_ne_zero_hyp_1314 0 1))
  have hX : X ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h3)
  have polynomial_rings_eq_lem_496 : w (b 0) ≤ M := by rw [← h_exp_hyp_50]; exact le_max_left _ _
  have hb1 : w (b 1) ≤ M := by rw [← h_exp_hyp_50]; exact le_max_right _ _
  have hMN : M < N := by
    have h := hem
    unfold ArtinGaloisNs1284.IsCoreArithmeticEqPred at h
    rw [hNe, h_exp_hyp_50] at h
    exact (div_lt_one₀ (zero_lt_iff.2 hN)).1 h
  have h_eq_hyp_2772 : X * N ^ 4 ≠ 0 := mul_ne_zero hX (pow_ne_zero 4 hN)
  have h_step_hyp_45552 : X * N ^ 6 ≠ 0 := mul_ne_zero hX (pow_ne_zero 6 hN)
  have h_eq_hyp_8490 : (M * E) ^ 2 ≤ X * N ^ 6 := by
    have h := h1
    unfold ArtinGaloisNs1284.IsCoreArithmeticEqPred tensor_liouville_eq_lem at h
    rw [hNe, h_exp_hyp_50, h_le_hyp_11748, abs_eq_lem_1566] at h
    exact (div_le_iff₀ (h_lt_hyp_628 6)).1 h
  have h2' : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * E ≤ X * N ^ 4 := by
    have h := h2
    unfold ArtinGaloisNs1284.suppCoeffSumDef_2 tensor_liouville_eq_lem at h
    rw [hNe, h_le_hyp_11748, abs_eq_lem_498] at h
    exact (div_le_iff₀ (h_lt_hyp_628 4)).1 h
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' polynomial_rings_eq_lem_496 8
    · exact pow_le_pow_left₀ zero_le' hb1 8
  have h_step_hyp_46502 : w (b 1 ^ 8 - b 0 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' hb1 8
    · exact pow_le_pow_left₀ zero_le' polynomial_rings_eq_lem_496 8
  have h_le_hyp_6180 : M ^ 8 < N ^ 8 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have h_le_hyp_2344 : M ^ 7 < N ^ 7 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have h23 : w (b 2) = N ∧ w (b 3) = N := by
    have hmax : max (w (b 2)) (w (b 3)) = N := by
      apply le_antisymm (max_le (hle 2) (hle 3))
      obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_402 w b
      rw [hNe] at hi
      fin_cases i
      · exact absurd ((le_of_eq hi.symm).trans polynomial_rings_eq_lem_496) (not_le.2 hMN)
      · exact absurd ((le_of_eq hi.symm).trans hb1) (not_le.2 hMN)
      · exact (le_of_eq hi.symm).trans (le_max_left _ _)
      · exact (le_of_eq hi.symm).trans (le_max_right _ _)
    apply core_arithmetic_eq_lem_1498 w hN hmax
    have e2 : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
    rw [e2]; exact lt_of_le_of_lt hbe h_le_hyp_6180
  obtain ⟨core_arithmetic_exists_lem_718, h_le_hyp_7358⟩ := h23
  have matrix_linear_eq_lem_2540 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b j i) = w (mvpoly_poly_coeff_ne_zero_lem D b i j) := fun i j => by
    rw [matrix_linear_eq_zero_lem_316 D, Valuation.map_neg]
  have h_step_hyp_34720 : N * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ M * E := by
    have h := congrArg w (matrix_linear_eq_lem_9532 D b 0 1 3)
    rw [map_mul, h_le_hyp_7358] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' hb1 (h_ne_zero_hyp_1314 0 3)
    · exact mul_le_mul' polynomial_rings_eq_lem_496 (h_ne_zero_hyp_1314 1 3)
  have h_step_hyp_35718 : N ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ M ^ 7 * E := by
    have h := congrArg w (matrix_linear_eq_lem_9622 D b s.eq)
    rw [map_mul, map_pow, core_arithmetic_exists_lem_718] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul, map_pow]
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' polynomial_rings_eq_lem_496 7) (h_ne_zero_hyp_1314 0 3)
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' hb1 7) (h_ne_zero_hyp_1314 1 3)
  have h_step_hyp_12740 : N * w (mvpoly_poly_coeff_ne_zero_lem D b 0 3) ≤ max (N * w (mvpoly_poly_coeff_ne_zero_lem D b 0 2)) (M * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) := by
    have h := congrArg w (matrix_linear_eq_lem_9532 D b 0 3 2)
    rw [map_mul, core_arithmetic_exists_lem_718] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' h_le_hyp_7358.le le_rfl
    · exact mul_le_mul' polynomial_rings_eq_lem_496 (matrix_linear_eq_lem_2540 2 3).le
  have ArtinGaloisNs2512 : N * w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ max (N * w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (M * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) := by
    have h := congrArg w (matrix_linear_eq_lem_9532 D b 1 2 3)
    rw [map_mul, h_le_hyp_7358] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' core_arithmetic_exists_lem_718.le le_rfl
    · exact mul_le_mul' hb1 le_rfl
  have tensor_liouville_iff_lem_28 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < E :=
    matrix_linear_ne_zero_lem_748 (lt_of_le_of_lt h_step_hyp_34720 (matrix_linear_lt_lem_204 hMN hE))
  have h_step_hyp_51054 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < E :=
    matrix_linear_ne_zero_lem_748 (lt_of_le_of_lt h_step_hyp_35718 (matrix_linear_lt_lem_204 h_le_hyp_2344 hE))
  have h_step_hyp_28864 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 3) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 2)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) :=
    matrix_linear_le_lem_2446 (h_step_hyp_12740.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have h_step_hyp_31384 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) :=
    matrix_linear_le_lem_2446 (ArtinGaloisNs2512.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have h_eq_hyp_2426 : ∀ k, ArtinGaloisNs1284.derivDef_100 D w δ (ArtinGaloisNs1284.coreArithmeticDef_182 k b) < X := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := fun k => ArtinGaloisNs1284.derivDef_100 D w δ (ArtinGaloisNs1284.coreArithmeticDef_182 k b)) (Finset.mem_univ k)) h3
  have matrix_linear_eq_zero_lem_508 : w (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 2) ^ 2 < X * N ^ 6 := by
    have h := h_eq_hyp_2426 2
    have hA : norm_le_lem w (ArtinGaloisNs1284.coreArithmeticDef_182 2 b) = N := by rw [← hNe]; exact core_arithmetic_eq_lem_22292 w b
    have h0 : w (ArtinGaloisNs1284.coreArithmeticDef_182 2 b 0) = norm_le_lem w (ArtinGaloisNs1284.coreArithmeticDef_182 2 b) := by rw [hA]; exact core_arithmetic_exists_lem_718
    unfold ArtinGaloisNs1284.derivDef_100 at h
    rw [if_pos h0, hA] at h
    have e : ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 2 b) = (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 2 b) 0 ^ 2 +
        b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) / b 2 ^ 7 := rfl
    rw [e, map_div₀, map_pow, core_arithmetic_exists_lem_718] at h
    have h' := matrix_linear_lt_lem_70 hN 6 h
    have hT : w (b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, h_le_hyp_7358, matrix_linear_eq_lem_2540 1 3]
      calc N * w (b 0) * w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)
          ≤ N * M * (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 0))]
            exact mul_le_mul' (mul_le_mul' le_rfl polynomial_rings_eq_lem_496) (by rw [mul_comm]; exact mul_le_mul' le_rfl (h_ne_zero_hyp_1314 1 3))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := matrix_linear_lt_lem_204 (matrix_linear_lt_lem_458 hMN hN) h_eq_hyp_2772
        _ = X * N ^ 6 := abs_eq_lem_620 X N
    rw [← matrix_linear_eq_lem_12466 D δ b, ← map_pow]
    have e2 : ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 2 b) 0 ^ 2 = (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 2 b) 0 ^ 2 +
        b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) - b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have prop_fld_212 : w (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 3) ^ 2 < X * N ^ 6 := by
    have h := h_eq_hyp_2426 3
    have hA : norm_le_lem w (ArtinGaloisNs1284.coreArithmeticDef_182 3 b) = N := by
      rw [← hNe]
      refine matrix_linear_eq_lem_4186 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
      · fin_cases j
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    have h0 : w (ArtinGaloisNs1284.coreArithmeticDef_182 3 b 0) = norm_le_lem w (ArtinGaloisNs1284.coreArithmeticDef_182 3 b) := by rw [hA]; exact h_le_hyp_7358
    unfold ArtinGaloisNs1284.derivDef_100 at h
    rw [if_pos h0, hA] at h
    have e : ArtinGaloisNs1284.coreArithmeticDef_394 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 3 b) = (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 3 b) 0 ^ 2 +
        b 2 * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 0) / b 3 ^ 7 := rfl
    rw [e, map_div₀, map_pow, h_le_hyp_7358] at h
    have h' := matrix_linear_lt_lem_70 hN 6 h
    have hT : w (b 2 * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 0) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, core_arithmetic_exists_lem_718, matrix_linear_eq_lem_2540 0 2, matrix_linear_eq_lem_2540 0 1]
      calc N * w (b 1) * w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)
          ≤ N * M * (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 1))]
            exact mul_le_mul' (mul_le_mul' le_rfl hb1) (by rw [mul_comm]; exact mul_le_mul' le_rfl (h_ne_zero_hyp_1314 0 2))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := matrix_linear_lt_lem_204 (matrix_linear_lt_lem_458 hMN hN) h_eq_hyp_2772
        _ = X * N ^ 6 := abs_eq_lem_620 X N
    have matrix_linear_eq_lem_9940 : ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 3 = -ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 3 b) 0 := by rw [matrix_linear_eq_lem_2650 D δ b]; ring
    rw [matrix_linear_eq_lem_9940, Valuation.map_neg, ← map_pow]
    have e2 : ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 3 b) 0 ^ 2 = (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 3 b) 0 ^ 2 +
        b 2 * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 0) - b 2 * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 0 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have h13 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < X * N ^ 4 := by
    have h := h_eq_hyp_2426 0
    have hA : norm_le_lem w (ArtinGaloisNs1284.coreArithmeticDef_182 0 b) = N := hNe
    have core_arithmetic_le_lem_1142 : ¬ w (ArtinGaloisNs1284.coreArithmeticDef_182 0 b 0) = norm_le_lem w (ArtinGaloisNs1284.coreArithmeticDef_182 0 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt polynomial_rings_eq_lem_496 hMN)
    have norm_le_lem_26 : w (ArtinGaloisNs1284.coreArithmeticDef_182 0 b 2) = norm_le_lem w (ArtinGaloisNs1284.coreArithmeticDef_182 0 b) := by rw [hA]; exact core_arithmetic_exists_lem_718
    unfold ArtinGaloisNs1284.derivDef_100 at h
    rw [if_neg core_arithmetic_le_lem_1142, if_pos norm_le_lem_26, hA] at h
    have e : ArtinGaloisNs1284.coreArithmeticDef_1270 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 0 b) = (b 0 ^ 7 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 2 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D b 1 3 *
        (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) / b 2 ^ 14 := rfl
    rw [e, map_div₀, map_pow, core_arithmetic_exists_lem_718] at h
    have h' := matrix_linear_lt_lem_70 hN 13 h
    have hA1 : w (b 0 ^ 7 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 2 ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow]
      calc w (b 0) ^ 7 * w (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 2) ^ 2 ≤ N ^ 7 * w (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 0) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := matrix_linear_lt_lem_458 matrix_linear_eq_zero_lem_508 (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := abs_eq_lem_1178 X N
    have hA2 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) * (w (b 0 ^ 8 - b 1 ^ 8) * w (b 0) * w (mvpoly_poly_coeff_ne_zero_lem D b 1 3))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (h_ne_zero_hyp_1314 1 3) (mul_le_mul' (mul_le_mul' hbe polynomial_rings_eq_lem_496) (h_ne_zero_hyp_1314 1 3))
        _ = M ^ 7 * (M * E) ^ 2 := abs_eq_lem_1326 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h_eq_hyp_8490
        _ < N ^ 7 * (X * N ^ 6) := matrix_linear_lt_lem_204 h_le_hyp_2344 h_step_hyp_45552
        _ = X * N ^ 13 := abs_eq_lem_1178 X N
    have matrix_linear_eq_lem_9940 : mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) = (b 0 ^ 7 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 2 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D b 1 3 *
        (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) -
        b 0 ^ 7 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 2 ^ 2 - mvpoly_poly_coeff_ne_zero_lem D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) := by ring
    have h_eq_hyp_1326 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1)) < X * N ^ 13 := by
      rw [matrix_linear_eq_lem_9940]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, core_arithmetic_exists_lem_718, h_le_hyp_7358, abs_eq_lem_570, abs_eq_lem_278] at h_eq_hyp_1326
    exact matrix_linear_lt_lem_60 h_eq_hyp_1326
  have h_ne_hyp_266 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < X * N ^ 4 := by
    have h := h_eq_hyp_2426 1
    have hA : norm_le_lem w (ArtinGaloisNs1284.coreArithmeticDef_182 1 b) = N := by
      rw [← hNe]
      refine matrix_linear_eq_lem_4186 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
      · fin_cases j
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    have core_arithmetic_le_lem_1142 : ¬ w (ArtinGaloisNs1284.coreArithmeticDef_182 1 b 0) = norm_le_lem w (ArtinGaloisNs1284.coreArithmeticDef_182 1 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt hb1 hMN)
    have norm_le_lem_26 : w (ArtinGaloisNs1284.coreArithmeticDef_182 1 b 2) = norm_le_lem w (ArtinGaloisNs1284.coreArithmeticDef_182 1 b) := by rw [hA]; exact h_le_hyp_7358
    unfold ArtinGaloisNs1284.derivDef_100 at h
    rw [if_neg core_arithmetic_le_lem_1142, if_pos norm_le_lem_26, hA] at h
    have e : ArtinGaloisNs1284.coreArithmeticDef_1270 D δ (ArtinGaloisNs1284.coreArithmeticDef_182 1 b) = (b 1 ^ 7 * ArtinGaloisNs1284.polynomial_rings_eq_lem D δ (ArtinGaloisNs1284.coreArithmeticDef_182 1 b) 2 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D b 0 2 *
        (b 3 ^ 8 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 2)) / b 3 ^ 14 := rfl
    rw [e, matrix_linear_exists_lem_680 D δ b, map_div₀, map_pow, h_le_hyp_7358] at h
    have h' := matrix_linear_lt_lem_70 hN 13 h
    have hA1 : w (b 1 ^ 7 * (-ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 3) ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow, Valuation.map_neg]
      calc w (b 1) ^ 7 * w (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 3) ^ 2 ≤ N ^ 7 * w (ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 3) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 1) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := matrix_linear_lt_lem_458 prop_fld_212 (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := abs_eq_lem_1178 X N
    have hA2 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 2)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) * (w (b 1 ^ 8 - b 0 ^ 8) * w (b 1) * w (mvpoly_poly_coeff_ne_zero_lem D b 0 2))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (h_ne_zero_hyp_1314 0 2) (mul_le_mul' (mul_le_mul' h_step_hyp_46502 hb1) (h_ne_zero_hyp_1314 0 2))
        _ = M ^ 7 * (M * E) ^ 2 := abs_eq_lem_1326 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h_eq_hyp_8490
        _ < N ^ 7 * (X * N ^ 6) := matrix_linear_lt_lem_204 h_le_hyp_2344 h_step_hyp_45552
        _ = X * N ^ 13 := abs_eq_lem_1178 X N
    have matrix_linear_eq_lem_9940 : mvpoly_poly_coeff_ne_zero_lem D b 0 2 * (b 3 ^ 8 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 0) = (b 1 ^ 7 * (-ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 3) ^ 2 + mvpoly_poly_coeff_ne_zero_lem D b 0 2 *
        (b 3 ^ 8 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 2)) -
        b 1 ^ 7 * (-ArtinGaloisNs1284.polynomial_rings_eq_lem D δ b 3) ^ 2 - mvpoly_poly_coeff_ne_zero_lem D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 2) := by ring
    have h_eq_hyp_1326 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2 * (b 3 ^ 8 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 0)) < X * N ^ 13 := by
      rw [matrix_linear_eq_lem_9940]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, h_le_hyp_7358, core_arithmetic_exists_lem_718, matrix_linear_eq_lem_2540 0 1, abs_eq_lem_570, abs_eq_lem_278] at h_eq_hyp_1326
    exact matrix_linear_lt_lem_60 h_eq_hyp_1326
  have h_step_hyp_43420 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < X * N ^ 4 := lt_of_lt_of_le (matrix_linear_lt_lem_458 tensor_liouville_iff_lem_28 h_step_hyp_18944) h2'
  have MatrixLinearNs1954 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < X * N ^ 4 := lt_of_lt_of_le (matrix_linear_lt_lem_458 h_step_hyp_51054 h_step_hyp_18944) h2'
  have h_step_hyp_25754 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) < X * N ^ 4 := by rw [mul_comm]; exact h_ne_hyp_266
  have MatrixLinearNs1240 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) < X * N ^ 4 := by rw [mul_comm]; exact h13
  have sf : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D b i i) = 0 := fun i => by rw [matrix_linear_eq_zero_lem_1666 D, map_zero]
  have key : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) ∨ w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) ∨
      w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ∨ w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl (by rw [sf]; exact zero_le')
      | exact Or.inl le_rfl
      | exact Or.inr (Or.inl le_rfl)
      | exact Or.inr (Or.inr (Or.inl le_rfl))
      | exact Or.inr (Or.inr (Or.inr le_rfl))
      | exact Or.inl (le_of_eq (matrix_linear_eq_lem_2540 _ _))
      | exact Or.inr (Or.inl (le_of_eq (matrix_linear_eq_lem_2540 _ _)))
      | exact Or.inr (Or.inr (Or.inl (le_of_eq (matrix_linear_eq_lem_2540 _ _))))
      | exact Or.inr (Or.inr (Or.inr (le_of_eq (matrix_linear_eq_lem_2540 _ _))))
      | exact (le_max_iff.1 h_step_hyp_28864).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((matrix_linear_eq_lem_2540 _ _).trans_le h_step_hyp_28864)).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 h_step_hyp_31384).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((matrix_linear_eq_lem_2540 _ _).trans_le h_step_hyp_31384)).elim (fun h => Or.inr (Or.inl h))
          (fun h => Or.inr (Or.inr (Or.inr h)))
  have base : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * w (mvpoly_poly_coeff_ne_zero_lem D b i j) < X * N ^ 4 := fun i j => by
    rcases key i j with h | h | h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) h_step_hyp_25754
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) MatrixLinearNs1240
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) h_step_hyp_43420
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) MatrixLinearNs1954
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
  rw [h_le_hyp_11748] at hq
  have h_step_hyp_29636 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * E < X * N ^ 4 := by rw [hq]; exact base q.1 q.2
  unfold ArtinGaloisNs1284.mvpolyPolySumDef_62 ArtinGaloisNs1284.suppCoeffSumDef_2 tensor_liouville_eq_lem
  rw [hNe, h_le_hyp_11748, abs_eq_lem_498, abs_eq_lem_322]
  exact ⟨(div_lt_iff₀ (h_lt_hyp_628 6)).2 matrix_linear_eq_zero_lem_508, (div_lt_iff₀ (h_lt_hyp_628 4)).2 h_step_hyp_29636⟩

theorem matrix_linear_eq_lem_9150 : CoreArithmeticNs3856.CoreArithmeticNs20 := by
  intro K F _ _ _ _ D w δ b X _ s hem h1 h2 h3
  exact matrix_linear_lt_lem_250 w δ s hem h1 h2 h3

end
end Arithmetic2.ArtinGaloisNs780
