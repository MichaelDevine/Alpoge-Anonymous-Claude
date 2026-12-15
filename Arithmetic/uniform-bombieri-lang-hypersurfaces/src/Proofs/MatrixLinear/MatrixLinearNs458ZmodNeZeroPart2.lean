module

public import Proofs.CoreArithmetic.MatrixLinearNs458CoreArithmeticNs3616

@[expose] public section

namespace MatrixLinearNs458

private lemma zmod_ne_zero_of_matrix_det_lem {p : ℕ} (hp : 1 < p) {Z : Matrix (Fin 2) (Fin 2) ℤ}
    (hpos : 0 < Z.det) (hle : Z.det ^ 2 ≤ (p : ℤ) ^ 3) : Z.map ((↑) : ℤ → ZMod p) ≠ 0 := by
  intro h0
  have hd : ∀ i j, (p : ℤ) ∣ Z i j := fun i j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using congrFun (congrFun h0 i) j)
  have hdvd : (p : ℤ) ^ 2 ∣ Z.det := by
    rw [Matrix.det_fin_two, sq]
    exact dvd_sub (mul_dvd_mul (hd 0 0) (hd 1 1)) (mul_dvd_mul (hd 0 1) (hd 1 0))
  have IsSumExistsPred28 := Int.le_of_dvd hpos hdvd
  have hp' : (1 : ℤ) < p := by exact_mod_cast hp
  nlinarith [pow_le_pow_left₀ (by positivity) IsSumExistsPred28 2,
    mul_pos (pow_pos (by linarith : (0 : ℤ) < p) 3) (by linarith : (0 : ℤ) < p - 1)]

theorem matrix_linear_prop_of_matrix_det_lem_80 {p : ℕ} (hp : p.Prime) {l k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k)
    (artin_galois_exists_lem_838 : 81 * k ^ 4 * l ^ 4 ≤ p) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : 0 < X.det)
    (h : (X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∧ 3 * X.det ≤ 4 * l ∨
      (∃ c : ZMod p, X.map ((↑) : ℤ → ZMod p) = c • ψ) ∧ 3 * X.det ≤ 16 * l ^ 2 * p) :
    CombinatoricsGraphNs160 ψ ((k : ℤ) • X) := by
  have mvpoly_poly_coeff_eq_lem_106 : ((k : ℤ) • X).map ((↑) : ℤ → ZMod p) =
      (k : ZMod p) • X.map ((↑) : ℤ → ZMod p) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have diff_det_eq_of_matrix_lem_6 : ((k : ℤ) • X).det = (k : ℤ) ^ 2 * X.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hl' : (1 : ℤ) ≤ l := by exact_mod_cast hl
  have h_le_hyp_2592 : 81 * (k : ℤ) ^ 4 * (l : ℤ) ^ 4 ≤ p := by exact_mod_cast artin_galois_exists_lem_838
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hpos : 0 < ((k : ℤ) • X).det := by rw [diff_det_eq_of_matrix_lem_6]; positivity
  have h_le_hyp_14932 : (0 : ℤ) ≤ (k : ℤ) ^ 4 := by positivity
  have h_step_hyp_54532 : (l : ℤ) ^ 2 ≤ (l : ℤ) ^ 4 := pow_le_pow_right₀ hl' (by norm_num)
  have he : 9 * ((k : ℤ) ^ 2 * X.det) ^ 2 = (k : ℤ) ^ 4 * (3 * X.det) ^ 2 := by ring
  rcases h with ⟨matrix_linear_mem_lem_1702, hD⟩ | ⟨⟨c, hc⟩, hD⟩
  · have h3 : (3 * X.det) ^ 2 ≤ (4 * (l : ℤ)) ^ 2 := pow_le_pow_left₀ (by positivity) hD 2
    have hb : ((k : ℤ) • X).det ^ 2 ≤ p := by
      rw [diff_det_eq_of_matrix_lem_6]
      nlinarith [mul_le_mul_of_nonneg_left h3 h_le_hyp_14932, mul_le_mul_of_nonneg_left h_step_hyp_54532 h_le_hyp_14932]
    refine ⟨zmod_ne_zero_of_matrix_det_lem hp.one_lt hpos
      (hb.trans (le_self_pow₀ hp1.le (by norm_num))), hpos, Or.inl ⟨?_, hb⟩⟩
    rw [mvpoly_poly_coeff_eq_lem_106, Matrix.smul_mul, Matrix.trace_smul, matrix_linear_mem_lem_1702, smul_zero]
  · have h3 : (3 * X.det) ^ 2 ≤ (16 * (l : ℤ) ^ 2 * p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hD 2
    have hb : ((k : ℤ) • X).det ^ 2 ≤ (p : ℤ) ^ 3 := by
      rw [diff_det_eq_of_matrix_lem_6]
      nlinarith [mul_le_mul_of_nonneg_left h3 h_le_hyp_14932,
        mul_le_mul_of_nonneg_right h_le_hyp_2592 (sq_nonneg (p : ℤ))]
    refine ⟨zmod_ne_zero_of_matrix_det_lem hp.one_lt hpos hb, hpos, Or.inr ⟨⟨k * c, ?_⟩, hb⟩⟩
    rw [mvpoly_poly_coeff_eq_lem_106, hc, smul_smul]

end MatrixLinearNs458
