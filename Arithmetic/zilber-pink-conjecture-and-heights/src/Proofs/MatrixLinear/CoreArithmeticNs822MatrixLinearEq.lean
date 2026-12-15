module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs822CoreArithmeticExists

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MatrixLinearNs1754.CoreArithmeticNs822

open Matrix

theorem matrix_linear_eq_lem_9042 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  rw [show U.map ((↑) : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix U from rfl, ← RingHom.map_det]
  rfl

theorem det_eq_of_matrix_lem_132 {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (Y : Matrix (Fin g) (Fin g) ℝ) :
    (congr U Y).det = Y.det := by
  have h : (U.det : ℝ) * U.det = 1 := by
    rcases Int.isUnit_iff.mp hU with h | h <;> rw [h] <;> norm_num
  rw [congr, det_mul, det_mul, det_transpose, matrix_linear_eq_lem_9042]
  calc (U.det : ℝ) * Y.det * U.det = ((U.det : ℝ) * U.det) * Y.det := by ring
    _ = Y.det := by rw [h, one_mul]

theorem matrix_linear_le_lem_1662 {g : ℕ} {d : Fin g → ℝ} (hd : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) :
    ∀ n : ℕ, ∀ k i : Fin g, (k : ℕ) + n = i → d k ≤ 2 ^ n * d i := by
  intro n
  induction n with
  | zero =>
    intro k i h
    have : k = i := Fin.ext (by simpa using h)
    simp [this]
  | succ n ih =>
    intro k i h
    have schemes_curves_mem_lem_272 : (k : ℕ) + 1 < g := by have := i.isLt; omega
    set k' : Fin g := ⟨(k : ℕ) + 1, schemes_curves_mem_lem_272⟩
    have h1 := hd k k' rfl
    have h2 := ih k' i (by simp [k']; omega)
    calc d k ≤ 2 * d k' := h1
      _ ≤ 2 * (2 ^ n * d i) := by linarith
      _ = 2 ^ (n + 1) * d i := by ring

theorem matrix_det_le_lem_34 (h : IsMatrixDetAbsExistsPred10) {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      matrixDetProdDef_6 U Y ≤ (((g : ℝ) + 1) * 2 ^ g) ^ g * Y.det := by
  obtain ⟨U, hU, N, d, hN1, val_fld_4070, h_eq_hyp_7904, core_arithmetic_exists_lem_828, has_deriv_eq_lem_62, hc⟩ := h g Y hY
  refine ⟨U, hU, ?_⟩
  have hentry : ∀ i, congr U Y i i = ∑ k, N k i ^ 2 * d k := by
    intro i
    rw [hc, mul_apply]
    simp only [mul_diagonal, transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h_abs_hyp_36 : ∀ i k, N k i ^ 2 * d k ≤ 2 ^ g * d i := by
    intro i k
    rcases lt_or_ge i k with hik | hki
    · rw [val_fld_4070 k i hik]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact mul_nonneg (by positivity) (core_arithmetic_exists_lem_828 i).le
    · have hsq : N k i ^ 2 ≤ 1 := by
        rcases eq_or_lt_of_le hki with h_zmod_eq_hyp_14 | hlt
        · rw [h_zmod_eq_hyp_14, hN1]; norm_num
        · have := h_eq_hyp_7904 k i hlt
          have h0 : 0 ≤ |N k i| := abs_nonneg _
          rw [← sq_abs]; nlinarith
      have hch := matrix_linear_le_lem_1662 has_deriv_eq_lem_62 ((i : ℕ) - k) k i (by have : (k : ℕ) ≤ i := hki; omega)
      have deriv_coeff_nat_deg_le_lem_6 : (2 : ℝ) ^ ((i : ℕ) - k) ≤ 2 ^ g :=
        pow_le_pow_right₀ (by norm_num) (by have := i.isLt; omega)
      have hdk := (core_arithmetic_exists_lem_828 k).le
      calc N k i ^ 2 * d k ≤ 1 * d k := mul_le_mul_of_nonneg_right hsq hdk
        _ ≤ 2 ^ ((i : ℕ) - k) * d i := by linarith
        _ ≤ 2 ^ g * d i := mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 (core_arithmetic_exists_lem_828 i).le
  have hdiag : ∀ i, congr U Y i i ≤ ((g : ℝ) + 1) * 2 ^ g * d i := by
    intro i
    rw [hentry]
    calc ∑ k, N k i ^ 2 * d k ≤ ∑ _k : Fin g, 2 ^ g * d i := Finset.sum_le_sum fun k _ => h_abs_hyp_36 i k
      _ = (g : ℝ) * (2 ^ g * d i) := by simp
      _ ≤ ((g : ℝ) + 1) * 2 ^ g * d i := by
        have : 0 ≤ 2 ^ g * d i := mul_nonneg (by positivity) (core_arithmetic_exists_lem_828 i).le
        nlinarith
  have h_det_hyp_40 : N.det = 1 := by
    rw [det_of_isUpperTriangular (fun i j hij => val_fld_4070 i j hij)]
    simp [hN1]
  have diff_det_eq_of_matrix_lem_6 : Y.det = ∏ i, d i := by
    rw [← det_eq_of_matrix_lem_132 hU Y, hc, det_mul, det_mul, det_transpose, h_det_hyp_40, det_diagonal]
    ring
  rw [matrixDetProdDef_6, diff_det_eq_of_matrix_lem_6]
  calc ∏ i, congr U Y i i ≤ ∏ i, (((g : ℝ) + 1) * 2 ^ g * d i) :=
        Finset.prod_le_prod₀ (fun i _ => (matrix_linear_lt_of_matrix_det_lem hY hU i).le) (fun i _ => hdiag i)
    _ = (((g : ℝ) + 1) * 2 ^ g) ^ g * ∏ i, d i := by
        rw [Finset.prod_mul_distrib]; simp

end MatrixLinearNs1754.CoreArithmeticNs822
