module
public import Proofs.ArtinGalois.MatrixLinearNs12GaloisPrimeStruct2

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix

private lemma matrix_linear_eq_zero_of_matrix_det_lem_4 {p : ℕ} [Fact p.Prime]
    {J N : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (hc : N * J = J * N)
    (hd : N.det = 0) : N = 0 := by
  obtain ⟨matrix_linear_mem_lem_1702, hns⟩ := matrix_eq_zero_lem_168
  rw [Matrix.trace_fin_two] at matrix_linear_mem_lem_1702
  rw [Matrix.det_fin_two] at hd
  have h_le_hyp_3272 : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have h_step_hyp_13094 : J 1 1 = -J 0 0 := by linear_combination matrix_linear_mem_lem_1702
  have h_le_hyp_7092 : J 1 0 ≠ 0 := by
    intro h0
    apply hns (J 0 0)
    rw [h_le_hyp_3272, h_step_hyp_13094, h0]
    ring
  have artin_galois_ne_zero_lem_828 := congrFun (congrFun hc 1) 0
  have matrix_linear_eq_lem_8896 := congrFun (congrFun hc 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at artin_galois_ne_zero_lem_828 matrix_linear_eq_lem_8896
  rw [h_step_hyp_13094] at artin_galois_ne_zero_lem_828
  have hsq : (J 1 0 * N 0 0 - J 0 0 * N 1 0) ^ 2 + J.det * N 1 0 ^ 2 = 0 := by
    rw [h_le_hyp_3272, h_step_hyp_13094]
    linear_combination (J 1 0) ^ 2 * hd - (J 1 0 * N 0 0) * artin_galois_ne_zero_lem_828 + (J 1 0 * N 1 0) * matrix_linear_eq_lem_8896
  have h_step_hyp_43486 : N 1 0 = 0 := by
    by_contra hn
    apply hns ((J 1 0 * N 0 0 - J 0 0 * N 1 0) / N 1 0)
    rw [div_pow]
    field_simp
    linear_combination hsq
  rw [h_step_hyp_43486] at hsq artin_galois_ne_zero_lem_828 matrix_linear_eq_lem_8896
  have h_step_hyp_51208 : N 0 0 = 0 := by
    have : (J 1 0 * N 0 0) ^ 2 = 0 := by linear_combination hsq
    exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)).resolve_left h_le_hyp_7092
  have h_step_hyp_16128 : N 0 1 = 0 := by
    have : J 1 0 * N 0 1 = 0 := by linear_combination matrix_linear_eq_lem_8896
    exact (mul_eq_zero.mp this).resolve_left h_le_hyp_7092
  have h_step_hyp_30612 : N 1 1 = 0 := by
    have : J 1 0 * N 1 1 = 0 := by linear_combination artin_galois_ne_zero_lem_828 + J 1 0 * h_step_hyp_51208
    exact (mul_eq_zero.mp this).resolve_left h_le_hyp_7092
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_step_hyp_51208, h_step_hyp_16128, h_step_hyp_43486, h_step_hyp_30612]

private lemma matrix_linear_eq_of_matrix_prime_lem_8 {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (hc : g * J = J * g) (hg : g ^ p = 1) : g = 1 := by
  have h_le_hyp_2026 : (g - 1) * J = J * (g - 1) := by rw [sub_mul, mul_sub, hc, one_mul, mul_one]
  have deriv_coeff_nat_deg_le_lem_6 : (g - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right g), hg, one_pow, sub_self]
  have diff_det_eq_of_matrix_lem_6 : (g - 1).det = 0 := by
    have := congrArg Matrix.det deriv_coeff_nat_deg_le_lem_6
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp this
  exact sub_eq_zero.mp (matrix_linear_eq_zero_of_matrix_det_lem_4 matrix_eq_zero_lem_168 h_le_hyp_2026 diff_det_eq_of_matrix_lem_6)

private lemma matrix_linear_eq_of_matrix_prime_lem {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : g * J = -(J * g)) (hg : g ^ p = 1) :
    g * J = J * g := by
  have hsq : Commute (g ^ 2) J := by
    show g ^ 2 * J = J * g ^ 2
    rw [pow_two, mul_assoc, ha, mul_neg, ← mul_assoc, ha, neg_mul, neg_neg, mul_assoc]
  have hodd : 2 * ((p + 1) / 2) = p + 1 :=
    Nat.two_mul_div_two_of_even ((Fact.out : p.Prime).odd_of_ne_two hp2).add_one
  have hgg : (g ^ 2) ^ ((p + 1) / 2) = g := by rw [← pow_mul, hodd, pow_succ, hg, one_mul]
  have := (hsq.pow_left ((p + 1) / 2)).eq
  rwa [hgg] at this

theorem abs_eq_lem_1444 : IsMatrixPrimeZmodNePred := by
  intro p _ hp2 J g matrix_eq_zero_lem_168 h_step_hyp_36114 hg
  rcases h_step_hyp_36114 with hc | ha
  · exact matrix_linear_eq_of_matrix_prime_lem_8 matrix_eq_zero_lem_168 hc hg
  · have hc := matrix_linear_eq_of_matrix_prime_lem hp2 ha hg
    have h2 : (2 : ZMod p) • (J * g) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hc]
      rw [ha, neg_add_cancel]
    have htwo : (2 : ZMod p) ≠ 0 := by
      have := ZMod.prime_ne_zero p 2 hp2
      simpa using this
    have h_le_hyp_9586 : J * g = 0 := (smul_eq_zero.mp h2).resolve_left htwo
    have h_det_le_hyp_6 : J.det ≠ 0 := by simpa using matrix_eq_zero_lem_168.2 0
    have h_det_hyp_78 : g.det = 0 := by
      have := congrArg Matrix.det h_le_hyp_9586
      rw [Matrix.det_mul, Matrix.det_zero] at this
      exact (mul_eq_zero.mp this).resolve_left h_det_le_hyp_6
    have := congrArg Matrix.det hg
    rw [Matrix.det_pow, h_det_hyp_78, zero_pow (Fact.out : p.Prime).ne_zero, Matrix.det_one] at this
    exact absurd this zero_ne_one

end Arithmetic2.Variants.MatrixLinearNs12
