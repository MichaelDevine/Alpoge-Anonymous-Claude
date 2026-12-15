module
public import Proofs.ArtinGalois.MatrixLinearNs12GaloisPrimeStruct2

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix

private lemma zmod_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard
  refine ⟨u, ?_⟩
  have h_step_hyp_36490 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have coeff_ne_zero_of_val_lem : (u : ZMod p) ≠ 1 := by
    intro h
    rw [Units.val_eq_one.1 h, orderOf_one] at hu
    norm_num at hu
  have mvpoly_poly_tot_deg_le_lem_206 : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination h_step_hyp_36490
  rcases mul_eq_zero.1 mvpoly_poly_tot_deg_le_lem_206 with h | h
  · exact absurd (sub_eq_zero.1 h) coeff_ne_zero_of_val_lem
  · exact h

private lemma core_arithmetic_ne_zero_of_matrix_zmod_lem {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) :
    J 1 0 ≠ 0 := by
  intro hc
  have matrix_linear_mem_lem_1702 : J 1 1 = -J 0 0 := by
    have := matrix_eq_zero_lem_168.1
    rw [trace_fin_two] at this
    linear_combination this
  apply matrix_eq_zero_lem_168.2 (J 0 0)
  rw [det_fin_two, hc, matrix_linear_mem_lem_1702]
  ring

private lemma zmod_eq_of_matrix_prime_lem_2 {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J)
    (hcomm : g * J = J * g) : ∃ x y : ZMod p, g = x • 1 + y • J := by
  have hc := core_arithmetic_ne_zero_of_matrix_zmod_lem matrix_eq_zero_lem_168
  have matrix_linear_mem_lem_1702 : J 1 1 = -J 0 0 := by
    have := matrix_eq_zero_lem_168.1
    rw [trace_fin_two] at this
    linear_combination this
  have matrix_linear_eq_lem_8896 := congrFun (congrFun hcomm 0) 0
  have artin_galois_ne_zero_lem_828 := congrFun (congrFun hcomm 1) 0
  simp only [mul_apply, Fin.sum_univ_two] at matrix_linear_eq_lem_8896 artin_galois_ne_zero_lem_828
  refine ⟨g 0 0 - J 0 0 * (g 1 0 / J 1 0), g 1 0 / J 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · ring
  · linear_combination matrix_linear_eq_lem_8896
  · linear_combination artin_galois_ne_zero_lem_828

private lemma matrix_det_zmod_eq_lem_2 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_linear_mem_lem_1702 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have h_step_hyp_13094 : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at matrix_linear_mem_lem_1702
    linear_combination matrix_linear_mem_lem_1702
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, det_fin_two, h_step_hyp_13094] <;> ring

private lemma det_eq_of_matrix_zmod_lem {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_linear_mem_lem_1702 : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J).det = x ^ 2 + J.det * y ^ 2 := by
  have h_step_hyp_13094 : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at matrix_linear_mem_lem_1702
    linear_combination matrix_linear_mem_lem_1702
  simp [det_fin_two, h_step_hyp_13094]
  ring

private lemma det_eq_of_matrix_zmod_lem_6 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_linear_mem_lem_1702 : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J) ^ 3 =
      (x ^ 3 - 3 * J.det * x * y ^ 2) • 1 + (3 * x ^ 2 * y - J.det * y ^ 3) • J := by
  have h_le_hyp_4674 := matrix_det_zmod_eq_lem_2 matrix_linear_mem_lem_1702
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul, smul_smul, h_le_hyp_4674, mul_assoc]
  module

theorem core_arithmetic_eq_lem_1362 : IsMatrixDetPrimeEqPred := by
  intro p _ hp J g matrix_eq_zero_lem_168 diff_det_eq_of_matrix_lem_6 h_step_hyp_63322 h_step_hyp_36490
  have hcomm : g * J = J * g := by
    rcases h_step_hyp_63322 with h | h
    · exact h
    have hsq : g ^ 2 * J = J * g ^ 2 := by
      rw [pow_two, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]
    have hg : g = g ^ 2 * g ^ 2 := by
      rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, h_step_hyp_36490, one_mul]
    rw [hg, mul_assoc, hsq, ← mul_assoc, hsq, mul_assoc]
  obtain ⟨x, y, rfl⟩ := zmod_eq_of_matrix_prime_lem_2 matrix_eq_zero_lem_168 hcomm
  rw [det_eq_of_matrix_zmod_lem_6 matrix_eq_zero_lem_168.1] at h_step_hyp_36490
  rw [det_eq_of_matrix_zmod_lem matrix_eq_zero_lem_168.1] at diff_det_eq_of_matrix_lem_6
  have hc := core_arithmetic_ne_zero_of_matrix_zmod_lem matrix_eq_zero_lem_168
  have matrix_linear_eq_lem_8896 := congrFun (congrFun h_step_hyp_36490 0) 0
  have artin_galois_ne_zero_lem_828 := congrFun (congrFun h_step_hyp_36490 1) 0
  simp at matrix_linear_eq_lem_8896 artin_galois_ne_zero_lem_828
  have hQ : 3 * x ^ 2 * y - J.det * y ^ 3 = 0 := artin_galois_ne_zero_lem_828.resolve_right hc
  rw [hQ, zero_mul, add_zero] at matrix_linear_eq_lem_8896
  by_cases hy : y = 0
  · subst hy
    have hx : x = 1 := by
      linear_combination (-x) * diff_det_eq_of_matrix_lem_6 + matrix_linear_eq_lem_8896
    simp [hx]
  · exfalso
    have hsq : J.det * y ^ 2 = 3 * x ^ 2 := by
      have : y * (3 * x ^ 2 - J.det * y ^ 2) = 0 := by linear_combination hQ
      linear_combination -(mul_eq_zero.1 this).resolve_left hy
    obtain ⟨ω, hω⟩ := zmod_eq_zero_of_prime_lem hp
    apply matrix_eq_zero_lem_168.2 ((2 * ω + 1) * x / y)
    field_simp
    linear_combination (4 * x ^ 2) * hω + hsq

end Arithmetic2.Variants.MatrixLinearNs12
