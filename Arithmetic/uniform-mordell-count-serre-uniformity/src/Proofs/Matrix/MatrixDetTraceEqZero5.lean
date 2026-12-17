module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField22

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Matrix

private lemma zmod_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard
  refine ⟨u, ?_⟩
  have h_step_32201 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have aux_sym_8036 : (u : ZMod p) ≠ 1 := by
    intro h
    rw [Units.val_eq_one.1 h, orderOf_one] at hu
    norm_num at hu
  have aux_sym_8200 : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination h_step_32201
  rcases mul_eq_zero.1 aux_sym_8200 with h | h
  · exact absurd (sub_eq_zero.1 h) aux_sym_8036
  · exact h

private lemma ne_zero_of_matrix_zmod_lem_3 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J) :
    J 1 0 ≠ 0 := by
  intro hc
  have aux_sym_6778 : J 1 1 = -J 0 0 := by
    have := aux_sym_5952.1
    rw [trace_fin_two] at this
    linear_combination this
  apply aux_sym_5952.2 (J 0 0)
  rw [det_fin_two, hc, aux_sym_6778]
  ring

private lemma zmod_eq_of_matrix_prime_lem {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J)
    (hcomm : g * J = J * g) : ∃ x y : ZMod p, g = x • 1 + y • J := by
  have hc := ne_zero_of_matrix_zmod_lem_3 aux_sym_5952
  have aux_sym_6778 : J 1 1 = -J 0 0 := by
    have := aux_sym_5952.1
    rw [trace_fin_two] at this
    linear_combination this
  have aux_sym_6981 := congrFun (congrFun hcomm 0) 0
  have aux_sym_10327 := congrFun (congrFun hcomm 1) 0
  simp only [mul_apply, Fin.sum_univ_two] at aux_sym_6981 aux_sym_10327
  refine ⟨g 0 0 - J 0 0 * (g 1 0 / J 1 0), g 1 0 / J 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · ring
  · linear_combination aux_sym_6981
  · linear_combination aux_sym_10327

private lemma matrix_det_eq_of_trace_lem_2 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_6778 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have h_step_11541 : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at aux_sym_6778
    linear_combination aux_sym_6778
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, det_fin_two, h_step_11541] <;> ring

private lemma det_eq_of_matrix_trace_lem {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_6778 : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J).det = x ^ 2 + J.det * y ^ 2 := by
  have h_step_11541 : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at aux_sym_6778
    linear_combination aux_sym_6778
  simp [det_fin_two, h_step_11541]
  ring

private lemma det_of_matrix_trace_lem {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_6778 : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J) ^ 3 =
      (x ^ 3 - 3 * J.det * x * y ^ 2) • 1 + (3 * x ^ 2 * y - J.det * y ^ 3) • J := by
  have h_step_16957 := matrix_det_eq_of_trace_lem_2 aux_sym_6778
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul, smul_smul, h_step_16957, mul_assoc]
  module

theorem aux_lem_1932 : matrixDetZmodDef_3 := by
  intro p _ hp J g aux_sym_5952 aux_sym_6395 h_step_56076 h_step_32201
  have hcomm : g * J = J * g := by
    rcases h_step_56076 with h | h
    · exact h
    have hsq : g ^ 2 * J = J * g ^ 2 := by
      rw [pow_two, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]
    have hg : g = g ^ 2 * g ^ 2 := by
      rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, h_step_32201, one_mul]
    rw [hg, mul_assoc, hsq, ← mul_assoc, hsq, mul_assoc]
  obtain ⟨x, y, rfl⟩ := zmod_eq_of_matrix_prime_lem aux_sym_5952 hcomm
  rw [det_of_matrix_trace_lem aux_sym_5952.1] at h_step_32201
  rw [det_eq_of_matrix_trace_lem aux_sym_5952.1] at aux_sym_6395
  have hc := ne_zero_of_matrix_zmod_lem_3 aux_sym_5952
  have aux_sym_6981 := congrFun (congrFun h_step_32201 0) 0
  have aux_sym_10327 := congrFun (congrFun h_step_32201 1) 0
  simp at aux_sym_6981 aux_sym_10327
  have hQ : 3 * x ^ 2 * y - J.det * y ^ 3 = 0 := aux_sym_10327.resolve_right hc
  rw [hQ, zero_mul, add_zero] at aux_sym_6981
  by_cases hy : y = 0
  · subst hy
    have hx : x = 1 := by
      linear_combination (-x) * aux_sym_6395 + aux_sym_6981
    simp [hx]
  · exfalso
    have hsq : J.det * y ^ 2 = 3 * x ^ 2 := by
      have : y * (3 * x ^ 2 - J.det * y ^ 2) = 0 := by linear_combination hQ
      linear_combination -(mul_eq_zero.1 this).resolve_left hy
    obtain ⟨ω, hω⟩ := zmod_eq_zero_of_prime_lem hp
    apply aux_sym_5952.2 ((2 * ω + 1) * x / y)
    field_simp
    linear_combination (4 * x ^ 2) * hω + hsq

end aux_sym_5167.AuxNs105.aux_sym_66
