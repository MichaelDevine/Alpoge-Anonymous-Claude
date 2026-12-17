module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField22

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Matrix

private lemma eq_zero_of_matrix_det_lem_9 {p : ℕ} [Fact p.Prime]
    {J N : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J) (hc : N * J = J * N)
    (hd : N.det = 0) : N = 0 := by
  obtain ⟨aux_sym_6778, hns⟩ := aux_sym_5952
  rw [Matrix.trace_fin_two] at aux_sym_6778
  rw [Matrix.det_fin_two] at hd
  have h_step_11957 : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have h_step_11541 : J 1 1 = -J 0 0 := by linear_combination aux_sym_6778
  have h_step_25428 : J 1 0 ≠ 0 := by
    intro h0
    apply hns (J 0 0)
    rw [h_step_11957, h_step_11541, h0]
    ring
  have aux_sym_10327 := congrFun (congrFun hc 1) 0
  have aux_sym_6981 := congrFun (congrFun hc 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at aux_sym_10327 aux_sym_6981
  rw [h_step_11541] at aux_sym_10327
  have hsq : (J 1 0 * N 0 0 - J 0 0 * N 1 0) ^ 2 + J.det * N 1 0 ^ 2 = 0 := by
    rw [h_step_11957, h_step_11541]
    linear_combination (J 1 0) ^ 2 * hd - (J 1 0 * N 0 0) * aux_sym_10327 + (J 1 0 * N 1 0) * aux_sym_6981
  have h_step_38399 : N 1 0 = 0 := by
    by_contra hn
    apply hns ((J 1 0 * N 0 0 - J 0 0 * N 1 0) / N 1 0)
    rw [div_pow]
    field_simp
    linear_combination hsq
  rw [h_step_38399] at hsq aux_sym_10327 aux_sym_6981
  have h_step_45350 : N 0 0 = 0 := by
    have : (J 1 0 * N 0 0) ^ 2 = 0 := by linear_combination hsq
    exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)).resolve_left h_step_25428
  have h_step_14220 : N 0 1 = 0 := by
    have : J 1 0 * N 0 1 = 0 := by linear_combination aux_sym_6981
    exact (mul_eq_zero.mp this).resolve_left h_step_25428
  have h_step_27025 : N 1 1 = 0 := by
    have : J 1 0 * N 1 1 = 0 := by linear_combination aux_sym_10327 + J 1 0 * h_step_45350
    exact (mul_eq_zero.mp this).resolve_left h_step_25428
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_step_45350, h_step_14220, h_step_38399, h_step_27025]

private lemma eq_of_matrix_zmod_lem_74 {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (aux_sym_5952 : AuxNs6298 J) (hc : g * J = J * g) (hg : g ^ p = 1) : g = 1 := by
  have h_step_7475 : (g - 1) * J = J * (g - 1) := by rw [sub_mul, mul_sub, hc, one_mul, mul_one]
  have aux_sym_5406 : (g - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right g), hg, one_pow, sub_self]
  have aux_sym_6395 : (g - 1).det = 0 := by
    have := congrArg Matrix.det aux_sym_5406
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp this
  exact sub_eq_zero.mp (eq_zero_of_matrix_det_lem_9 aux_sym_5952 h_step_7475 aux_sym_6395)

private lemma eq_of_matrix_zmod_lem_3 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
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

theorem aux_lem_31206 : matrixZmodPrimeDef_21 := by
  intro p _ hp2 J g aux_sym_5952 h_step_31856 hg
  rcases h_step_31856 with hc | ha
  · exact eq_of_matrix_zmod_lem_74 aux_sym_5952 hc hg
  · have hc := eq_of_matrix_zmod_lem_3 hp2 ha hg
    have h2 : (2 : ZMod p) • (J * g) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hc]
      rw [ha, neg_add_cancel]
    have htwo : (2 : ZMod p) ≠ 0 := by
      have := ZMod.prime_ne_zero p 2 hp2
      simpa using this
    have h_step_34109 : J * g = 0 := (smul_eq_zero.mp h2).resolve_left htwo
    have h_step_27745 : J.det ≠ 0 := by simpa using aux_sym_5952.2 0
    have h_step_43954 : g.det = 0 := by
      have := congrArg Matrix.det h_step_34109
      rw [Matrix.det_mul, Matrix.det_zero] at this
      exact (mul_eq_zero.mp this).resolve_left h_step_27745
    have := congrArg Matrix.det hg
    rw [Matrix.det_pow, h_step_43954, zero_pow (Fact.out : p.Prime).ne_zero, Matrix.det_one] at this
    exact absurd this zero_ne_one

end aux_sym_5167.AuxNs105.aux_sym_66
