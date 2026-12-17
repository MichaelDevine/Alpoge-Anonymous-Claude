module
public import Proofs.Matrix.MatrixDetTrace26

public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Matrix
open scoped MatrixGroups

namespace AuxNs4301

variable {p : ℕ} [Fact p.Prime]

theorem aux_eq_lem_1840 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodFinsetDef_7 J) : ∃ s : ZMod p, s * s = 1 ∧ g.1 * J = s • (J * g.1) := by
  simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exact ⟨1, one_mul 1, by rw [h, one_smul]⟩
  · exact ⟨-1, by ring, by rw [h, neg_smul, one_smul]⟩

theorem matrix_eq_of_det_zmod_lem_2 {J A : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (hs : s * s = 1)
    (hA : A.det = 1) (h : A * J = s • (J * A)) : A.adjugate * J = s • (J * A.adjugate) := by
  have h1 : A.adjugate * A = 1 := by rw [adjugate_mul, hA, one_smul]
  have h2 : A * A.adjugate = 1 := by rw [mul_adjugate, hA, one_smul]
  have h_step_46070 : J * A = s • (A * J) := by rw [h, smul_smul, hs, one_smul]
  calc A.adjugate * J = A.adjugate * (J * A) * A.adjugate := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
    _ = s • (J * A.adjugate) := by
        rw [h_step_46070, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem matrix_eq_of_det_zmod_lem {J A B : Matrix (Fin 2) (Fin 2) (ZMod p)} {s s' : ZMod p}
    (hs : s * s = 1) (hA : A.det = 1) (h_step_37372 : A * J = s • (J * A)) (h_step_29197 : B * J = s' • (J * B)) :
    A.adjugate * B * J = (s * s') • (J * (A.adjugate * B)) := by
  rw [Matrix.mul_assoc, h_step_29197, Matrix.mul_smul, ← Matrix.mul_assoc, matrix_eq_of_det_zmod_lem_2 hs hA h_step_37372,
    Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm s' s]

theorem eq_zero_of_matrix_det_lem_15 (hp : p ≠ 2) {J H : Matrix (Fin 2) (Fin 2) (ZMod p)} {σ : ZMod p}
    (hσ : σ * σ = 1) (aux_sym_6778 : J.trace = 0) (aux_sym_6395 : J.det ≠ 0) (aux_sym_6981 : H 0 0 = 1) (aux_sym_10327 : H 1 0 = 0)
    (h_step_19138 : H 1 1 = 1) (h_step_55315 : H * J = σ • (J * H)) : H 0 1 = 0 := by
  have two : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)
  rw [trace_fin_two] at aux_sym_6778
  rw [det_fin_two] at aux_sym_6395
  have h_step_19920 := congrFun (congrFun h_step_55315 0) 0
  have h_step_37428 := congrFun (congrFun h_step_55315 0) 1
  have h_step_7576 := congrFun (congrFun h_step_55315 1) 0
  simp only [mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, aux_sym_6981, aux_sym_10327, h_step_19138] at h_step_19920 h_step_37428 h_step_7576
  by_contra ht
  apply aux_sym_6395
  rcases mul_self_eq_one_iff.mp hσ with rfl | rfl
  · have hc : J 1 0 = 0 := by
      have : H 0 1 * J 1 0 = 0 := by linear_combination h_step_19920
      exact (mul_eq_zero.mp this).resolve_left ht
    have ha : J 0 0 = 0 := by
      have : (2 * H 0 1) * J 0 0 = 0 := by linear_combination -h_step_37428 + H 0 1 * aux_sym_6778
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two ht)
    rw [ha, hc]; ring
  · have hc : J 1 0 = 0 := by
      have : 2 * J 1 0 = 0 := by linear_combination h_step_7576
      exact (mul_eq_zero.mp this).resolve_left two
    have ha : J 0 0 = 0 := by
      have : 2 * J 0 0 = 0 := by linear_combination h_step_19920 - H 0 1 * hc
      exact (mul_eq_zero.mp this).resolve_left two
    rw [ha, hc]; ring

end AuxNs4301

open AuxNs4301 in
theorem aux_lem_3151 : AuxNs4301 := by
  intro p _ hp J aux_sym_6778 aux_sym_6395 g hg g' hg' h_step_44196 h_step_42554
  obtain ⟨s, hs, h_step_31856⟩ := aux_eq_lem_1840 hg
  obtain ⟨s', hs', h_step_42799⟩ := aux_eq_lem_1840 hg'
  have hA : g.1.det = 1 := g.2
  have hB : g'.1.det = 1 := g'.2
  have h_step_55315 := matrix_eq_of_det_zmod_lem hs hA h_step_31856 h_step_42799
  have hσ : (s * s') * (s * s') = 1 := by linear_combination (s' * s') * hs + hs'
  have hA' := hA
  have hB' := hB
  rw [det_fin_two] at hA' hB'
  have aux_sym_6981 : (g.1.adjugate * g'.1) 0 0 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hA' + g.1 0 1 * h_step_42554 - g.1 1 1 * h_step_44196
  have aux_sym_10327 : (g.1.adjugate * g'.1) 1 0 = 0 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination g.1 1 0 * h_step_44196 - g.1 0 0 * h_step_42554
  have h_step_19138 : (g.1.adjugate * g'.1) 1 1 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hB' + g'.1 1 1 * h_step_44196 - g'.1 0 1 * h_step_42554
  have h_step_39727 := eq_zero_of_matrix_det_lem_15 hp hσ aux_sym_6778 aux_sym_6395 aux_sym_6981 aux_sym_10327 h_step_19138 h_step_55315
  have hH : g.1.adjugate * g'.1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [aux_sym_6981, h_step_39727, aux_sym_10327, h_step_19138]
  apply Subtype.ext
  calc g.1 = g.1 * (g.1.adjugate * g'.1) := by rw [hH, Matrix.mul_one]
    _ = g'.1 := by rw [← Matrix.mul_assoc, mul_adjugate, hA, one_smul, Matrix.one_mul]

end aux_sym_5167.AuxNs105.aux_sym_66
