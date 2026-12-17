module
public import Proofs.Matrix.MatrixTraceZmodEq

@[expose] public section

namespace AuxNs3019.AuxNs273

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma aux_ne_zero_lem_727 {n : ℕ} (hn : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd hn hd) (by omega)

private lemma zmod_ne_zero_lem_8 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h := (Fact.out : p.Prime).two_le
  exact_mod_cast aux_ne_zero_lem_727 (p := p) (n := 2) (by norm_num) (by omega)

private lemma aux_eq_lem_6296 (aux_sym_5952 : AuxNs6298 J) : J 1 1 = -J 0 0 := by
  have h := aux_sym_5952.1
  rw [Matrix.trace_fin_two] at h
  linear_combination h

private lemma aux_ne_zero_lem_31 (aux_sym_5952 : AuxNs6298 J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h0
  apply aux_sym_5952.2 (J 0 0)
  rw [Matrix.det_fin_two, aux_eq_lem_6296 aux_sym_5952]
  linear_combination -h0

private lemma matrix_zmod_eq_zero_lem : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 :=
  Matrix.one_apply_ne (by decide)

private lemma matrix_zmod_eq_zero_lem_3 : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 :=
  Matrix.one_apply_ne (by decide)

theorem AuxNs6298.aux_lem_337 (aux_sym_5952 : AuxNs6298 J) (hp : p ≠ 2) :
    (1 + J).det ≠ 0 ∧ (1 + J).trace ≠ 0 ∧ ¬ matrixZmodDef_25 (1 + J) := by
  have h_step_11541 := aux_eq_lem_6296 aux_sym_5952
  refine ⟨?_, ?_, ?_⟩
  · have e : (1 + J).det = 1 ^ 2 + J.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, matrix_zmod_eq_zero_lem, matrix_zmod_eq_zero_lem_3, h_step_11541]
      ring
    rw [e]
    exact aux_sym_5952.2 1
  · have e : (1 + J).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, h_step_11541]
      ring
    rw [e]
    exact zmod_ne_zero_lem_8 hp
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, matrix_zmod_eq_zero_lem, smul_eq_mul, mul_zero,
      zero_add] at e
    exact aux_ne_zero_lem_31 aux_sym_5952 (by rw [e, zero_mul])

theorem AuxNs6298.matrix_trace_eq_zero_of_zmod_lem (aux_sym_5952 : AuxNs6298 J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : (α.adjugate * (1 + J)).trace = 0 := by
  have h_step_11541 := aux_eq_lem_6296 aux_sym_5952
  have aux_sym_6981 := congrFun (congrFun h 0) 0
  have h_step_39727 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, h_step_11541] at aux_sym_6981 h_step_39727
  have aux_sym_6778 : α 0 0 + α 1 1 = 0 := by
    have e : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination h_step_39727
    exact (mul_eq_zero.1 e).resolve_left (left_ne_zero_of_mul (aux_ne_zero_lem_31 aux_sym_5952))
  rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply_eq,
    matrix_zmod_eq_zero_lem, matrix_zmod_eq_zero_lem_3, h_step_11541, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination (1 + J 0 0) * aux_sym_6778 - aux_sym_6981

private lemma matrix_det_ne_zero_lem_42 (aux_sym_5952 : AuxNs6298 J) (h2 : (2 : ZMod p) ≠ 0) (t : ZMod p)
    (ht : t ≠ 0) (h1 : 1 + t ^ 2 * (J 0 1 * J 1 0) ≠ 0) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ matrixZmodDef_25 (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have h_step_11541 := aux_eq_lem_6296 aux_sym_5952
  have hbc := aux_ne_zero_lem_31 aux_sym_5952
  refine ⟨!![0, t * J 0 1; -(t * J 1 0), 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (!![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two_of]
      ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 ht) hbc
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h_step_11541] <;> ring
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        1 + t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two]
      simp
      ring
    rw [e]
    exact h1
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp
      norm_num
    rw [e]
    exact h2
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    have e1 : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = t * J 0 1 := by
      simp
    have e2 : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) 0 1 = 0 := by
      simp
    rw [e1, e2] at e
    exact mul_ne_zero ht (left_ne_zero_of_mul hbc) e
  · intro y
    rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, h_step_11541]
    ring

theorem AuxNs6298.matrix_det_ne_zero_lem_6 (aux_sym_5952 : AuxNs6298 J) (hp : 5 ≤ p) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ matrixZmodDef_25 (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_lem_8 (by omega)
  by_cases h1 : 1 + J 0 1 * J 1 0 = 0
  · refine matrix_det_ne_zero_lem_42 aux_sym_5952 h2 2 h2 ?_
    intro h0
    have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := aux_ne_zero_lem_727 (by norm_num) (by omega)
    apply h3
    push_cast
    linear_combination 4 * h1 - h0
  · exact matrix_det_ne_zero_lem_42 aux_sym_5952 h2 1 one_ne_zero (by rwa [one_pow, one_mul])

end AuxNs3019.AuxNs273
