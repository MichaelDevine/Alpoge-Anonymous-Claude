module

public import Mathlib

@[expose] public section

namespace AuxNs3019

private theorem det_trace_eq_of_matrix_lem_5 {R : Type*} [CommRing R]
    (N : Matrix (Fin 2) (Fin 2) R) : N * N = N.trace • N - N.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.det_fin_two, Matrix.trace_fin_two, Fin.sum_univ_two] <;> ring

private theorem eq_of_matrix_lem_666 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {N : Matrix n n R} (hN : N * N = 0) (s : R) (m : ℕ) :
    (s • 1 + N) ^ (m + 1) = s ^ (m + 1) • 1 + ((m + 1 : R) * s ^ m) • N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hN,
      smul_zero, add_zero]
    push_cast
    module

private theorem eq_zero_of_matrix_lem_48 {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n]
    {N : Matrix n n K} (hN : N * N = 0) (aux_sym_6804 : N ≠ 0) {s c : K} (hc : c ≠ 0) {m : ℕ}
    (h : (s • 1 + N) ^ (m + 1) = c • 1) : ((m + 1 : ℕ) : K) = 0 := by
  rw [eq_of_matrix_lem_666 hN] at h
  have aux_sym_9897 : s ^ (m + 1) = c := by
    have h' := congrArg (· * N) h
    simp only [add_mul, smul_mul_assoc, Matrix.one_mul, hN, smul_zero, add_zero] at h'
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h'
    exact sub_eq_zero.mp (h'.resolve_right aux_sym_6804)
  have hs : s ≠ 0 := by
    rintro rfl
    simp at aux_sym_9897
    exact hc aux_sym_9897.symm
  rw [aux_sym_9897, add_eq_left, smul_eq_zero] at h
  push_cast
  exact (mul_eq_zero.mp (h.resolve_right aux_sym_6804)).resolve_right (pow_ne_zero _ hs)

variable {p : ℕ} [Fact p.Prime]

theorem matrix_det_ne_zero_of_subgroup_lem_2 {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) (hp : ¬ p ∣ orderOf g) :
    (2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) •
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).det ≠ 0 := by
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (↑g : Matrix (Fin 2) (Fin 2) (ZMod p)) with hM
  intro aux_sym_6395
  have aux_sym_5406 : M ^ orderOf g = 1 := by
    rw [hM, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  obtain ⟨m, hm⟩ : ∃ m, orderOf g = m + 1 := Nat.exists_eq_succ_of_ne_zero (orderOf_pos g).ne'
  have hk : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, ← hm]
    exact hp
  rw [hm] at aux_sym_5406
  have h_step_31723 : ∀ c : ZMod p, M ≠ c • 1 := by
    intro c hc
    apply hg
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    exact ⟨c, by rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]; exact hc.symm⟩
  rw [two_nsmul, ← two_smul (ZMod p) M] at aux_sym_6395
  by_cases h2 : (2 : ZMod p) = 0
  · have hp2 : p = 2 := by
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at h2'
      exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2'
    have hsq : M.det ^ 2 = M.det := by
      rw [← congrArg (M.det ^ ·) hp2]
      exact ZMod.pow_card M.det
    have ht : M 0 0 + M 1 1 = 0 := by
      rw [Matrix.det_fin_two] at aux_sym_6395
      simp only [Matrix.trace_fin_two, Fin.isValue, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul,
        Matrix.one_apply_eq, mul_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
        mul_zero, sub_zero, one_ne_zero] at aux_sym_6395
      have : (M 0 0 + M 1 1) ^ 2 = 0 := by
        linear_combination aux_sym_6395 + (M 0 0 ^ 2 + M 1 1 ^ 2 + 2 * M 0 1 * M 1 0) * h2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    set N := M - M.det • 1 with hN
    have hNN : N * N = 0 := by
      rw [det_trace_eq_of_matrix_lem_5]
      have aux_sym_6778 : N.trace = 0 := by
        simp [hN, Matrix.trace_fin_two]
        linear_combination ht - M.det * h2
      have hdt : N.det = 0 := by
        rw [Matrix.det_fin_two] at hsq ⊢
        simp [hN, Matrix.det_fin_two]
        linear_combination (-(M 0 0 * M 1 1 - M 0 1 * M 1 0)) * ht +
          (M 0 0 * M 1 1 - M 0 1 * M 1 0) * h2 + hsq
      simp [aux_sym_6778, hdt]
    have aux_sym_6804 : N ≠ 0 := fun h0 => h_step_31723 M.det (sub_eq_zero.mp h0)
    refine hk (eq_zero_of_matrix_lem_48 hNN aux_sym_6804 one_ne_zero (s := M.det) ?_)
    rw [hN, add_sub_cancel, aux_sym_5406, one_smul]
  · set N := (2 : ZMod p) • M - M.trace • 1 with hN
    have hNN : N * N = 0 := by
      rw [det_trace_eq_of_matrix_lem_5, aux_sym_6395]
      have aux_sym_6778 : N.trace = 0 := by
        simp [hN, Matrix.trace_smul]
        ring
      simp [aux_sym_6778]
    have aux_sym_6804 : N ≠ 0 := by
      intro h0
      apply h_step_31723 ((2 : ZMod p)⁻¹ * M.trace)
      rw [← smul_smul, ← sub_eq_zero.mp h0, smul_smul, inv_mul_cancel₀ h2, one_smul]
    refine hk (eq_zero_of_matrix_lem_48 hNN aux_sym_6804 (pow_ne_zero (m + 1) h2)
      (s := M.trace) ?_)
    rw [hN, add_sub_cancel, smul_pow, aux_sym_5406]

end AuxNs3019
