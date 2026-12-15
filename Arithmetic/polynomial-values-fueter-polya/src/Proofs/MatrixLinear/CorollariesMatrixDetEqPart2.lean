module

public import Mathlib

@[expose] public section

namespace Corollaries

open scoped LinearAlgebra.Projectivization Matrix

private lemma matrix_det_eq_lem_70 {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K) :
    (G - Matrix.scalar (Fin 2) c).det = c ^ 2 - G.trace * c + G.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private lemma matrix_linear_exists_of_matrix_det_lem_16 {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K)
    (hc : c ^ 2 - G.trace * c + G.det = 0) : ∃ v ≠ 0, G *ᵥ v = c • v := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((matrix_det_eq_lem_70 G c).trans hc)
  refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at h
  simpa [Matrix.scalar_apply, Matrix.smul_mulVec, Matrix.one_mulVec] using h

private lemma det_eq_zero_of_matrix_lem {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K)
    {v : Fin 2 → K} (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : G *ᵥ v = c • v) : c ^ 2 - G.trace * c + G.det = 0 := by
  rw [← matrix_det_eq_lem_70]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, h]

private lemma matrix_linear_eq_of_matrix_det_lem_70 {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K)
    (hdisc : G.trace ^ 2 - 4 * G.det ≠ 0) (c : K) {u v : Fin 2 → K} (hu : u ≠ 0)
    (h_det_hyp_70 : G *ᵥ u = c • u) (h_step_hyp_25874 : G *ᵥ v = c • v) : ∃ a : K, a • u = v := by
  have hu0 := congrFun h_det_hyp_70 0
  have hu1 := congrFun h_det_hyp_70 1
  have abs_sum_le_lem_246 := congrFun h_step_hyp_25874 0
  have hv1 := congrFun h_step_hyp_25874 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul] at hu0 hu1 abs_sum_le_lem_246 hv1
  have h_step_hyp_10702 : u 0 * v 1 - u 1 * v 0 = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have h_step_hyp_49946 : G 0 0 = c := by
      have : (G 0 0 - c) * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination v 1 * hu0 - u 1 * abs_sum_le_lem_246
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right coeff_ne_zero_of_val_lem)
    have matrix_linear_le_lem_662 : G 0 1 = 0 := by
      have : G 0 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 0 * abs_sum_le_lem_246 - v 0 * hu0
      exact (mul_eq_zero.1 this).resolve_right coeff_ne_zero_of_val_lem
    have h_step_hyp_48100 : G 1 0 = 0 := by
      have : G 1 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination v 1 * hu1 - u 1 * hv1
      exact (mul_eq_zero.1 this).resolve_right coeff_ne_zero_of_val_lem
    have h_step_hyp_13094 : G 1 1 = c := by
      have : (G 1 1 - c) * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 0 * hv1 - v 0 * hu1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right coeff_ne_zero_of_val_lem)
    apply hdisc
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, h_step_hyp_49946, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_13094]
    ring
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨v 1 / u 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h_step_hyp_10702
    · simp [h1]
  · refine ⟨v 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -h_step_hyp_10702

theorem matrix_ncard_eq_of_det_lem {K : Type*} [Field K] (g : GL (Fin 2) K)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∃ z : K, z ^ 2 - Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) * z +
      (g : Matrix (Fin 2) (Fin 2) K).det = 0)
    (hdisc : Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ^ 2 -
      4 * (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0) :
    {x : ℙ K (Fin 2 → K) | Matrix.GeneralLinearGroup.toLin g • x = x}.ncard = 2 := by
  set G : Matrix (Fin 2) (Fin 2) K := (g : Matrix (Fin 2) (Fin 2) K)
  obtain ⟨z, hz⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138
  have hz' : (G.trace - z) ^ 2 - G.trace * (G.trace - z) + G.det = 0 := by
    linear_combination hz
  have coeff_ne_zero_of_val_lem : z ≠ G.trace - z := by
    intro h
    apply hdisc
    linear_combination (2 * z - G.trace) * h - 4 * hz
  have hfix (v : Fin 2 → K) (core_arithmetic_eq_lem_15176 : v ≠ 0) :
      Matrix.GeneralLinearGroup.toLin g • Projectivization.mk K v core_arithmetic_eq_lem_15176 = Projectivization.mk K v core_arithmetic_eq_lem_15176 ↔
        ∃ c : K, G *ᵥ v = c • v := by
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact exists_congr fun c => eq_comm
  obtain ⟨u, hu, h_det_hyp_70⟩ := matrix_linear_exists_of_matrix_det_lem_16 G z hz
  obtain ⟨w, hw, h_eq_hyp_838⟩ := matrix_linear_exists_of_matrix_det_lem_16 G _ hz'
  have h_closed_hyp_32 : {x : ℙ K (Fin 2 → K) | Matrix.GeneralLinearGroup.toLin g • x = x} =
      {Projectivization.mk K u hu, Projectivization.mk K w hw} := by
    ext x
    induction x using Projectivization.ind with
    | h v core_arithmetic_eq_lem_15176 =>
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hfix,
        Projectivization.mk_eq_mk_iff']
      constructor
      · rintro ⟨c, hc⟩
        have : (c - z) * (c - (G.trace - z)) = 0 := by
          linear_combination det_eq_zero_of_matrix_lem G c core_arithmetic_eq_lem_15176 hc - hz
        rcases mul_eq_zero.1 this with h | h
        · rw [sub_eq_zero.1 h] at hc
          exact Or.inl (matrix_linear_eq_of_matrix_det_lem_70 G hdisc z hu h_det_hyp_70 hc)
        · rw [sub_eq_zero.1 h] at hc
          exact Or.inr (matrix_linear_eq_of_matrix_det_lem_70 G hdisc _ hw h_eq_hyp_838 hc)
      · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · exact ⟨z, by rw [Matrix.mulVec_smul, h_det_hyp_70, smul_comm]⟩
        · exact ⟨_, by rw [Matrix.mulVec_smul, h_eq_hyp_838, smul_comm]⟩
  rw [h_closed_hyp_32, Set.ncard_pair]
  rw [Ne, Projectivization.mk_eq_mk_iff']
  rintro ⟨a, rfl⟩
  apply coeff_ne_zero_of_val_lem
  have h := h_det_hyp_70
  rw [Matrix.mulVec_smul, h_eq_hyp_838, smul_comm, ← sub_eq_zero, ← sub_smul] at h
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hu)).symm

end Corollaries
