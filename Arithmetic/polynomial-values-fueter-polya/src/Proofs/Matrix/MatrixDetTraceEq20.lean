module

public import Mathlib

@[expose] public section

namespace AuxNs3019

open scoped LinearAlgebra.Projectivization Matrix

private lemma matrix_det_eq_lem_26 {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K) :
    (G - Matrix.scalar (Fin 2) c).det = c ^ 2 - G.trace * c + G.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private lemma ne_zero_of_matrix_det_lem_16 {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K)
    (hc : c ^ 2 - G.trace * c + G.det = 0) : ∃ v ≠ 0, G *ᵥ v = c • v := by
  obtain ⟨v, aux_sym_6589, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((matrix_det_eq_lem_26 G c).trans hc)
  refine ⟨v, aux_sym_6589, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at h
  simpa [Matrix.scalar_apply, Matrix.smul_mulVec, Matrix.one_mulVec] using h

private lemma det_trace_eq_zero_of_matrix_lem {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K)
    {v : Fin 2 → K} (aux_sym_6589 : v ≠ 0) (h : G *ᵥ v = c • v) : c ^ 2 - G.trace * c + G.det = 0 := by
  rw [← matrix_det_eq_lem_26]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, aux_sym_6589, ?_⟩
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, h]

private lemma eq_of_matrix_det_lem_41 {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K)
    (hdisc : G.trace ^ 2 - 4 * G.det ≠ 0) (c : K) {u v : Fin 2 → K} (hu : u ≠ 0)
    (h_step_38913 : G *ᵥ u = c • u) (h_step_22868 : G *ᵥ v = c • v) : ∃ a : K, a • u = v := by
  have hu0 := congrFun h_step_38913 0
  have hu1 := congrFun h_step_38913 1
  have aux_sym_10642 := congrFun h_step_22868 0
  have hv1 := congrFun h_step_22868 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul] at hu0 hu1 aux_sym_10642 hv1
  have h_step_9400 : u 0 * v 1 - u 1 * v 0 = 0 := by
    by_contra aux_sym_8036
    have h_step_44196 : G 0 0 = c := by
      have : (G 0 0 - c) * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination v 1 * hu0 - u 1 * aux_sym_10642
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right aux_sym_8036)
    have aux_sym_3145 : G 0 1 = 0 := by
      have : G 0 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 0 * aux_sym_10642 - v 0 * hu0
      exact (mul_eq_zero.1 this).resolve_right aux_sym_8036
    have h_step_42554 : G 1 0 = 0 := by
      have : G 1 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination v 1 * hu1 - u 1 * hv1
      exact (mul_eq_zero.1 this).resolve_right aux_sym_8036
    have h_step_11541 : G 1 1 = c := by
      have : (G 1 1 - c) * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 0 * hv1 - v 0 * hu1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right aux_sym_8036)
    apply hdisc
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, h_step_44196, aux_sym_3145, h_step_42554, h_step_11541]
    ring
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨v 1 / u 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h_step_9400
    · simp [h1]
  · refine ⟨v 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -h_step_9400

theorem matrix_eq_of_det_trace_lem {K : Type*} [Field K] (g : GL (Fin 2) K)
    (aux_sym_5102 : ∃ z : K, z ^ 2 - Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) * z +
      (g : Matrix (Fin 2) (Fin 2) K).det = 0)
    (hdisc : Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ^ 2 -
      4 * (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0) :
    {x : ℙ K (Fin 2 → K) | Matrix.GeneralLinearGroup.toLin g • x = x}.ncard = 2 := by
  set G : Matrix (Fin 2) (Fin 2) K := (g : Matrix (Fin 2) (Fin 2) K)
  obtain ⟨z, hz⟩ := aux_sym_5102
  have hz' : (G.trace - z) ^ 2 - G.trace * (G.trace - z) + G.det = 0 := by
    linear_combination hz
  have aux_sym_8036 : z ≠ G.trace - z := by
    intro h
    apply hdisc
    linear_combination (2 * z - G.trace) * h - 4 * hz
  have hfix (v : Fin 2 → K) (aux_sym_6589 : v ≠ 0) :
      Matrix.GeneralLinearGroup.toLin g • Projectivization.mk K v aux_sym_6589 = Projectivization.mk K v aux_sym_6589 ↔
        ∃ c : K, G *ᵥ v = c • v := by
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact exists_congr fun c => eq_comm
  obtain ⟨u, hu, h_step_38913⟩ := ne_zero_of_matrix_det_lem_16 G z hz
  obtain ⟨w, hw, h_step_4985⟩ := ne_zero_of_matrix_det_lem_16 G _ hz'
  have h_step_10179 : {x : ℙ K (Fin 2 → K) | Matrix.GeneralLinearGroup.toLin g • x = x} =
      {Projectivization.mk K u hu, Projectivization.mk K w hw} := by
    ext x
    induction x using Projectivization.ind with
    | h v aux_sym_6589 =>
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hfix,
        Projectivization.mk_eq_mk_iff']
      constructor
      · rintro ⟨c, hc⟩
        have : (c - z) * (c - (G.trace - z)) = 0 := by
          linear_combination det_trace_eq_zero_of_matrix_lem G c aux_sym_6589 hc - hz
        rcases mul_eq_zero.1 this with h | h
        · rw [sub_eq_zero.1 h] at hc
          exact Or.inl (eq_of_matrix_det_lem_41 G hdisc z hu h_step_38913 hc)
        · rw [sub_eq_zero.1 h] at hc
          exact Or.inr (eq_of_matrix_det_lem_41 G hdisc _ hw h_step_4985 hc)
      · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · exact ⟨z, by rw [Matrix.mulVec_smul, h_step_38913, smul_comm]⟩
        · exact ⟨_, by rw [Matrix.mulVec_smul, h_step_4985, smul_comm]⟩
  rw [h_step_10179, Set.ncard_pair]
  rw [Ne, Projectivization.mk_eq_mk_iff']
  rintro ⟨a, rfl⟩
  apply aux_sym_8036
  have h := h_step_38913
  rw [Matrix.mulVec_smul, h_step_4985, smul_comm, ← sub_eq_zero, ← sub_smul] at h
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hu)).symm

end AuxNs3019
