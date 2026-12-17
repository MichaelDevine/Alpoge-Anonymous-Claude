import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Convex.ConvexMatrixDetIff
import Proofs.General.AuxLemmas228
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs180
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

lemma trace_eq_zero_lem_10 {g : ℕ} (J W : AuxNs196 g ℝ) (aux_sym_5952 : J * J = -1)
    (hW : J * W = -(W * J)) : W.trace = 0 := by
  have h1 : (W * J * J).trace = -W.trace := by
    rw [Matrix.mul_assoc, aux_sym_5952, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  have h2 : (W * J * J).trace = W.trace := by
    rw [Matrix.trace_mul_comm (W * J) J, ← Matrix.mul_assoc, hW, Matrix.neg_mul,
      Matrix.mul_assoc, aux_sym_5952, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  linarith

lemma trace_lt_of_matrix_lem {n : Type} [Fintype n] [DecidableEq n]
    (Z P : Matrix n n ℝ) (hP : P.PosDef) (aux_sym_5944 : Z ≠ 0) : 0 < (Z * P * Zᵀ).trace := by
  have key : ∀ i, (Z * P * Zᵀ).diag i = Z i ⬝ᵥ (P *ᵥ Z i) := fun i => by
    simp [Matrix.diag, Matrix.mul_mul_apply]
  obtain ⟨i, hi⟩ : ∃ i, Z i ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_5944 (funext h)
  unfold Matrix.trace
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · rw [key]
    by_cases hj : Z j = 0
    · simp [hj]
    · simpa using (hP.dotProduct_mulVec_pos hj).le
  · rw [key]
    simpa using hP.dotProduct_mulVec_pos hi

open scoped MatrixOrder in
lemma trace_lt_lem_4 {g : ℕ} (Q Y P : AuxNs196 g ℝ) (hQ : Q.PosDef) (hP : P.PosDef)
    (h_step_53018 : Q * Y = Yᵀ * Q) (hY : Y ≠ 0) : 0 < (Y * Y * (P * Q)).trace := by
  obtain ⟨C, hC⟩ : ∃ C : AuxNs196 g ℝ, Q = Cᵀ * C := by
    refine ⟨CFC.sqrt Q, ?_⟩
    have h0 : 0 ≤ Q := hQ.posSemidef.nonneg
    have hs : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
      have := (CFC.sqrt_nonneg Q).posSemidef.isHermitian
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    rw [hs, CFC.sqrt_mul_sqrt_self Q h0]
  have h_step_29497 : C * Y ≠ 0 := by
    intro h
    apply hY
    have h_step_9802 : Q * Y = 0 := by rw [hC, Matrix.mul_assoc, h, Matrix.mul_zero]
    have hu := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
    calc Y = Q⁻¹ * Q * Y := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, h_step_9802, Matrix.mul_zero]
  have e : (Y * Y * (P * Q)).trace = (C * Y * P * (C * Y)ᵀ).trace := by
    rw [show Y * Y * (P * Q) = (Y * Y * P) * Q by noncomm_ring,
      Matrix.trace_mul_comm (Y * Y * P) Q,
      show Q * (Y * Y * P) = (Q * Y) * Y * P by noncomm_ring, h_step_53018, hC, Matrix.transpose_mul,
      show Yᵀ * (Cᵀ * C) * Y * P = (Yᵀ * Cᵀ) * (C * Y * P) by noncomm_ring,
      Matrix.trace_mul_comm (Yᵀ * Cᵀ) (C * Y * P)]
  rw [e]
  exact trace_lt_of_matrix_lem (C * Y) P hP h_step_29497

lemma trace_eq_lem_4 {g : ℕ} (J₀ J Y N : AuxNs196 g ℝ) (hJ₀ : J₀ * J₀ = -1)
    (hanti : J₀ * Y + Y * J₀ = 0) (hrel : J * (1 + Y) = (1 + Y) * J₀)
    (hMN : (1 - Y * Y) * N = 1) (hNM : N * (1 - Y * Y) = 1) :
    -(J₀ * J).trace = (2 * g : ℝ) + 2 * (Y * Y * N).trace := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have h_step_5209 : J₀ * (Y * Y) = Y * Y * J₀ := by
    calc J₀ * (Y * Y) = J₀ * Y * Y := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * Y := by rw [hJY]
      _ = -(Y * (J₀ * Y)) := by noncomm_ring
      _ = -(Y * -(Y * J₀)) := by rw [hJY]
      _ = Y * Y * J₀ := by noncomm_ring
  have h_step_6228 : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    calc J₀ * (1 - Y * Y) = J₀ - J₀ * (Y * Y) := by noncomm_ring
      _ = J₀ - Y * Y * J₀ := by rw [h_step_5209]
      _ = (1 - Y * Y) * J₀ := by noncomm_ring
  have h_step_20789 : J₀ * N = N * J₀ := by
    calc J₀ * N = (N * (1 - Y * Y)) * J₀ * N := by rw [hNM, Matrix.one_mul]
      _ = N * ((1 - Y * Y) * J₀) * N := by noncomm_ring
      _ = N * (J₀ * (1 - Y * Y)) * N := by rw [h_step_6228]
      _ = N * J₀ * ((1 - Y * Y) * N) := by noncomm_ring
      _ = N * J₀ := by rw [hMN, Matrix.mul_one]
  have aux_sym_5952 : J = (1 + Y) * J₀ * (1 - Y) * N := by
    calc J = J * ((1 - Y * Y) * N) := by rw [hMN, Matrix.mul_one]
      _ = J * (1 + Y) * (1 - Y) * N := by noncomm_ring
      _ = (1 + Y) * J₀ * (1 - Y) * N := by rw [hrel]
  have h_step_50532 : J₀ * (1 + Y) = (1 - Y) * J₀ := by
    calc J₀ * (1 + Y) = J₀ + (J₀ * Y + Y * J₀) - Y * J₀ := by noncomm_ring
      _ = (1 - Y) * J₀ := by rw [hanti]; noncomm_ring
  have key : J₀ * J = -((1 - Y * Y) * N + Y * Y * N + Y * Y * N - Y * N - Y * N) := by
    rw [aux_sym_5952]
    calc J₀ * ((1 + Y) * J₀ * (1 - Y) * N) = (J₀ * (1 + Y)) * J₀ * (1 - Y) * N := by noncomm_ring
      _ = (1 - Y) * (J₀ * J₀) * (1 - Y) * N := by rw [h_step_50532]; noncomm_ring
      _ = _ := by rw [hJ₀]; noncomm_ring
  have h_step_11863 : (Y * N).trace = 0 := by
    refine trace_eq_zero_lem_10 J₀ (Y * N) hJ₀ ?_
    calc J₀ * (Y * N) = (J₀ * Y) * N := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * N := by rw [hJY]
      _ = -(Y * (J₀ * N)) := by noncomm_ring
      _ = -(Y * (N * J₀)) := by rw [h_step_20789]
      _ = -(Y * N * J₀) := by noncomm_ring
  rw [key, Matrix.trace_neg, neg_neg, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, hMN, Matrix.trace_one, h_step_11863]
  simp only [Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

lemma trace_lt_lem_8 {g : ℕ} (τ₀ τ : aux_sym_3628 g) (h₀ : τ₀ ∈ aux_sym_5808 g) (h : τ ∈ aux_sym_5808 g)
    (aux_sym_8036 : τ ≠ τ₀) : (2 * g : ℝ) < -(aux_sym_822 τ₀ * aux_sym_822 τ).trace := by
  obtain ⟨h_step_19117, h_step_33173, h_step_17925, -⟩ := aux_lem_3374 g τ₀ h₀
  obtain ⟨h_step_43848, h_step_25389, h_step_31544, -⟩ := aux_lem_2932 g τ₀ h₀
  obtain ⟨h_step_53367, h_step_5421, h_step_38679, -⟩ := (aux_lem_18853 g).1 τ₀ h₀
  have aux_sym_4289 : co τ₀ τ ∈ aux_sym_8326 τ₀ := (h_step_19117 τ h).1
  have hus : auxDef_12087 τ₀ (co τ₀ τ) = τ := (h_step_19117 τ h).2
  obtain ⟨h_step_3261, h_step_24843⟩ := h_step_43848 (co τ₀ τ) aux_sym_4289.1
  obtain ⟨hrel, hR⟩ := h_step_31544 (co τ₀ τ) aux_sym_4289
  rw [hus] at hrel
  unfold aux_sym_9137 at hR h_step_38679
  have hanti : aux_sym_822 τ₀ * auxDef_3694 τ₀ (co τ₀ τ) + auxDef_3694 τ₀ (co τ₀ τ) * aux_sym_822 τ₀ = 0 := by
    simpa [aux_sym_19, LinearMap.mem_ker] using h_step_24843
  have h_step_33655 : auxDef_3694 τ₀ (co τ₀ τ) ≠ 0 := by
    intro hY
    have hz : auxDef_3694 τ₀ 0 = 0 := by ext i j; simp [auxDef_3694, aux_sym_6817]
    obtain ⟨s', -, huniq⟩ := h_step_25389 0 (Submodule.zero_mem _) (by simp [aux_sym_2941])
    have hs0 : co τ₀ τ = 0 :=
      (huniq _ ⟨aux_sym_4289.1, hY⟩).trans (huniq 0 ⟨Matrix.isSymm_zero, hz⟩).symm
    apply aux_sym_8036
    calc τ = auxDef_12087 τ₀ (co τ₀ τ) := hus.symm
      _ = auxDef_12087 τ₀ (co τ₀ τ₀) := by rw [hs0, h_step_17925]
      _ = τ₀ := (h_step_19117 τ₀ h₀).2
  generalize auxDef_3694 τ₀ (co τ₀ τ) = Y at h_step_3261 hanti hrel hR h_step_33655
  generalize aux_sym_822 τ₀ = J₀ at h_step_53367 h_step_5421 hanti hrel hR h_step_38679 ⊢
  generalize aux_sym_822 τ = J at hrel ⊢
  generalize h_step_49587 : -(Matrix.J (Fin g) ℝ * J₀) = Q₀ at hR h_step_38679
  have h_step_53018 : Q₀ * Y = Yᵀ * Q₀ := by
    have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
    have h_step_21055 : Matrix.J (Fin g) ℝ * Y = -(Yᵀ * Matrix.J (Fin g) ℝ) :=
      eq_neg_of_add_eq_zero_right h_step_3261
    rw [← h_step_49587]
    calc -(Matrix.J (Fin g) ℝ * J₀) * Y = -(Matrix.J (Fin g) ℝ * (J₀ * Y)) := by noncomm_ring
      _ = -(Matrix.J (Fin g) ℝ * -(Y * J₀)) := by rw [hJY]
      _ = (Matrix.J (Fin g) ℝ * Y) * J₀ := by noncomm_ring
      _ = -(Yᵀ * Matrix.J (Fin g) ℝ) * J₀ := by rw [h_step_21055]
      _ = Yᵀ * -(Matrix.J (Fin g) ℝ * J₀) := by noncomm_ring
  have h_step_28463 : IsUnit (Q₀ * (1 - Y * Y)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit
  have hNM : ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) * (1 - Y * Y) = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_step_28463]
  have hMN : (1 - Y * Y) * ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) = 1 := mul_eq_one_comm.1 hNM
  have e := trace_eq_lem_4 J₀ J Y _ h_step_53367 hanti hrel hMN hNM
  have hpos := trace_lt_lem_4 Q₀ Y _ h_step_38679 hR.inv h_step_53018 h_step_33655
  linarith

end aux_sym_9078.AuxNs180
