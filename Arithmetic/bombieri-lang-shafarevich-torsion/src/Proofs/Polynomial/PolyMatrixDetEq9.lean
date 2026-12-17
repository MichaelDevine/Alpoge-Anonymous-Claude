import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceFinrank7
import Proofs.Matrix.MatrixTraceSubmoduleMem
import Proofs.Convex.ConvexMatrixDetIff
import Proofs.General.AuxLemmas228
import Proofs.Polynomial.PolyMatrixAlgHomEq
set_option autoImplicit false

namespace aux_sym_9078
open Matrix Polynomial

section Algebra
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma poly_aeval_eq_of_matrix_lem_3 (M : Matrix n n ℝ) (h : IsUnit M.det) :
    ∃ p : ℝ[X], M⁻¹ = aeval M p := by
  have hc : M.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have aux_sym_6395 := Matrix.det_eq_sign_charpoly_coeff M
    rw [h0, mul_zero] at aux_sym_6395
    exact h.ne_zero aux_sym_6395
  have h2 : aeval M (X * M.charpoly.divX + C (M.charpoly.coeff 0)) = 0 := by
    rw [X_mul_divX_add]; exact Matrix.aeval_self_charpoly M
  simp only [map_add, map_mul, aeval_X, aeval_C] at h2
  refine ⟨-C (M.charpoly.coeff 0)⁻¹ * M.charpoly.divX, Matrix.inv_eq_right_inv ?_⟩
  rw [map_mul, map_neg, aeval_C, Algebra.algebraMap_eq_smul_one, neg_mul, smul_mul_assoc, one_mul,
    mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_left h2, Algebra.algebraMap_eq_smul_one, smul_neg,
    neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma aeval_mem_of_poly_matrix_lem_2 (V : Submodule ℝ (Matrix n n ℝ)) {J₀ Y : Matrix n n ℝ}
    (h_step_42392 : ∀ a ∈ V, ∀ b ∈ V, a * b - b * a ∈ V) (aux_sym_5952 : ∀ a ∈ V, J₀ * a - a * J₀ ∈ V)
    (hY : Y ∈ V) (hanti : J₀ * Y + Y * J₀ = 0) (p : ℝ[X]) : Y * aeval Y p * J₀ ∈ V := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have aux_sym_5406 : ∀ k : ℕ, Y ^ (k + 1) * J₀ ∈ V := by
    intro k
    induction k with
    | zero =>
      have h := aux_sym_5952 Y hY
      rw [hJY, ← neg_add', ← two_smul ℝ, ← smul_neg] at h
      simpa using (V.smul_mem_iff two_ne_zero).mp h
    | succ k ih =>
      have h := h_step_42392 Y hY _ ih
      have hc : Y ^ (k + 1) * J₀ * Y = -(Y ^ (k + 2) * J₀) := by
        rw [mul_assoc, hJY, mul_neg, ← mul_assoc, ← pow_succ]
      rw [hc, sub_neg_eq_add, ← mul_assoc, ← pow_succ', ← two_smul ℝ] at h
      exact (V.smul_mem_iff two_ne_zero).mp h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, add_mul]; exact V.add_mem hp hq
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      smul_mul_assoc, ← pow_succ']
    exact V.smul_mem a (aux_sym_5406 k)


private lemma eq_of_matrix_det_lem_52 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) : J₀ * (1 - Y * Y)⁻¹ = (1 - Y * Y)⁻¹ * J₀ := by
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hWr : W * (1 - Y * Y) = 1 := nonsing_inv_mul _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have h_step_5209 : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hJY, neg_mul, mul_assoc, hJY, mul_neg,
      neg_neg, mul_assoc]
  calc J₀ * W = W * (1 - Y * Y) * J₀ * W := by rw [hWr, one_mul]
    _ = W * (J₀ * (1 - Y * Y)) * W := by rw [h_step_5209]; simp only [mul_assoc]
    _ = W * J₀ * ((1 - Y * Y) * W) := by simp only [mul_assoc]
    _ = W * J₀ := by rw [hWl, mul_one]

private lemma eq_of_matrix_det_lem_14 {J J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (aux_sym_5952 : J * (1 + Y) = (1 + Y) * J₀) (hu : IsUnit (1 - Y * Y).det) :
    J - J₀ = (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ := by
  have h_step_52312 := eq_of_matrix_det_lem_52 hanti hu
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have e1 : J = (1 + Y) * (J₀ * (1 - Y)) * W := by
    calc J = J * ((1 + Y) * (1 - Y) * W) := by
          rw [show (1 + Y) * (1 - Y) = 1 - Y * Y by noncomm_ring, hWl, mul_one]
      _ = J * (1 + Y) * (1 - Y) * W := by simp only [mul_assoc]
      _ = (1 + Y) * (J₀ * (1 - Y)) * W := by rw [aux_sym_5952]; simp only [mul_assoc]
  have e2 : J₀ * (1 - Y) = (1 + Y) * J₀ := by
    rw [mul_sub, mul_one, hJY, add_mul, one_mul, sub_neg_eq_add]
  have aux_sym_7858 : (1 + Y) * ((1 + Y) * J₀) * W - J₀ =
      (1 + Y) * ((1 + Y) * J₀) * W - (1 - Y * Y) * W * J₀ := by rw [hWl, one_mul]
  rw [e1, e2, aux_sym_7858, mul_assoc (1 + Y) _ W, mul_assoc (1 + Y) J₀ W, h_step_52312, two_smul]
  noncomm_ring

private lemma of_matrix_det_lem_25 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) (hu : IsUnit (1 - Y * Y).det) :
    (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ +
        J₀ * ((2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀) * J₀ =
      (2 : ℝ) • ((2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀) := by
  have h_step_52312 := eq_of_matrix_det_lem_52 hanti hu
  set W := (1 - Y * Y)⁻¹
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hY' : ∀ X, J₀ * (Y * X) = -(Y * (J₀ * X)) := fun X => by
    rw [← mul_assoc, hJY, neg_mul, mul_assoc]
  have hW' : ∀ X, J₀ * (W * X) = W * (J₀ * X) := fun X => by
    rw [← mul_assoc, h_step_52312, mul_assoc]
  simp only [mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hY', hW', hJ₀,
    mul_neg, neg_mul, neg_neg, mul_one, smul_add, smul_neg]
  module

private lemma eq_zero_of_matrix_det_lem_16 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) :
    J₀ * ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) + (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀ = 0 := by
  have h_step_52312 := eq_of_matrix_det_lem_52 hanti hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hJY, neg_mul, mul_assoc,
    h_step_52312, mul_assoc, ← smul_add, neg_add_cancel, smul_zero]

private lemma eq_of_matrix_lem_365 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) : J₀ * (Y * J₀) - Y * J₀ * J₀ = (2 : ℝ) • Y := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [← mul_assoc, hJY, neg_mul, mul_assoc, hJ₀, two_smul]; noncomm_ring

end Algebra

variable {g : ℕ}


private lemma aux_mem_lem_1183 {𝔩 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ) :
    ∀ Y ∈ aux_sym_4713 𝔩, aux_sym_822 τ * Y - Y * aux_sym_822 τ ∈ aux_sym_4713 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have := add_mem hx hy
    rwa [show aux_sym_822 τ * x - x * aux_sym_822 τ + (aux_sym_822 τ * y - y * aux_sym_822 τ) = aux_sym_822 τ * (x + y) - (x + y) * aux_sym_822 τ by
      noncomm_ring] at this
  | smul a x _ hx =>
    have := Submodule.smul_mem _ a hx
    rwa [smul_sub, ← mul_smul_comm, ← smul_mul_assoc] at this

private lemma aux_lem_28241 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {Y : AuxNs196 g ℝ} (hY : aux_sym_2941 Y)
    (hanti : aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0) : (aux_sym_9137 τ * Y).IsSymm := by
  obtain ⟨-, hC, -⟩ := (aux_lem_18853 g).1 τ hτ
  unfold aux_sym_2941 at hY hC
  have h_step_39829 : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left hY
  have h_step_2179 : (aux_sym_822 τ)ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * aux_sym_822 τ) := eq_neg_of_add_eq_zero_left hC
  have h_step_16762 : Y * aux_sym_822 τ = -(aux_sym_822 τ * Y) := eq_neg_of_add_eq_zero_right hanti
  unfold IsSymm aux_sym_9137
  rw [transpose_mul, transpose_neg, transpose_mul, J_transpose]
  calc Yᵀ * -((aux_sym_822 τ)ᵀ * -J (Fin g) ℝ) = Yᵀ * ((aux_sym_822 τ)ᵀ * J (Fin g) ℝ) := by simp
    _ = -(Yᵀ * J (Fin g) ℝ * aux_sym_822 τ) := by rw [h_step_2179]; noncomm_ring
    _ = J (Fin g) ℝ * (Y * aux_sym_822 τ) := by rw [h_step_39829]; noncomm_ring
    _ = -(J (Fin g) ℝ * aux_sym_822 τ) * Y := by rw [h_step_16762]; noncomm_ring

theorem aux_lem_11274 : AuxNs1054 := by
  intro g 𝔩 τ₀ hN τ hτ
  have h_step_13602 : τ₀ ∈ aux_sym_5808 g := hN.1
  obtain ⟨h_step_21105, h_step_4798, hQ, -⟩ := (aux_lem_18853 g).1 τ₀ h_step_13602
  obtain ⟨hs, h_step_51652⟩ := (aux_lem_3374 g τ₀ h_step_13602).1 τ hτ
  have h7 := aux_lem_2932 g τ₀ h_step_13602
  set s := co τ₀ τ with h_step_18713
  set Y := auxDef_3694 τ₀ s with h_step_26718
  have hsymm : s.IsSymm := hs.1
  obtain ⟨h_step_3261, h_step_28187⟩ := h7.1 s hsymm
  have hanti : aux_sym_822 τ₀ * Y + Y * aux_sym_822 τ₀ = 0 := by simpa [aux_sym_19] using h_step_28187
  obtain ⟨hint, hpos⟩ := h7.2.2.1 s hs
  rw [h_step_51652] at hint
  have h_step_5480 : s ∈ slice 𝔩 τ₀ ↔ Y ∈ aux_sym_4713 𝔩 := by
    rw [((h7.2.2.2 𝔩 hN).1 s)]; simp [hsymm, h_step_26718]
  have hu : IsUnit (1 - Y * Y).det := by
    have := hpos.det_pos.ne'
    rw [det_mul] at this
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul this)
  have h_step_42392 := ((aux_lem_17026 g).2.2 𝔩).2.2.1
  have aux_sym_5952 := aux_mem_lem_1183 hN
  have hD := eq_of_matrix_det_lem_14 hanti hint hu
  rw [h_step_5480]
  simp only [aux_sym_179, Set.mem_ofPred_eq, hτ, true_and, hD]
  constructor
  · intro hmem
    have hconj := (aux_lem_3471 g 𝔩 τ₀ hN).1 _ hmem
    have h1 := of_matrix_det_lem_25 hanti h_step_21105 hu
    have h_step_38995 : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * aux_sym_822 τ₀ ∈ aux_sym_4713 𝔩 := by
      have := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ hmem hconj)
      rw [h1, smul_smul] at this
      simpa using this
    have ha₁ := eq_zero_of_matrix_det_lem_16 hanti hu
    have h_step_1081 : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ ∈ aux_sym_4713 𝔩 := by
      have := aux_sym_5952 _ h_step_38995
      rw [eq_of_matrix_lem_365 ha₁ h_step_21105] at this
      simpa using (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
    obtain ⟨q, hq⟩ := aux_lem_4242 (aux_sym_6975 g) (aux_sym_9137 τ₀) Y hQ (aux_lem_28241 h_step_13602 h_step_3261 hanti) hpos
    have h_step_1869 : Y * aux_sym_822 τ₀ ∈ aux_sym_4713 𝔩 := by
      have := aeval_mem_of_poly_matrix_lem_2 _ h_step_42392 aux_sym_5952 h_step_1081 ha₁ q
      rwa [← hq] at this
    have := aux_sym_5952 _ h_step_1869
    rw [eq_of_matrix_lem_365 hanti h_step_21105] at this
    exact (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
  · intro hmem
    obtain ⟨p, hp⟩ := poly_aeval_eq_of_matrix_lem_3 _ hu
    have := aeval_mem_of_poly_matrix_lem_2 _ h_step_42392 aux_sym_5952 hmem hanti (C 2 * (1 + X) * p.comp (1 - X * X))
    convert this using 1
    simp only [map_mul, map_add, map_one, aeval_X, aeval_C, aeval_comp, map_sub, hp]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_add, add_mul, mul_one, mul_assoc, smul_add]

end aux_sym_9078
