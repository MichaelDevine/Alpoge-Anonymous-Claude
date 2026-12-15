import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
import Proofs.MatrixLinear.MatrixLinearNs2372AbstractSubmoduleMem200
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearIff
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart2
set_option autoImplicit false

namespace MatrixLinearNs2372
open Matrix Polynomial

section Algebra
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma matrix_linear_eq_of_matrix_det_lem_110 (M : Matrix n n ℝ) (h : IsUnit M.det) :
    ∃ p : ℝ[X], M⁻¹ = aeval M p := by
  have hc : M.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have diff_det_eq_of_matrix_lem_6 := Matrix.det_eq_sign_charpoly_coeff M
    rw [h0, mul_zero] at diff_det_eq_of_matrix_lem_6
    exact h.ne_zero diff_det_eq_of_matrix_lem_6
  have h2 : aeval M (X * M.charpoly.divX + C (M.charpoly.coeff 0)) = 0 := by
    rw [X_mul_divX_add]; exact Matrix.aeval_self_charpoly M
  simp only [map_add, map_mul, aeval_X, aeval_C] at h2
  refine ⟨-C (M.charpoly.coeff 0)⁻¹ * M.charpoly.divX, Matrix.inv_eq_right_inv ?_⟩
  rw [map_mul, map_neg, aeval_C, Algebra.algebraMap_eq_smul_one, neg_mul, smul_mul_assoc, one_mul,
    mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_left h2, Algebra.algebraMap_eq_smul_one, smul_neg,
    neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma matrix_linear_mem_of_submodule_matrix_lem_42 (V : Submodule ℝ (Matrix n n ℝ)) {J₀ Y : Matrix n n ℝ}
    (h_step_hyp_47926 : ∀ a ∈ V, ∀ b ∈ V, a * b - b * a ∈ V) (matrix_eq_zero_lem_168 : ∀ a ∈ V, J₀ * a - a * J₀ ∈ V)
    (hY : Y ∈ V) (hanti : J₀ * Y + Y * J₀ = 0) (p : ℝ[X]) : Y * aeval Y p * J₀ ∈ V := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, Y ^ (k + 1) * J₀ ∈ V := by
    intro k
    induction k with
    | zero =>
      have h := matrix_eq_zero_lem_168 Y hY
      rw [hJY, ← neg_add', ← two_smul ℝ, ← smul_neg] at h
      simpa using (V.smul_mem_iff two_ne_zero).mp h
    | succ k ih =>
      have h := h_step_hyp_47926 Y hY _ ih
      have hc : Y ^ (k + 1) * J₀ * Y = -(Y ^ (k + 2) * J₀) := by
        rw [mul_assoc, hJY, mul_neg, ← mul_assoc, ← pow_succ]
      rw [hc, sub_neg_eq_add, ← mul_assoc, ← pow_succ', ← two_smul ℝ] at h
      exact (V.smul_mem_iff two_ne_zero).mp h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, add_mul]; exact V.add_mem hp hq
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      smul_mul_assoc, ← pow_succ']
    exact V.smul_mem a (deriv_coeff_nat_deg_le_lem_6 k)


private lemma matrix_linear_eq_of_matrix_det_lem_92 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) : J₀ * (1 - Y * Y)⁻¹ = (1 - Y * Y)⁻¹ * J₀ := by
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hWr : W * (1 - Y * Y) = 1 := nonsing_inv_mul _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have h_step_hyp_5952 : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hJY, neg_mul, mul_assoc, hJY, mul_neg,
      neg_neg, mul_assoc]
  calc J₀ * W = W * (1 - Y * Y) * J₀ * W := by rw [hWr, one_mul]
    _ = W * (J₀ * (1 - Y * Y)) * W := by rw [h_step_hyp_5952]; simp only [mul_assoc]
    _ = W * J₀ * ((1 - Y * Y) * W) := by simp only [mul_assoc]
    _ = W * J₀ := by rw [hWl, mul_one]

private lemma matrix_linear_eq_of_matrix_det_lem_16 {J J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (matrix_eq_zero_lem_168 : J * (1 + Y) = (1 + Y) * J₀) (hu : IsUnit (1 - Y * Y).det) :
    J - J₀ = (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ := by
  have h_eq_hyp_9132 := matrix_linear_eq_of_matrix_det_lem_92 hanti hu
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have e1 : J = (1 + Y) * (J₀ * (1 - Y)) * W := by
    calc J = J * ((1 + Y) * (1 - Y) * W) := by
          rw [show (1 + Y) * (1 - Y) = 1 - Y * Y by noncomm_ring, hWl, mul_one]
      _ = J * (1 + Y) * (1 - Y) * W := by simp only [mul_assoc]
      _ = (1 + Y) * (J₀ * (1 - Y)) * W := by rw [matrix_eq_zero_lem_168]; simp only [mul_assoc]
  have e2 : J₀ * (1 - Y) = (1 + Y) * J₀ := by
    rw [mul_sub, mul_one, hJY, add_mul, one_mul, sub_neg_eq_add]
  have matrix_linear_eq_lem_9940 : (1 + Y) * ((1 + Y) * J₀) * W - J₀ =
      (1 + Y) * ((1 + Y) * J₀) * W - (1 - Y * Y) * W * J₀ := by rw [hWl, one_mul]
  rw [e1, e2, matrix_linear_eq_lem_9940, mul_assoc (1 + Y) _ W, mul_assoc (1 + Y) J₀ W, h_eq_hyp_9132, two_smul]
  noncomm_ring

private lemma matrix_linear_eq_of_matrix_det_lem_58 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) (hu : IsUnit (1 - Y * Y).det) :
    (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ +
        J₀ * ((2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀) * J₀ =
      (2 : ℝ) • ((2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀) := by
  have h_eq_hyp_9132 := matrix_linear_eq_of_matrix_det_lem_92 hanti hu
  set W := (1 - Y * Y)⁻¹
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hY' : ∀ X, J₀ * (Y * X) = -(Y * (J₀ * X)) := fun X => by
    rw [← mul_assoc, hJY, neg_mul, mul_assoc]
  have hW' : ∀ X, J₀ * (W * X) = W * (J₀ * X) := fun X => by
    rw [← mul_assoc, h_eq_hyp_9132, mul_assoc]
  simp only [mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hY', hW', hJ₀,
    mul_neg, neg_mul, neg_neg, mul_one, smul_add, smul_neg]
  module

private lemma matrix_linear_eq_zero_of_matrix_det_lem_18 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) :
    J₀ * ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) + (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀ = 0 := by
  have h_eq_hyp_9132 := matrix_linear_eq_of_matrix_det_lem_92 hanti hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hJY, neg_mul, mul_assoc,
    h_eq_hyp_9132, mul_assoc, ← smul_add, neg_add_cancel, smul_zero]

private lemma matrix_linear_eq_of_matrix_lem_570 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) : J₀ * (Y * J₀) - Y * J₀ * J₀ = (2 : ℝ) • Y := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [← mul_assoc, hJY, neg_mul, mul_assoc, hJ₀, two_smul]; noncomm_ring

end Algebra

variable {g : ℕ}


private lemma matrix_linear_mem_lem_1176 {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ) :
    ∀ Y ∈ matrixLinearDef_666 𝔩, artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have := add_mem hx hy
    rwa [show artinGaloisDef_132 τ * x - x * artinGaloisDef_132 τ + (artinGaloisDef_132 τ * y - y * artinGaloisDef_132 τ) = artinGaloisDef_132 τ * (x + y) - (x + y) * artinGaloisDef_132 τ by
      noncomm_ring] at this
  | smul a x _ hx =>
    have := Submodule.smul_mem _ a hx
    rwa [smul_sub, ← mul_smul_comm, ← smul_mul_assoc] at this

private lemma matrix_linear_prop_lem_2166 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {Y : AbelianHeightsNs14 g ℝ} (hY : PolynomialRingsNs660 Y)
    (hanti : artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0) : (matrixMatrixDef_250 τ * Y).IsSymm := by
  obtain ⟨-, hC, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ hτ
  unfold PolynomialRingsNs660 at hY hC
  have h_tendsto_hyp_104 : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left hY
  have h_le_hyp_604 : (artinGaloisDef_132 τ)ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * artinGaloisDef_132 τ) := eq_neg_of_add_eq_zero_left hC
  have h_le_hyp_4622 : Y * artinGaloisDef_132 τ = -(artinGaloisDef_132 τ * Y) := eq_neg_of_add_eq_zero_right hanti
  unfold IsSymm matrixMatrixDef_250
  rw [transpose_mul, transpose_neg, transpose_mul, J_transpose]
  calc Yᵀ * -((artinGaloisDef_132 τ)ᵀ * -J (Fin g) ℝ) = Yᵀ * ((artinGaloisDef_132 τ)ᵀ * J (Fin g) ℝ) := by simp
    _ = -(Yᵀ * J (Fin g) ℝ * artinGaloisDef_132 τ) := by rw [h_le_hyp_604]; noncomm_ring
    _ = J (Fin g) ℝ * (Y * artinGaloisDef_132 τ) := by rw [h_tendsto_hyp_104]; noncomm_ring
    _ = -(J (Fin g) ℝ * artinGaloisDef_132 τ) * Y := by rw [h_le_hyp_4622]; noncomm_ring

theorem matrix_linear_mem_lem_936 : MatrixLinearNs368 := by
  intro g 𝔩 τ₀ hN τ hτ
  have h_step_hyp_15398 : τ₀ ∈ absDef_314 g := hN.1
  obtain ⟨h_step_hyp_23822, h_step_hyp_5458, hQ, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ₀ h_step_hyp_15398
  obtain ⟨hs, h_nat_deg_hyp_74⟩ := (matrix_linear_eq_lem_1422 g τ₀ h_step_hyp_15398).1 τ hτ
  have h7 := core_arithmetic_eq_lem_2146 g τ₀ h_step_hyp_15398
  set s := co τ₀ τ with h_step_hyp_21154
  set Y := matrixLinearDef_416 τ₀ s with h_step_hyp_30266
  have hsymm : s.IsSymm := hs.1
  obtain ⟨h_step_hyp_3704, h_step_hyp_31966⟩ := h7.1 s hsymm
  have hanti : artinGaloisDef_132 τ₀ * Y + Y * artinGaloisDef_132 τ₀ = 0 := by simpa [norm_sum_le_lem] using h_step_hyp_31966
  obtain ⟨hint, hpos⟩ := h7.2.2.1 s hs
  rw [h_nat_deg_hyp_74] at hint
  have h_diff_on_diff_hyp : s ∈ slice 𝔩 τ₀ ↔ Y ∈ matrixLinearDef_666 𝔩 := by
    rw [((h7.2.2.2 𝔩 hN).1 s)]; simp [hsymm, h_step_hyp_30266]
  have hu : IsUnit (1 - Y * Y).det := by
    have := hpos.det_pos.ne'
    rw [det_mul] at this
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul this)
  have h_step_hyp_47926 := ((artin_galois_eq_lem_5302 g).2.2 𝔩).2.2.1
  have matrix_eq_zero_lem_168 := matrix_linear_mem_lem_1176 hN
  have hD := matrix_linear_eq_of_matrix_det_lem_16 hanti hint hu
  rw [h_diff_on_diff_hyp]
  simp only [submoduleAbsDef, Set.mem_ofPred_eq, hτ, true_and, hD]
  constructor
  · intro hmem
    have hconj := (matrix_linear_eq_lem_1458 g 𝔩 τ₀ hN).1 _ hmem
    have h1 := matrix_linear_eq_of_matrix_det_lem_58 hanti h_step_hyp_23822 hu
    have h_mem_hyp_3026 : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * artinGaloisDef_132 τ₀ ∈ matrixLinearDef_666 𝔩 := by
      have := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ hmem hconj)
      rw [h1, smul_smul] at this
      simpa using this
    have ha₁ := matrix_linear_eq_zero_of_matrix_det_lem_18 hanti hu
    have h_eq_hyp_166 : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ ∈ matrixLinearDef_666 𝔩 := by
      have := matrix_eq_zero_lem_168 _ h_mem_hyp_3026
      rw [matrix_linear_eq_of_matrix_lem_570 ha₁ h_step_hyp_23822] at this
      simpa using (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
    obtain ⟨q, hq⟩ := matrix_linear_eq_lem_1752 (artinGaloisDef_1040 g) (matrixMatrixDef_250 τ₀) Y hQ (matrix_linear_prop_lem_2166 h_step_hyp_15398 h_step_hyp_3704 hanti) hpos
    have h_step_hyp_2166 : Y * artinGaloisDef_132 τ₀ ∈ matrixLinearDef_666 𝔩 := by
      have := matrix_linear_mem_of_submodule_matrix_lem_42 _ h_step_hyp_47926 matrix_eq_zero_lem_168 h_eq_hyp_166 ha₁ q
      rwa [← hq] at this
    have := matrix_eq_zero_lem_168 _ h_step_hyp_2166
    rw [matrix_linear_eq_of_matrix_lem_570 hanti h_step_hyp_23822] at this
    exact (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
  · intro hmem
    obtain ⟨p, hp⟩ := matrix_linear_eq_of_matrix_det_lem_110 _ hu
    have := matrix_linear_mem_of_submodule_matrix_lem_42 _ h_step_hyp_47926 matrix_eq_zero_lem_168 hmem hanti (C 2 * (1 + X) * p.comp (1 - X * X))
    convert this using 1
    simp only [map_mul, map_add, map_one, aeval_X, aeval_C, aeval_comp, map_sub, hp]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_add, add_mul, mul_one, mul_assoc, smul_add]

end MatrixLinearNs2372
