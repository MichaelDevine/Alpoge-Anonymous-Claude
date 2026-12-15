module
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs260

open Matrix
open scoped MatrixOrder

theorem det_le_of_matrix_lem_38 {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) : 1 ≤ (1 + P).det := by
  obtain ⟨u, hu⟩ : ∃ u : unitaryGroup n ℝ, u = hP.1.eigenvectorUnitary := ⟨_, rfl⟩
  have hspec : P = (u : Matrix n n ℝ) * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) *
      (star u : Matrix n n ℝ) := by
    rw [hu]; exact hP.1.spectral_theorem
  have hUs : (u : Matrix n n ℝ) * star (u : Matrix n n ℝ) = 1 :=
    Unitary.mul_star_self_of_mem u.2
  have hD : diagonal (fun i => 1 + hP.1.eigenvalues i) =
      1 + diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
    rw [← diagonal_one, diagonal_add]; congr 1
  have h1 : 1 + P = (u : Matrix n n ℝ) * diagonal (fun i => 1 + hP.1.eigenvalues i) *
      (star u : Matrix n n ℝ) := by
    rw [hD, mul_add, add_mul, mul_one, hUs, ← hspec]
  rw [h1, det_mul, det_mul, mul_comm (det (u : Matrix n n ℝ)), mul_assoc, ← det_mul,
    hUs, det_one, mul_one, det_diagonal]
  exact Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (hP.eigenvalues_nonneg i)

theorem det_le_of_matrix_lem_30 {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hB : B.PosDef) (hAB : (A - B).PosSemidef) : B.det ≤ A.det := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hL
  have h_det_hyp_50 : B.det = L.det * L.det := by
    rw [hL, det_mul, det_conjTranspose, star_trivial]
  have h_le_hyp_4022 : L.det ≠ 0 := by
    intro h0
    have := hB.det_pos
    rw [h_det_hyp_50, h0, mul_zero] at this
    exact lt_irrefl _ this
  have h_step_hyp_10218 : IsUnit L := (isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr h_le_hyp_4022)
  set M := L⁻¹
  have h_eq_hyp_9294 : L * M = 1 := mul_nonsing_inv L ((isUnit_iff_isUnit_det L).mp h_step_hyp_10218)
  have h_card_le_hyp_130 : Mᴴ * B * M = 1 := by
    rw [hL, ← mul_assoc, ← conjTranspose_mul, mul_assoc, h_eq_hyp_9294, conjTranspose_one, one_mul]
  have hP : (Mᴴ * (A - B) * M).PosSemidef := hAB.conjTranspose_mul_mul_same M
  have h_mem_hyp_2498 : Mᴴ * A * M = 1 + Mᴴ * (A - B) * M := by
    rw [mul_sub, sub_mul, h_card_le_hyp_130, add_sub_cancel]
  have key := det_le_of_matrix_lem_38 hP
  rw [← h_mem_hyp_2498, det_mul, det_mul, det_conjTranspose, star_trivial] at key
  have val_fld_5832 : M.det * B.det * M.det = 1 := by
    have := congrArg det h_card_le_hyp_130
    rwa [det_mul, det_mul, det_one, det_conjTranspose, star_trivial] at this
  have hM2 : 0 < M.det * M.det := mul_self_pos.mpr (by
    intro h0; rw [h0, zero_mul, zero_mul] at val_fld_5832; exact zero_ne_one val_fld_5832)
  nlinarith [val_fld_5832, key, hM2]

end Arithmetic2.PolynomialRingsNs260
