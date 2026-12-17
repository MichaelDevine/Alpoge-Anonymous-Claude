import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix6

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

private lemma matrix_complex_eq_lem_15 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    M * fromRows (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) = fromRows M.toBlocks₁₂ M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_mul_fromRows]
  simp

private lemma complex_eq_zero_of_analytic_deriv_lem {g : ℕ} {d : Type} [Fintype d] {σ : (d → ℂ) → complexDef_360 g} {w z : d → ℂ}
    (hσ : AnalyticAt ℂ σ w) (hz : fderiv ℂ σ w z = 0) :
    aux_sym_1133 ℂ (fun y => sym (σ y)) w z = 0 := by
  have hcomp : ∀ p : aux_sym_6959 g, fderiv ℂ (fun y => σ y p) w z = 0 := by
    intro p
    have hp := (hasFDerivAt_pi'.1 hσ.differentiableAt.hasFDerivAt) p
    rw [hp.fderiv]
    simp [hz]
  ext i j
  by_cases h : i ≤ j
  · simpa [aux_sym_1133, sym, h] using hcomp ⟨(i, j), h⟩
  · simpa [aux_sym_1133, sym, h] using hcomp ⟨(j, i), le_of_not_ge h⟩

theorem aux_lem_25446 : auxDef_10916 := by
  intro hU g d _ aux_sym_7426 σ w z hgm hσ hB aux_sym_6395 hz
  set G := aux_sym_7426 w with hG
  set S := sym (σ w) with hS
  set aux_sym_3888 := aux_sym_1133 ℂ aux_sym_7426 w z with h_step_21523
  have hB0 : G.toBlocks₁₂ = S * G.toBlocks₂₂ := hB.self_of_nhds
  have h_step_42722 : matrixDef_329 ℂ (fun y => sym (σ y)) {w} := by
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    have hp : ∀ p : aux_sym_6959 g, AnalyticAt ℂ (fun y => σ y p) w := analyticAt_pi_iff.1 hσ
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  have h_step_39189 : matrixDef_329 ℂ (fun y => (aux_sym_7426 y).toBlocks₂₂) {w} := fun i j => hgm (Sum.inr i) (Sum.inr j)
  have aux_sym_8200 := ((hU ℂ (d → ℂ) {w}).1 (Fin g) (Fin g) (Fin g) _ _ h_step_42722 h_step_39189).2 w rfl z
  have h_step_33835 : aux_sym_3888.toBlocks₁₂ = S * aux_sym_3888.toBlocks₂₂ := by
    have h_step_54194 : aux_sym_1133 ℂ (fun y => (aux_sym_7426 y).toBlocks₁₂) w z =
        aux_sym_1133 ℂ (fun y => sym (σ y) * (aux_sym_7426 y).toBlocks₂₂) w z := by
      ext i j
      simp only [aux_sym_1133, of_apply]
      rw [Filter.EventuallyEq.fderiv_eq (hB.mono fun y hy => congrFun (congrFun hy i) j)]
    rw [aux_sym_8200, complex_eq_zero_of_analytic_deriv_lem hσ hz, Matrix.zero_mul, zero_add] at h_step_54194
    have h12 : aux_sym_3888.toBlocks₁₂ = aux_sym_1133 ℂ (fun y => (aux_sym_7426 y).toBlocks₁₂) w z := by ext i j; rfl
    have h_step_11716 : aux_sym_3888.toBlocks₂₂ = aux_sym_1133 ℂ (fun y => (aux_sym_7426 y).toBlocks₂₂) w z := by ext i j; rfl
    rw [h12, h_step_11716, h_step_54194]
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 aux_sym_6395
  have hcol : G⁻¹ * fromRows S (1 : aux_sym_3628 g) * G.toBlocks₂₂ = fromRows (0 : aux_sym_3628 g) (1 : aux_sym_3628 g) := by
    have aux_sym_10077 : fromRows S (1 : aux_sym_3628 g) * G.toBlocks₂₂ = G * fromRows (0 : aux_sym_3628 g) (1 : aux_sym_3628 g) := by
      rw [matrix_complex_eq_lem_15, fromRows_mul, one_mul, hB0]
    rw [Matrix.mul_assoc, aux_sym_10077, ← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hleft : (fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g) * G⁻¹ * fromRows S (1 : aux_sym_3628 g)) * G.toBlocks₂₂ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol, fromCols_mul_fromRows]
    simp
  have hright : G.toBlocks₂₂ * (fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g) * G⁻¹ * fromRows S (1 : aux_sym_3628 g)) = 1 :=
    mul_eq_one_comm.1 hleft
  have h_step_12634 : ev S (aux_sym_3888 * G⁻¹) * G.toBlocks₂₂ = 0 := by
    simp only [ev]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol,
      matrix_complex_eq_lem_15, fromCols_mul_fromRows, h_step_33835]
    simp
  calc ev S (aux_sym_3888 * G⁻¹) = ev S (aux_sym_3888 * G⁻¹) * (G.toBlocks₂₂ *
        (fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g) * G⁻¹ * fromRows S (1 : aux_sym_3628 g))) := by rw [hright, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, h_step_12634, Matrix.zero_mul]

end aux_sym_9078.aux_sym_5475
