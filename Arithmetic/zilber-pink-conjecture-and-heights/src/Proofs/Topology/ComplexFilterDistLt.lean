import Mathlib
import Proofs.Polynomial.PolyMatrixRingHom5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P.AuxNs1651

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem norm_lt_of_complex_lem_3 {u : ℂ} (hu : u ∈ AuxNs14) : ‖aux_sym_2758 u‖ < 1 := by
  rw [norm_eq_lem_101, ← Real.exp_zero]
  have h : 0 < u.im := hu
  exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])

theorem complex_dist_mem_lem_9 {u : ℂ} (hu : u ∈ AuxNs14) : aux_sym_2758 u ∈ ball (0 : ℂ) 1 := by
  simpa [mem_ball, dist_zero_right] using norm_lt_of_complex_lem_3 hu

theorem of_complex_lem_466 {n : ℕ} (P : AuxStruct203 n) {u : ℂ} (hu : u ∈ AuxNs14) (k : Fin n) :
    P.aux_sym_3129 ≤ (P.β u k).im := by
  have h1 := P.complex_dist_fld k (aux_sym_2758 u) (complex_dist_mem_lem_9 hu)
  have h2 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hu)
  simp only [AuxStruct203.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero]
  linarith

theorem mem_of_complex_lem_175 {n : ℕ} (P : AuxStruct203 n) {u : ℂ} (hu : u ∈ AuxNs14) (k : Fin n) : P.β u k ∈ AuxNs14 :=
  lt_of_lt_of_le P.fld_2935 (of_complex_lem_466 P hu k)

theorem complex_eq_lem_405 (γ : SL(2, ℤ)) (τ : ℍ) : aux_sym_1354 γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
  rw [coe_specialLinearGroup_apply]
  simp [aux_sym_1354]

theorem eq_of_complex_lem_948 (hJ1 : aux_sym_6704) (γ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ AuxNs14) : aux_sym_5590 (aux_sym_1354 γ w) = aux_sym_5590 w := by
  let τ : ℍ := ⟨w, hw⟩
  have hτ : (τ : ℂ) = w := rfl
  have h := complex_eq_lem_405 γ τ
  rw [hτ] at h
  rw [h, complex_eq_lem_22, (hJ1.2.1 γ τ).1, ← complex_eq_lem_22, hτ]

theorem eq_of_complex_lem_811 (hJ1 : aux_sym_6704) {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : ∀ k, z k ∈ AuxNs14) :
    aux_sym_3524 (aux_sym_47 γ z) = aux_sym_3524 z := by
  funext k
  exact eq_of_complex_lem_948 hJ1 (γ k) (hz k)

end aux_sym_1422.P.AuxNs1651
