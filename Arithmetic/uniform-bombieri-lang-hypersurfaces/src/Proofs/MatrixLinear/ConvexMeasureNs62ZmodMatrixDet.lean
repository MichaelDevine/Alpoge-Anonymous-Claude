module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem zmod_prop_of_matrix_det_lem_2 {τ₁ τ₂ : ℍ} {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    {φ : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_step_hyp_40824 : ∀ X, CoreArithmeticNs3616 X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀)
    (hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0) (matrix_linear_mem_lem_1702 : φ.trace ≠ 0) (hφ : ¬ IsZmodMatrixZmodExistsPred φ) :
    IsMatrixZmodMatrixEqZeroPred (X₀.map ((↑) : ℤ → ZMod p) * φ) τ₁ τ₂ := by
  intro X hX hM
  obtain ⟨k, rfl⟩ := h_step_hyp_40824 X hX
  set Y := X₀.map ((↑) : ℤ → ZMod p) with h_step_hyp_54166
  have mvpoly_poly_coeff_eq_lem_106 : (k • X₀).map ((↑) : ℤ → ZMod p) = (k : ZMod p) • Y := by
    ext i j
    simp only [Y, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  unfold SchemesCurvesNs516 at hM
  rw [mvpoly_poly_coeff_eq_lem_106] at hM ⊢
  suffices hk : (k : ZMod p) = 0 by simp [hk]
  rcases hM with h | ⟨c, hc⟩
  · have htrace : ((k : ZMod p) • Y * (Y * φ).adjugate).trace = (k : ZMod p) * Y.det * φ.trace := by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, adjugate_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [htrace] at h
    rcases mul_eq_zero.mp h with h | h
    · exact (mul_eq_zero.mp h).resolve_right hY
    · exact absurd h matrix_linear_mem_lem_1702
  · have hadj := congrArg (fun M => Y.adjugate * M) hc
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc, adjugate_mul, smul_smul] at hadj
    rw [smul_mul_assoc, Matrix.one_mul, smul_smul] at hadj
    by_cases hc0 : c = 0
    · rw [hc0, zero_mul, zero_smul] at hadj
      have h1 := congrArg (fun M => M 0 0) hadj
      simp at h1
      exact h1.resolve_right hY
    · exfalso
      apply hφ
      refine ⟨(k : ZMod p) / c, ?_⟩
      have coeff_ne_zero_of_val_lem : c * Y.det ≠ 0 := mul_ne_zero hc0 hY
      calc φ = ((c * Y.det)⁻¹ * (c * Y.det)) • φ := by rw [inv_mul_cancel₀ coeff_ne_zero_of_val_lem, one_smul]
        _ = (c * Y.det)⁻¹ • ((k : ZMod p) * Y.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
          rw [← smul_smul, ← hadj]
        _ = ((k : ZMod p) / c) • 1 := by
          rw [smul_smul]
          congr 1
          field_simp

theorem matrix_linear_prop_of_matrix_zmod_lem_8 {τ₁ τ₂ : ℍ} (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ X, ¬ CoreArithmeticNs3616 X τ₁ τ₂) : IsMatrixZmodMatrixEqZeroPred ψ τ₁ τ₂ := by
  intro X hX
  exact absurd hX (h X)

end Corollaries.ConvexMeasureNs62
