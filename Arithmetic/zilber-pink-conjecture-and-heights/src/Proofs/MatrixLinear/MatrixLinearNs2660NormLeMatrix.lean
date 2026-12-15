import Mathlib

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs2660
open Matrix

variable {g : ℕ}

lemma norm_le_of_matrix_lem_8 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ m > 0, ∀ x : Fin g → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hq : ∀ (c : ℝ) (x : Fin g → ℝ), (c • x) ⬝ᵥ Y *ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
    intro c x
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hpos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ Y *ᵥ x := fun x hx => by
    simpa using hY.dotProduct_mulVec_pos hx
  have hunit : ∀ x : Fin g → ℝ, x ≠ 0 → ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    intro x hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ x : Fin g → ℝ, x ≠ 0 →
      x ⬝ᵥ Y *ᵥ x = ‖x‖ ^ 2 * ((‖x‖⁻¹ • x) ⬝ᵥ Y *ᵥ (‖x‖⁻¹ • x)) := by
    intro x hx
    rw [hq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_pow, one_mul]
  rcases (Metric.sphere (0 : Fin g → ℝ) 1).eq_empty_or_nonempty with hs | hs
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact absurd (hunit x hx) (by rw [hs]; exact Set.notMem_empty _)
  · have hcont : Continuous fun x : Fin g → ℝ => x ⬝ᵥ Y *ᵥ x :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    obtain ⟨x₀, hx₀, artin_galois_exists_of_submodule_matrix_lem⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn hs
      hcont.continuousOn
    have h_ne_zero_hyp_1840 : x₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨x₀, hx₀⟩
    refine ⟨x₀ ⬝ᵥ Y *ᵥ x₀, hpos x₀ h_ne_zero_hyp_1840, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · rw [nat_deg_eq_of_mvpoly_poly_lem_12 x hx, mul_comm]
      exact mul_le_mul_of_nonneg_left (artin_galois_exists_of_submodule_matrix_lem (hunit x hx)) (by positivity)

lemma abs_prod_eq_lem_12 {h : ℤ → ℝ} (h0 : ∀ x, 0 ≤ h x) (hs : Summable h) :
    ∀ k : ℕ, Summable fun n : Fin k → ℤ => ∏ j, h (n j)
  | 0 => Summable.of_finite
  | k + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℤ).summable_iff]
    have := hs.mul_of_nonneg (abs_prod_eq_lem_12 h0 hs k) (fun x => h0 x)
      (fun n => Finset.prod_nonneg fun j _ => h0 (n j))
    refine this.congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

lemma exp_abs_eq_lem_4 {c : ℝ} (hc : 0 < c) :
    Summable fun x : ℤ => Real.exp (-(c * |(x : ℝ)|)) := by
  have hn : Summable fun n : ℕ => Real.exp (n * -c) := Real.summable_exp_nat_mul_iff.mpr (by linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> refine hn.congr fun n => ?_ <;> congr 1 <;> push_cast <;>
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] <;> ring

end MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs2660
