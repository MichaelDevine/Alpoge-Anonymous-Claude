module
public import Proofs.General.AuxExistsLemmas2
public import Proofs.Complex.ComplexLogFinsetEq
public import Proofs.Topology.LinIndepComplexFilter

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane

theorem of_complex_lem_404 {τ : ℍ} {μ : ℂ} (hμ : μ ≠ 0) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n)
    (h : ∀ ω ∈ (linIndepComplexDef_8 τ μ hμ).lattice, α * ω ∈ (linIndepComplexDef_8 τ μ hμ).lattice) :
    IsIntegral ℤ (aux_sym_10519 τ) := by
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp (h _ (linIndepComplexDef_8 τ μ hμ).ω₁_mem_lattice)
  obtain ⟨r, s, hrs⟩ := PeriodPair.mem_lattice.mp (h _ (linIndepComplexDef_8 τ μ hμ).ω₂_mem_lattice)
  simp only [linIndepComplexDef_8] at hpq hrs
  have h_step_19215 : α = p + q * τ := mul_right_cancel₀ hμ (by linear_combination -hpq)
  have h_step_46767 : α * τ = r + s * τ := mul_left_cancel₀ hμ (by linear_combination -hrs)
  have hq : q ≠ 0 := by
    rintro rfl
    exact hα p (by simpa using h_step_19215)
  have h_step_30468 : (q : ℂ) * τ ^ 2 + (p - s) * τ - r = 0 := by
    rw [h_step_19215] at h_step_46767
    linear_combination h_step_46767
  have hdisc : (p + s) ^ 2 < 4 * (p * s - q * r) := by
    have hy := τ.im_pos
    have aux_sym_8919 : (q : ℝ) * (τ.re * τ.re - τ.im * τ.im) + (p - s) * τ.re - r = 0 := by
      simpa [pow_two] using congrArg Complex.re h_step_30468
    have aux_sym_6739 : (q : ℝ) * (τ.re * τ.im + τ.im * τ.re) + (p - s) * τ.im = 0 := by
      simpa [pow_two] using congrArg Complex.im h_step_30468
    have hx : 2 * (q : ℝ) * τ.re + (p - s) = 0 := by
      have : τ.im * (2 * (q : ℝ) * τ.re + (p - s)) = 0 := by linear_combination aux_sym_6739
      exact (mul_eq_zero.mp this).resolve_left hy.ne'
    have h_step_2030 : ((p : ℝ) - s) ^ 2 + 4 * q * r + 4 * (q * τ.im) ^ 2 = 0 := by
      linear_combination (-4 * (q : ℝ)) * aux_sym_8919 + (2 * (q : ℝ) * τ.re + (p - s)) * hx
    have hpos : 0 < ((q : ℝ) * τ.im) ^ 2 := by
      have : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
      positivity
    have hR : ((p : ℝ) + s) ^ 2 < 4 * (p * s - q * r) := by nlinarith
    exact_mod_cast hR
  obtain ⟨n, hn⟩ := aux_exists_lem_292 hdisc
  refine aux_lem_16622 !![s + n, r; q, p + n] ?_ τ ?_
  · rw [Matrix.det_fin_two_of]
    convert hn using 2
    ring
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_add]
    linear_combination -h_step_30468

end AuxNs3019
