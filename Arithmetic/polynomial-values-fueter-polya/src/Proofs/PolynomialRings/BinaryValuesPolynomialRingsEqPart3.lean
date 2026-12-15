module
public import Proofs.CoreArithmetic.BinaryValuesAbsEqZero
public import Proofs.PolynomialRings.BinaryValuesDerivCoeffNe

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues

open MvPolynomial

theorem polynomial_rings_eq_lem_3744 : IsMvpolyPolyDerivExistsPred20 := by
  classical
  intro F k e hk he hF artin_galois_eq_lem_782
  obtain ⟨mk, artin_galois_eq_lem_782, h_eq_hyp_7102, h_step_hyp_51912⟩ := artin_galois_eq_lem_782
  set h := (pderiv 0)^[k - 2] F with hh
  set mt : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 k with hmt
  have h_step_hyp_4570 : mt 0 = 2 := by simp [hmt]
  have h_step_hyp_33312 : mt 1 = k := by simp [hmt]
  have hshift : ∀ m : Fin 2 →₀ ℕ, (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 0 = m 0 + (k - 2) ∧
      (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 1 = m 1 := by
    intro m; simp
  have hsupp : ∀ m ∈ h.support, (m 0 + m 1 ≤ k + 1 ∧ ¬ (m 0 = 1 ∧ m 1 = k)) ∨ m = mt := by
    intro m hm
    obtain ⟨r, -, hc⟩ := CoreArithmeticNs3232.deriv_coeff_ne_zero_of_mvpoly_poly_lem (k - 2) F m
    have polynomial_rings_exists_lem_126 : m + Finsupp.single 0 (k - 2) ∈ F.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0; apply hm; rw [hc, h0, zero_mul]
    obtain ⟨h1, h2⟩ := hF _ polynomial_rings_exists_lem_126
    obtain ⟨a0, a1⟩ := hshift m
    rw [a0, a1] at h1 h2
    rcases h1 with h1 | ⟨h1, h_eq_hyp_8490⟩
    · left; omega
    · right; ext i; fin_cases i <;> simp [hmt] <;> omega
  have hmem : mt ∈ h.support := by
    obtain ⟨r, hr, hc⟩ := CoreArithmeticNs3232.deriv_coeff_ne_zero_of_mvpoly_poly_lem (k - 2) F mt
    have h_le_hyp_5362 : mt + Finsupp.single 0 (k - 2) = mk := by
      ext i; fin_cases i <;> simp [hmt] <;> omega
    rw [MvPolynomial.mem_support_iff] at artin_galois_eq_lem_782 ⊢
    rw [hc, h_le_hyp_5362]
    exact mul_ne_zero artin_galois_eq_lem_782 hr
  obtain ⟨C, val_fld_5610, hC⟩ := CoreArithmeticNs3232.matrix_linear_prop_of_matrix_lem k (h.coeff mt) (MvPolynomial.mem_support_iff.mp hmem)
    ((h.support.erase mt).filter fun m => m 0 = 0) ((h.support.erase mt).filter fun m => ¬ m 0 = 0)
    h.coeff (fun m => m 0) (fun m => m 1)
    (fun m hm => MvPolynomial.mem_support_iff.mp
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1))
    (by
      intro m hm m' hm' h1
      have h0 := (Finset.mem_filter.mp hm).2
      have h_deriv_hyp_28 := (Finset.mem_filter.mp hm').2
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; rw [h0, h_deriv_hyp_28]
      · exact h1)
    (by
      intro m hm
      obtain ⟨hm1, hm0⟩ := Finset.mem_filter.mp hm
      obtain ⟨coeff_ne_zero_of_val_lem, hms⟩ := Finset.mem_erase.mp hm1
      rcases hsupp m hms with h1 | h1
      · exact ⟨by omega, h1⟩
      · exact absurd h1 coeff_ne_zero_of_val_lem)
    he
  refine ⟨C, val_fld_5610, fun B σ G s t hB h_ne_zero_hyp_1136 hσ hG hs ht h_mem_hyp_2430 =>
    hC B σ G s t hB h_ne_zero_hyp_1136 hσ hG hs ht fun i => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_mem_hyp_2430 i
  refine ⟨h1, h2, h3, h4, ?_⟩
  have core_arithmetic_eq_lem_15176 := CoreArithmeticNs3232.poly_eq_of_mvpoly_lem_76 h hmem (s i) (t i)
  rw [h_step_hyp_4570, h_step_hyp_33312] at core_arithmetic_eq_lem_15176
  rw [core_arithmetic_eq_lem_15176] at h5
  exact h5

end Arithmetic2.Deduction.BinaryValues
