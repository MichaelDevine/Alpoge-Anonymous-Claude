module
public import Foundations.TensorSpectrum.WittJetPolynomialsMvpolyPolyEq
public import Foundations.WittJets.WittJetPolynomialsMvpolyPoly1112
public import Foundations.TensorSpectrum.WittJetPolynomialsNatDegLe

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

theorem mvpoly_poly_ne_zero_lem_54 (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, HasHasseSchmidtDerivationKernel w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → PolynomialRingsNs1934 w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolynomialRingsNs1934 w D H ∧
        ∀ τ, CoreArithmeticNs1322 rk τ → ConvexMeasureNs1104 T τ → PolynomialRingsNs1090 w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · simpa using PolynomialRingsNs1934.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    obtain ⟨D, hD⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ?_⟩
    obtain ⟨H, U, P₁, r, hH, h_step_hyp_10776, h_eq_hyp_6392, h_mem_hyp_4184, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h_eq_hyp_6392, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at h_eq_hyp_6392; exact hP h_eq_hyp_6392
    have hN₁ := hN.polynomial_rings_eq_lem_88 hP hd
    have hl₁ := supp_mem_of_mvpoly_poly_lem_2 hl hP hd
    obtain ⟨Q, hPQ, h_le_hyp_4876, hQl, hQ⟩ := coreArithmeticDef_1870 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, h_step_hyp_27298, h_mem_hyp_1210, hs'', h_step_hyp_24486, h_step_hyp_34356⟩ :=
      elim hT.prop_fld_66 hT.tensor_liouville_lt_lem_4 hP₁ hPQ hl₁ hQl hN₁ h_le_hyp_4876 hs' hM'
    obtain ⟨H', h_lt_hyp_1960, h_step_hyp_23140, h_step_hyp_53608⟩ := hD hT R N' s' hR h_step_hyp_27298 h_mem_hyp_1210 hs'' h_step_hyp_24486
    refine ⟨H * H', mul_ne_zero hH h_lt_hyp_1960, h_step_hyp_10776.mul h_step_hyp_23140, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := h_mem_hyp_4184
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h_eq_hyp_6392, map_mul] at h
      have h₁ := h.polynomial_rings_eq_lem_18 hU
      rw [h_step_hyp_53608 τ ht hc (h_step_hyp_34356 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end WittJetPolynomials
