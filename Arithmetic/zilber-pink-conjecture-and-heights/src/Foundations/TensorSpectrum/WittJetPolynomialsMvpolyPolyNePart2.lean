module
public import Foundations.TensorSpectrum.WittJetPolynomialsMvpolyPolyEqPart2
public import Foundations.WittJets.WittJetPolynomialsMvpolyPoly1112Part2
public import Foundations.TensorSpectrum.WittJetPolynomialsNatDegLePart2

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
    refine ⟨0, ?_⟩
    intro σ α k _ _ w rk T _ P N s hP hl _ hs _
    refine ⟨1, one_ne_zero, by rw [← C_1]; exact PolynomialRingsNs1934.C 0 1, fun τ _ _ IsSumExistsPred28 => ?_⟩
    simp only [Nat.not_lt_zero, Set.ofPred_false, supported_empty] at hl
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hl
    rw [AlgHom.commutes, algebraMap_eq] at IsSumExistsPred28
    have := IsSumExistsPred28 0 (by simpa using hP)
    simp at this
    omega
  | succ l ih =>
    obtain ⟨D₁, h_le_hyp_11480⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D₁, ?_⟩
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H₀, U, P₁, r, h_step_hyp_334, h_step_hyp_53800, rfl, hU, hsq⟩ := split w hP hN hs hM
    have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul hP
    have hN₁ : PolynomialRingsNs1934 w N P₁ := hN.polynomial_rings_eq_lem_88 hP (dvd_mul_left P₁ U)
    have hl₁ := supp_mem_of_mvpoly_poly_lem_2 hl hP (dvd_mul_left P₁ U)
    obtain ⟨Q, hPQ, h_le_hyp_4876, hQl, hQ⟩ := coreArithmeticDef_1870 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      fun F a hF ha => by have := hsq F a hF ha; omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      hM.trans (by rw [mul_assoc, mul_left_comm]; exact Nat.mul_le_mul_left M (by omega))
    obtain ⟨R, N', s', hR, h_step_hyp_27298, h_mem_hyp_1210, hs', hN', h_le_hyp_10906⟩ :=
      elim hT.prop_fld_66 hT.tensor_liouville_lt_lem_4 hP₁ hPQ hl₁ hQl hN₁ h_le_hyp_4876 (by omega) hM'
    obtain ⟨H₁, hH₁, h_step_hyp_57110, h_step_hyp_9002⟩ := h_le_hyp_11480 hT R N' s' hR h_step_hyp_27298 h_mem_hyp_1210 hs' hN'
    refine ⟨H₀ * H₁, mul_ne_zero h_step_hyp_334 hH₁, h_step_hyp_53800.mul h_step_hyp_57110, fun τ hτ hc IsSumExistsPred28 => ?_⟩
    rw [map_mul, map_mul]
    by_cases h0 : constantCoeff (τ H₀) = 0
    · rw [h0, zero_mul]
    have hd := map_dvd constantCoeff (map_dvd τ hU)
    rw [map_pow, map_pow] at hd
    have h_abs_lt_hyp_24 := PolynomialRingsNs1090.polynomial_rings_eq_lem_18 (by rwa [map_mul] at IsSumExistsPred28) fun h => h0 <|
      eq_zero_of_pow_eq_zero (by rwa [h, zero_dvd_iff] at hd)
    rw [h_step_hyp_9002 τ hτ hc (h_le_hyp_10906 τ hτ (h_abs_lt_hyp_24.mono (Nat.sub_le _ _)) (hQ τ hc s h_abs_lt_hyp_24)), mul_zero]
end WittJetPolynomials
