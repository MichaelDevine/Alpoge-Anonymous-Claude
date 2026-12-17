module
public import Foundations.MvPolynomial.MvpolyPolyAlgHomEqZero2
public import Foundations.MvPolynomial.MvpolyPolyIdeal
public import Foundations.MvPolynomial.MvpolyPolyRingHomLe2

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

theorem mvpoly_alg_hom_ne_zero_lem_2 (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, AuxNs4561 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → AuxNs5760 w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ AuxNs5760 w D H ∧
        ∀ τ, AuxNs2322 rk τ → AuxNs3561 T τ → AuxNs3256 w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, ?_⟩
    intro σ α k _ _ w rk T _ P N s hP hl _ hs _
    refine ⟨1, one_ne_zero, by rw [← C_1]; exact AuxNs5760.C 0 1, fun τ _ _ aux_sym_1561 => ?_⟩
    simp only [Nat.not_lt_zero, Set.ofPred_false, supported_empty] at hl
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hl
    rw [AlgHom.commutes, algebraMap_eq] at aux_sym_1561
    have := aux_sym_1561 0 (by simpa using hP)
    simp at this
    omega
  | succ l ih =>
    obtain ⟨D₁, h_step_41229⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D₁, ?_⟩
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H₀, U, P₁, r, h_step_265, h_step_47617, rfl, hU, hsq⟩ := split w hP hN hs hM
    have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul hP
    have hN₁ : AuxNs5760 w N P₁ := hN.aux_sym_339 hP (dvd_mul_left P₁ U)
    have hl₁ := mem_of_mvpoly_lem_3 hl hP (dvd_mul_left P₁ U)
    obtain ⟨Q, hPQ, h_step_17581, hQl, hQ⟩ := aux_decl_796 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      fun F a hF ha => by have := hsq F a hF ha; omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      hM.trans (by rw [mul_assoc, mul_left_comm]; exact Nat.mul_le_mul_left M (by omega))
    obtain ⟨R, N', s', hR, h_step_24145, h_step_14946, hs', hN', h_step_38997⟩ :=
      elim hT.aux_sym_717 hT.aux_sym_2180 hP₁ hPQ hl₁ hQl hN₁ h_step_17581 (by omega) hM'
    obtain ⟨H₁, hH₁, h_step_50550, h_step_7923⟩ := h_step_41229 hT R N' s' hR h_step_24145 h_step_14946 hs' hN'
    refine ⟨H₀ * H₁, mul_ne_zero h_step_265 hH₁, h_step_47617.mul h_step_50550, fun τ hτ hc aux_sym_1561 => ?_⟩
    rw [map_mul, map_mul]
    by_cases h0 : constantCoeff (τ H₀) = 0
    · rw [h0, zero_mul]
    have hd := map_dvd constantCoeff (map_dvd τ hU)
    rw [map_pow, map_pow] at hd
    have h_step_26315 := AuxNs3256.aux_lem_43 (by rwa [map_mul] at aux_sym_1561) fun h => h0 <|
      eq_zero_of_pow_eq_zero (by rwa [h, zero_dvd_iff] at hd)
    rw [h_step_7923 τ hτ hc (h_step_38997 τ hτ (h_step_26315.mono (Nat.sub_le _ _)) (hQ τ hc s h_step_26315)), mul_zero]
end aux_sym_6310
