module
public import Foundations.MvPolynomial.MvpolyPolyAlgHomEqZero
public import Foundations.MvPolynomial.MvpolyPolySubmodule
public import Foundations.MvPolynomial.MvpolyPolyRingHomLe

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
    refine ⟨0, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · simpa using AuxNs5760.C (w := w) 0 (1 : k)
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
    obtain ⟨H, U, P₁, r, hH, h_step_9457, h_step_36880, h_step_54005, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h_step_36880, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at h_step_36880; exact hP h_step_36880
    have hN₁ := hN.aux_sym_339 hP hd
    have hl₁ := mem_of_mvpoly_lem_3 hl hP hd
    obtain ⟨Q, hPQ, h_step_17581, hQl, hQ⟩ := aux_decl_796 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, h_step_24145, h_step_14946, hs'', h_step_21684, h_step_30274⟩ :=
      elim hT.aux_sym_717 hT.aux_sym_2180 hP₁ hPQ hl₁ hQl hN₁ h_step_17581 hs' hM'
    obtain ⟨H', h_step_47210, h_step_20487, h_step_47451⟩ := hD hT R N' s' hR h_step_24145 h_step_14946 hs'' h_step_21684
    refine ⟨H * H', mul_ne_zero hH h_step_47210, h_step_9457.mul h_step_20487, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := h_step_54005
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h_step_36880, map_mul] at h
      have h₁ := h.aux_lem_43 hU
      rw [h_step_47451 τ ht hc (h_step_30274 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end aux_sym_6310
