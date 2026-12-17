module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.General.LogLe76

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs92

theorem le_of_galois_number_field_lem_3 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)
    (ω : AuxNs26) {aux_sym_9424 m : ℕ} {T η : ℝ} {K aux_sym_8546 h_step_27130 aux_sym_3305 W h_step_54841 : ℕ} (hT : 200 ≤ T) (hA1 : 1 ≤ aux_sym_8546)
    (hAB : 4 * (aux_sym_8546 + 1) ≤ h_step_27130) (h_step_7981 : aux_sym_8546 ≤ h_step_54841) (hBg : 1 ≤ aux_sym_3305) (hm : 1 ≤ m)
    (h_step_28351 : ω.AuxNs381 aux_sym_9424 (2 * aux_sym_9424)) (h_step_56121 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (aux_sym_9424 : ℝ)) ≤ T)
    (h_step_28299 : Real.log (2 * (aux_sym_9424 : ℝ)) ≤ T) (hΛ : T ^ ((aux_sym_3305 + aux_sym_8546) * 20) ≤ ω.Λ) (h_step_25833 : 0 < η)
    (h_step_5704 : η ≤ 1 / 50) (h_step_2236 : (K : ℝ) ≤ T) (h_step_41230 : Real.exp (K * η) ≤ T) (hYW : T ^ W ≤ (aux_sym_9424 : ℝ))
    (h_step_24800 : T ^ W ≤ ω.Λ) (h_step_12496 : w.AuxNs1736 ω aux_sym_9424 (T ^ h_step_54841)⁻¹) (aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ T) :
    ∃ (sc sc₁ : AuxStruct286) (g : aux_sym_6503), sc.ω = ω ∧ sc.n = 2 * m ∧ sc.T = T ∧ sc.e = (T ^ aux_sym_8546)⁻¹ ∧
      sc.τ = (T ^ h_step_27130)⁻¹ ∧ sc.G = T ^ aux_sym_3305 ∧ sc.lo = aux_sym_9424 ∧ sc.Y = 2 * aux_sym_9424 ∧
      sc₁.ω = ω ∧ sc₁.n = 1 ∧ sc₁.T = T ∧ sc₁.e = (T ^ aux_sym_8546)⁻¹ ∧ sc₁.τ = (T ^ h_step_27130)⁻¹ ∧ sc₁.G = T ^ aux_sym_3305 ∧
      sc₁.lo = aux_sym_9424 ∧ sc₁.Y = 2 * aux_sym_9424 ∧ g.β = T ^ h_step_27130 ∧ g.η = η ∧ g.K = K ∧
      (∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_step_27130 → (T ^ h_step_27130 * T₀) ^ j ≤ T ^ W →
        (T ^ h_step_54841)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.AuxNs5751 j sc g T₀) ∧
      ∀ j : ℕ, j ≤ aux_sym_8546 → (T ^ h_step_27130 * T) ^ j ≤ T ^ W → w.AuxNs3444 j sc g := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_24761 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ aux_sym_9572 h
  have h_step_41466 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos aux_sym_4786 n
  have h_step_27005 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := h_step_24761 1 n h; rwa [pow_one] at this
  have h_step_41943 : T ≤ T ^ aux_sym_3305 := h_step_27005 aux_sym_3305 hBg
  have h_step_14050 : (T ^ aux_sym_8546)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ aux_sym_4786 (h_step_27005 aux_sym_8546 hA1)
  have h_step_13443 : (T ^ h_step_27130)⁻¹ ≤ ((T ^ aux_sym_8546)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (h_step_41466 _) (h_step_24761 _ _ (by omega))
  have h_step_8271 : (T ^ aux_sym_3305 / (T ^ aux_sym_8546)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hΛ
  obtain ⟨sc, h_step_52853, h_step_35295, h_step_54245, h_step_3586, h_step_31049, h_step_20654, h_step_19086, h_step_30931⟩ := eq_of_log_lem_5 ω h_step_28351 (by omega)
    h_step_56121 (by linarith) h_step_41943 (inv_pos.2 (h_step_41466 aux_sym_8546)) h_step_14050 (inv_pos.2 (h_step_41466 h_step_27130)) h_step_13443 h_step_8271
  obtain ⟨sc₁, h_step_31824, h_step_40022, h_step_53592, h_step_17385, h_step_7975, h_step_33630, h_step_25026, h_step_42335⟩ := eq_of_log_lem_5 ω h_step_28351 le_rfl
    (by rw [Nat.cast_one, one_mul]; exact h_step_28299) (by linarith) h_step_41943 (inv_pos.2 (h_step_41466 aux_sym_8546)) h_step_14050
    (inv_pos.2 (h_step_41466 h_step_27130)) h_step_13443 h_step_8271
  obtain ⟨g, h_step_17464, h_step_27380, h_step_18697⟩ : ∃ g : aux_sym_6503, g.β = T ^ h_step_27130 ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ h_step_27130, η, K, h_step_41466 h_step_27130, h_step_25833, h_step_5704⟩, rfl, rfl, rfl⟩
  have h_step_10817 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_step_27130 → (T ^ h_step_27130 * T₀) ^ j ≤ T ^ W →
      (T ^ h_step_54841)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.AuxNs5751 j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    have h_step_7003 := AuxNs1686.AuxNs1736.mono w h4 h_step_12496
    refine ⟨?_, ?_, aux_sym_10160.trans h1⟩
    · unfold aux_sym_4585
      rw [h_step_18697, h_step_27380, h_step_17464, h_step_19086, h_step_52853, h_step_30931, Nat.floor_natCast]
      exact ⟨h_step_2236.trans h1, h_step_41230.trans h1, h2, h3.trans hYW, h3.trans h_step_24800, rfl, h_step_7003.1, le_rfl⟩
    · rw [h_step_52853, h_step_19086, Nat.floor_natCast]; exact h_step_7003
  refine ⟨sc, sc₁, g, h_step_52853, h_step_35295, h_step_54245, h_step_3586, h_step_31049, h_step_20654, h_step_19086, h_step_30931, h_step_31824, h_step_40022, h_step_53592, h_step_17385, h_step_7975, h_step_33630,
    h_step_25026, h_step_42335, h_step_17464, h_step_27380, h_step_18697, h_step_10817, fun j hj h3 => ?_⟩
  have hwl : w.AuxNs5751 j sc g sc.T := by
    rw [h_step_54245]
    exact h_step_10817 j T le_rfl (h_step_24761 _ _ (by omega)) h3 (inv_anti₀ (h_step_41466 j) (h_step_24761 _ _ (by omega)))
  refine ⟨⟨⟨?_, ?_⟩, hwl.1⟩, hwl⟩
  · rw [h_step_3586, h_step_54245]; exact inv_anti₀ (h_step_41466 j) (h_step_24761 _ _ hj)
  · rw [h_step_17464, h_step_31049]

end aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs92
