module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

namespace Arithmetic2.AbelianHeights

private theorem core_arithmetic_eq_of_coprime_lem_2 {k M : ℕ} (h_le_hyp_9894 : 4 ∣ M) (hk : Nat.Coprime k M) :
    k % 2 = 1 := by
  have h2 : Nat.Coprime k 2 := Nat.Coprime.coprime_dvd_right (dvd_trans (by norm_num) h_le_hyp_9894) hk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have hg : Nat.gcd k 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.Coprime] at h2
    omega
  · exact h

private theorem core_arithmetic_dvd_lem_52 {M k b : ℕ} (h_le_hyp_9894 : 4 ∣ M) (hM : 0 < M) (hk : k % 2 = 1)
    (hb : M ∣ 4 * b) : M ∣ 4 * (k * b % M) ∧ 4 * (k * b % M) / M % 2 = 4 * b / M % 2 := by
  obtain ⟨m, rfl⟩ := h_le_hyp_9894
  have hm : 0 < m := by omega
  obtain ⟨t, rfl⟩ : m ∣ b := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp hb
  have h1 : k * (m * t) % (4 * m) = m * (k * t % 4) := by
    rw [show k * (m * t) = m * (k * t) by ring, show 4 * m = m * 4 by ring, Nat.mul_mod_mul_left]
  have h2 : 4 * (m * (k * t % 4)) / (4 * m) = k * t % 4 := by
    rw [show 4 * (m * (k * t % 4)) = 4 * m * (k * t % 4) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  have h3 : 4 * (m * t) / (4 * m) = t := by
    rw [← mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  rw [h1]
  refine ⟨⟨k * t % 4, by ring⟩, ?_⟩
  rw [h2, h3, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4), Nat.mul_mod, hk, one_mul, Nat.mod_mod]

private theorem core_arithmetic_eq_lem_13812 {g M k : ℕ} (hM : 0 < M) (h_le_hyp_9894 : 4 ∣ M) (hk : k % 2 = 1)
    (c : CoreArithmeticNs3768 g M) (hc : IsPolynomialRingsDvdPred2 M c) :
    IsPolynomialRingsDvdPred2 M (polynomialRingsDef_1190 hM k c) ∧
      polynomialRingsDef_768 M (polynomialRingsDef_1190 hM k c) = polynomialRingsDef_768 M c := by
  refine ⟨fun j => ⟨(hc j).1, (core_arithmetic_dvd_lem_52 h_le_hyp_9894 hM hk (hc j).2).1⟩, ?_⟩
  exact Prod.ext rfl (funext fun j => (core_arithmetic_dvd_lem_52 h_le_hyp_9894 hM hk (hc j).2).2)

theorem core_arithmetic_eq_lem_8952 : IsCoprimeLtPred2 := by
  intro g M hM k h_le_hyp_9894 hk σ hσ T hT
  obtain ⟨hq, hbij⟩ := hT
  have hodd := core_arithmetic_eq_of_coprime_lem_2 h_le_hyp_9894 hk
  have key : ∀ c ∈ T, IsPolynomialRingsDvdPred2 M (σ c) ∧ polynomialRingsDef_768 M (σ c) = polynomialRingsDef_768 M c := by
    intro c hc
    rw [hσ c]
    exact core_arithmetic_eq_lem_13812 hM h_le_hyp_9894 hodd c (hq c hc)
  refine ⟨?_, ?_⟩
  · intro d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hd
    exact (key c hc).1
  · rw [Finset.coe_map, Equiv.coe_toEmbedding]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      rw [(key c hc).2]
      exact hbij.mapsTo hc
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ h
      rw [(key c hc).2, (key d hd).2] at h
      rw [hbij.injOn hc hd h]
    · intro e he
      obtain ⟨c, hc, rfl⟩ := hbij.surjOn he
      exact ⟨σ c, ⟨c, hc, rfl⟩, (key c hc).2⟩

end Arithmetic2.AbelianHeights
