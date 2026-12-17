module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

private theorem eq_of_coprime_lem_2 {k M : ℕ} (h_step_35330 : 4 ∣ M) (hk : Nat.Coprime k M) :
    k % 2 = 1 := by
  have h2 : Nat.Coprime k 2 := Nat.Coprime.coprime_dvd_right (dvd_trans (by norm_num) h_step_35330) hk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have hg : Nat.gcd k 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.Coprime] at h2
    omega
  · exact h

private theorem aux_eq_lem_6160 {M k b : ℕ} (h_step_35330 : 4 ∣ M) (hM : 0 < M) (hk : k % 2 = 1)
    (hb : M ∣ 4 * b) : M ∣ 4 * (k * b % M) ∧ 4 * (k * b % M) / M % 2 = 4 * b / M % 2 := by
  obtain ⟨m, rfl⟩ := h_step_35330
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

private theorem aux_eq_lem_8894 {g M k : ℕ} (hM : 0 < M) (h_step_35330 : 4 ∣ M) (hk : k % 2 = 1)
    (c : aux_sym_10374 g M) (hc : auxDef_6642 M c) :
    auxDef_6642 M (auxDef_13416 hM k c) ∧
      auxDef_8465 M (auxDef_13416 hM k c) = auxDef_8465 M c := by
  refine ⟨fun j => ⟨(hc j).1, (aux_eq_lem_6160 h_step_35330 hM hk (hc j).2).1⟩, ?_⟩
  exact Prod.ext rfl (funext fun j => (aux_eq_lem_6160 h_step_35330 hM hk (hc j).2).2)

theorem aux_lem_11605 : coprimeFinsetDef := by
  intro g M hM k h_step_35330 hk σ hσ T hT
  obtain ⟨hq, hbij⟩ := hT
  have hodd := eq_of_coprime_lem_2 h_step_35330 hk
  have key : ∀ c ∈ T, auxDef_6642 M (σ c) ∧ auxDef_8465 M (σ c) = auxDef_8465 M c := by
    intro c hc
    rw [hσ c]
    exact aux_eq_lem_8894 hM h_step_35330 hodd c (hq c hc)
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

end aux_sym_5167.aux_sym_6953
