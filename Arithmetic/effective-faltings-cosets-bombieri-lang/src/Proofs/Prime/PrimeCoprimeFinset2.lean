module
public import Proofs.Prime.CoprimeFinsetProd

@[expose] public section

namespace AuxNs3019

private theorem of_prime_lem_162 {n d k p a b : ℕ} (hp : p.Prime) (hkp : k ≤ p) (hpd : ¬ p ∣ d)
    (hab : a < b) (h_step_2843 : b < k) (ha : p ∣ n + a * d) (hb : p ∣ n + b * d) : False := by
  have hsplit : n + b * d = n + a * d + (b - a) * d := by
    rw [add_assoc, ← add_mul, Nat.add_sub_cancel' hab.le]
  rw [hsplit] at hb
  rcases (Nat.Prime.dvd_mul hp).mp ((Nat.dvd_add_right ha).mp hb) with h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) h
    omega
  · exact hpd h

theorem of_prime_lem_83 {n d k y l p i : ℕ} (h : coprimeDef_18 n d k y l) (hp : p.Prime) (hkp : k ≤ p)
    (hi : i < k) (hpi : p ∣ n + i * d) : p ^ 2 ∣ n + i * d := by
  obtain ⟨-, -, hcop, hl, aux_sym_8200⟩ := h
  have hpd : ¬ p ∣ d := fun hpd => by
    have hpn : p ∣ n := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpd i)).mp hpi
    exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn hpd))
  have hmem : i ∈ Finset.range k := Finset.mem_range.mpr hi
  have h_step_18039 : Nat.Coprime (p ^ 2) (∏ j ∈ (Finset.range k).erase i, (n + j * d)) := by
    refine Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right fun j hj => ?_)
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hpj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    have hjk := Finset.mem_range.mp hj
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · exact of_prime_lem_162 hp hkp hpd hlt hi hpj hpi
    · exact of_prime_lem_162 hp hkp hpd hlt hjk hpi hpj
  have hpy : p ∣ y := by
    refine hp.dvd_of_dvd_pow (n := l) ?_
    rw [← aux_sym_8200]
    exact hpi.trans (Finset.dvd_prod_of_mem _ hmem)
  have hsq : p ^ 2 ∣ finsetProdDef_22 n d k := by
    rw [aux_sym_8200]
    exact (pow_dvd_pow p hl).trans (pow_dvd_pow_of_dvd hpy l)
  rw [finsetProdDef_22, ← Finset.mul_prod_erase _ _ hmem] at hsq
  exact h_step_18039.dvd_of_dvd_mul_right hsq

theorem of_prime_lem_10 {n d k y l p : ℕ} (h : coprimeDef_18 n d k y l) (hp : p.Prime) (hkp : k ≤ p)
    (hH : auxDef_2036 n d k * auxDef_2036 n d k < k ^ 3) : ¬ p ∣ finsetProdDef_22 n d k := by
  intro hdvd
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  have hik := Finset.mem_range.mp hi
  have hsq := of_prime_lem_83 h hp hkp hik hpi
  have hle : p ^ 2 ≤ auxDef_2036 n d k := by
    refine (Nat.le_of_dvd (Nat.add_pos_left h.1 _) hsq).trans ?_
    unfold auxDef_2036
    have : i ≤ k - 1 := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d this) n
  have h1 : p ^ 2 * p ^ 2 ≤ auxDef_2036 n d k * auxDef_2036 n d k := Nat.mul_le_mul hle hle
  have h2 : p ^ 3 ≤ p ^ 2 * p ^ 2 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp.pos (by norm_num)
  have h3 : k ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hkp 3
  exact absurd (lt_of_le_of_lt (h2.trans h1) hH) (not_lt.mpr h3)

end AuxNs3019
