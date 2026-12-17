module
public import Proofs.Polynomial.PolyPrimeLog2

namespace AuxNs3019

open aux_sym_4157

private theorem aux_eq_zero_lem_153 {A B : ℤ} : auxDef_1567 (0 : auxDef_2138 A B) = 0 := rfl

private theorem of_prime_lem_21 (h_step_54536 : primeDef_142) {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0)
    {P : auxDef_2138 A B} {p r : ℕ} (hp : p.Prime) (hr : p ∣ auxDef_1567 (r • P)) (j : ℕ) :
    p ∣ auxDef_1567 ((j * r) • P) := by
  induction j with
  | zero => simp [aux_eq_zero_lem_153]
  | succ j ih =>
    rw [Nat.succ_mul, add_smul]
    exact (h_step_54536 A B hD p hp _ _ ih hr).2

private theorem of_prime_lem_122 (h_step_54536 : primeDef_142) {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0)
    {P : auxDef_2138 A B} {p a b : ℕ} (hp : p.Prime) (hab : b ≤ a) (ha : p ∣ auxDef_1567 (a • P))
    (hb : p ∣ auxDef_1567 (b • P)) : p ∣ auxDef_1567 ((a - b) • P) := by
  have hneg := (h_step_54536 A B hD p hp _ _ hb hb).1
  have h := (h_step_54536 A B hD p hp _ _ ha hneg).2
  have he : a • P + -(b • P) = (a - b) • P := by
    conv_lhs => rw [← Nat.sub_add_cancel hab, add_smul]
    exact add_neg_cancel_right _ _
  rwa [he] at h

private theorem lt_of_prime_lem_3 (h_step_54536 : primeDef_142) {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0)
    {P : auxDef_2138 A B} {p r : ℕ} (hp : p.Prime) (hr0 : 0 < r) (hr : p ∣ auxDef_1567 (r • P))
    (aux_sym_2099 : ∀ k, 0 < k → k < r → ¬ p ∣ auxDef_1567 (k • P)) :
    ∀ k, 0 < k → p ∣ auxDef_1567 (k • P) → r ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hpk
    rcases lt_trichotomy k r with hlt | heq | hgt
    · exact absurd hpk (aux_sym_2099 k hk hlt)
    · exact heq ▸ dvd_refl r
    · have hsub := of_prime_lem_122 h_step_54536 hD hp hgt.le hpk hr
      have hr' := ih (k - r) (by omega) (by omega) hsub
      have := Nat.dvd_add hr' (dvd_refl r)
      rwa [Nat.sub_add_cancel hgt.le] at this

private theorem of_prime_lem_52 (h_step_36126 : auxDef_4642) {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (Q : auxDef_2138 A B) (hpQ : p ∣ auxDef_1567 Q) : p ^ 2 ∣ auxDef_1567 Q := by
  cases Q with
  | zero => exact dvd_zero _
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at h1
      simpa [weierstrassDef_71] using h1
    obtain ⟨b, hb, -⟩ := h_step_36126 A B x y heq
    change p ∣ x.den at hpQ
    change p ^ 2 ∣ x.den
    rw [hb] at hpQ ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpQ) 2

private theorem prod_mem_of_prime_finset_lem_3 (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (X : ℕ)
    (h : ∀ p ∈ s, p ^ 2 ∣ X) : ∏ p ∈ s, p ^ 2 ∣ X := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have aux_sym_2720 : ∀ p ∈ s, p.Prime := fun p hp' => hs p (Finset.mem_insert_of_mem hp')
    have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow 2 2 ?_
      rw [Nat.coprime_primes (hs a (Finset.mem_insert_self a s)) (aux_sym_2720 q hq)]
      rintro rfl
      exact ha hq
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
      (ih aux_sym_2720 fun p hp' => h p (Finset.mem_insert_of_mem hp'))

public theorem aux_lem_18048 : auxDef_5918 := by
  intro h_step_54536 h_step_36126 A B hD P _ n hn aux_sym_6193
  have aux_sym_8200 : aux_sym_9553 (auxDef_1567 (n • P)) ^ 2 =
      ∏ p ∈ (auxDef_1567 (n • P)).primeFactors, p ^ 2 := by
    unfold aux_sym_9553
    exact (Finset.prod_pow _ _ _).symm
  rw [aux_sym_8200]
  refine prod_mem_of_prime_finset_lem_3 _ (fun p hp => (Nat.mem_primeFactors.mp hp).1) _ ?_
  intro p hp
  obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
  have hex : ∃ m, 0 < m ∧ p ∣ auxDef_1567 (m • P) := by
    obtain ⟨m, hm0, -, hm⟩ := aux_sym_6193 p hpp hpn
    exact ⟨m, hm0, hm⟩
  classical
  let r := Nat.find hex
  have hr : 0 < r ∧ p ∣ auxDef_1567 (r • P) := Nat.find_spec hex
  have aux_sym_2099 : ∀ k, 0 < k → k < r → ¬ p ∣ auxDef_1567 (k • P) :=
    fun k hk h_step_20869 hpk => Nat.find_min hex h_step_20869 ⟨hk, hpk⟩
  have aux_sym_2075 := lt_of_prime_lem_3 h_step_54536 hD hpp hr.1 hr.2 aux_sym_2099
  have hrn : r ∣ n := aux_sym_2075 n (by omega) hpn
  have h_step_32803 : r < n := by
    obtain ⟨m, hm0, hmn, hm⟩ := aux_sym_6193 p hpp hpn
    exact lt_of_le_of_lt (Nat.le_of_dvd hm0 (aux_sym_2075 m hm0 hm)) hmn
  obtain ⟨t, ht⟩ := hrn
  have aux_sym_4050 : 2 ≤ t := by
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> simp_all
    · exact h
  set l := t.minFac with hl
  have aux_sym_2101 : l.Prime := Nat.minFac_prime (by omega)
  have hlt : l ∣ t := Nat.minFac_dvd t
  have hln : l ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨aux_sym_2101, ht ▸ dvd_mul_of_dvd_right hlt r, by omega⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hln)
  apply of_prime_lem_52 h_step_36126 hpp
  obtain ⟨u, hu⟩ := hlt
  have hnl : n / l = u * r := by
    rw [ht, hu, mul_comm l u, ← mul_assoc, Nat.mul_div_cancel _ aux_sym_2101.pos, mul_comm]
  rw [hnl]
  exact of_prime_lem_21 h_step_54536 hD hpp hr.2 u

end AuxNs3019
