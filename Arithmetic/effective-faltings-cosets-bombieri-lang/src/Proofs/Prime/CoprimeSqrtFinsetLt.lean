module
public import Proofs.Prime.PrimeCoprimeLogEq3
public import Proofs.Prime.PrimeLogListLe
public import Proofs.Finset.FinsetProdLe3
public import Proofs.Finset.FinsetProdNe
public import Proofs.General.LogSqrtLt

@[expose] public section

namespace AuxNs3019

private theorem aux_lt_lem_451 (k : ℕ) :
    0 < Nat.factorial k / Nat.factorial (k / 2) ^ 2 := by
  refine Nat.div_pos ?_ (by positivity)
  have h1 : Nat.factorial (k / 2) ≤ Nat.factorial (k - k / 2) := Nat.factorial_le (by omega)
  have h2 : Nat.factorial (k / 2) * Nat.factorial (k - k / 2) ≤ Nat.factorial k := by
    have h := Nat.factorial_mul_factorial_dvd_factorial_add (k / 2) (k - k / 2)
    rw [show k / 2 + (k - k / 2) = k by omega] at h
    exact Nat.le_of_dvd (Nat.factorial_pos k) h
  calc Nat.factorial (k / 2) ^ 2 = Nat.factorial (k / 2) * Nat.factorial (k / 2) := sq _
    _ ≤ Nat.factorial (k / 2) * Nat.factorial (k - k / 2) := Nat.mul_le_mul_left _ h1
    _ ≤ Nat.factorial k := h2

private theorem sqrt_prod_le_of_coprime_lem {n d k y : ℕ} (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hy : finsetProdDef_22 n d k = y ^ 2) (hH : auxDef_2036 n d k * auxDef_2036 n d k < k ^ 3) :
    finsetProdDef_22 n d k * ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ≤
      Nat.factorial k * ((k + 1) * 2 ^ k) * auxDef_2036 n d k ^ Nat.sqrt (auxDef_2036 n d k) := by
  have hS : 0 < primeLogSqrtDef (auxDef_2036 n d k) :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.1 hp).2.pos _
  have hU : 0 < Nat.factorial k * (Nat.factorial k / Nat.factorial (k / 2) ^ 2) *
      primeLogSqrtDef (auxDef_2036 n d k) :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) (aux_lt_lem_451 k)) hS
  calc _ ≤ Nat.factorial k * (Nat.factorial k / Nat.factorial (k / 2) ^ 2) *
        primeLogSqrtDef (auxDef_2036 n d k) :=
        Nat.le_of_dvd hU (prod_mem_of_coprime_lem_2 hn hd hnd hy hH)
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (aux_le_lem_5453 k))
        (sqrt_le_lem_30 _)

theorem coprime_lt_lem : ∃ K : ℕ, ∀ n d k y : ℕ, 0 < n → 0 < d → n.Coprime d → finsetProdDef_22 n d k = y ^ 2 →
    auxDef_2036 n d k * auxDef_2036 n d k < k ^ 3 → k < K := by
  obtain ⟨K₁, hK₁⟩ := sqrt_lt_lem_4 (show 2 < 3 by norm_num)
  obtain ⟨K₂, hK₂⟩ := sqrt_lt_lem_4 (show 1 < 2 by norm_num)
  obtain ⟨K₃, hK₃⟩ := sqrt_lt_lem_4 (show 2 < 4 by norm_num)
  refine ⟨max (max K₁ K₂) (max K₃ 3), fun n d k y hn hd hnd hy hH => ?_⟩
  by_contra hk
  simp only [not_lt, max_le_iff] at hk
  obtain ⟨⟨hk₁, hk₂⟩, hk₃, hk⟩ := hk
  have hU := sqrt_prod_le_of_coprime_lem hn hd hnd hy hH
  have hD : 0 < ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  generalize auxDef_2036 n d k = H at hU hH
  have l₁ := hK₁ k hk₁ H hH
  have l₂ := hK₂ k hk₂ H hH
  have l₃ := hK₃ k hk₃ H hH
  generalize H ^ Nat.sqrt H = T at hU l₁ l₂ l₃
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hfac : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
  have hm : 0 < Nat.factorial m := Nat.factorial_pos m
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | hd₃
  · by_cases hnk : m + 1 < n
    · have hP : finsetProdDef_22 n 1 (m + 1) ≤ Nat.factorial (m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T :=
        le_trans (Nat.le_mul_of_pos_right _ hD) hU
      have hc : Nat.centralBinom (m + 1) ≤ (m + 1 + 1) * 2 ^ (m + 1) * T := by
        have h := le_trans (aux_le_lem_5681 hnk) hP
        rw [mul_assoc (Nat.factorial _)] at h
        exact le_of_mul_le_mul_left h (Nat.factorial_pos _)
      have h4 : 4 ^ (m + 1) ≤ 64 * (m + 1 + 1) ^ 4 * 2 ^ (m + 1) * T := by
        calc 4 ^ (m + 1) ≤ (2 * (m + 1) + 1) * Nat.centralBinom (m + 1) :=
              Nat.four_pow_le_two_mul_add_one_mul_centralBinom (m + 1)
          _ ≤ (2 * (m + 1) + 1) * ((m + 1 + 1) * 2 ^ (m + 1) * T) := Nat.mul_le_mul_left _ hc
          _ = ((2 * (m + 1) + 1) * (m + 1 + 1)) * (2 ^ (m + 1) * T) := by ring
          _ ≤ 64 * (m + 1 + 1) ^ 4 * (2 ^ (m + 1) * T) := Nat.mul_le_mul_right _ (by nlinarith)
          _ = _ := by ring
      exact absurd (lt_of_le_of_lt h4 l₃) (lt_irrefl _)
    · exact aux_ne_lem_102 hn (not_lt.1 hnk) (by omega) le_rfl hy
  · have h2 : ∏ p ∈ (2 : ℕ).primeFactors, p ^ (Nat.factorial (m + 1)).factorization p =
        2 ^ (Nat.factorial (m + 1)).factorization 2 := by
      rw [Nat.prime_two.primeFactors, Finset.prod_singleton]
    rw [h2] at hU
    have aux_sym_8976 := aux_le_lem_5580 2 (m + 1) hn
    rw [Nat.add_sub_cancel] at aux_sym_8976
    have htwo := aux_le_lem_10226 (m + 1)
    generalize (Nat.factorial (m + 1)).factorization 2 = f at hU htwo
    have h5 : 2 ^ m * Nat.factorial m * 2 ^ f ≤
        (m + 1) * Nat.factorial m * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      rw [← hfac]; exact le_trans (Nat.mul_le_mul_right _ aux_sym_8976) hU
    have aux_sym_10106 : 2 ^ m * 2 ^ f ≤ (m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      refine le_of_mul_le_mul_left ?_ hm
      calc Nat.factorial m * (2 ^ m * 2 ^ f) = 2 ^ m * Nat.factorial m * 2 ^ f := by ring
        _ ≤ _ := h5
        _ = _ := by ring
    have h7 : 2 ^ (m + 1) * 2 ^ (m + 1) ≤ 2 ^ (m + 1) * (64 * (m + 1 + 1) ^ 4 * 1 ^ (m + 1) * T) := by
      calc 2 ^ (m + 1) * 2 ^ (m + 1) ≤ 2 ^ (m + 1) * (2 * (m + 1 + 1) * 2 ^ f) :=
            Nat.mul_le_mul_left _ htwo
        _ = 4 * (m + 1 + 1) * (2 ^ m * 2 ^ f) := by ring
        _ ≤ 4 * (m + 1 + 1) * ((m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T) := Nat.mul_le_mul_left _ aux_sym_10106
        _ = 2 ^ (m + 1) * ((4 * (m + 1) * (m + 1 + 1) ^ 2) * T) := by ring
        _ ≤ 2 ^ (m + 1) * (64 * (m + 1 + 1) ^ 4 * 1 ^ (m + 1) * T) := by
          rw [one_pow, mul_one]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by nlinarith))
    have h_step_21241 := le_of_mul_le_mul_left h7 (by positivity)
    exact absurd (lt_of_le_of_lt h_step_21241 l₂) (lt_irrefl _)
  · have aux_sym_8976 := aux_le_lem_5580 d (m + 1) hn
    rw [Nat.add_sub_cancel] at aux_sym_8976
    have h3 : 3 ^ m * Nat.factorial m ≤ (m + 1) * Nat.factorial m * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      rw [← hfac]
      calc 3 ^ m * Nat.factorial m ≤ d ^ m * Nat.factorial m :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd₃ m)
        _ ≤ finsetProdDef_22 n d (m + 1) := aux_sym_8976
        _ ≤ _ := le_trans (Nat.le_mul_of_pos_right _ hD) hU
    have h4 : 3 ^ m ≤ (m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      refine le_of_mul_le_mul_left ?_ hm
      calc Nat.factorial m * 3 ^ m = 3 ^ m * Nat.factorial m := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    have h5 : 3 ^ (m + 1) ≤ 64 * (m + 1 + 1) ^ 4 * 2 ^ (m + 1) * T := by
      calc 3 ^ (m + 1) = 3 * 3 ^ m := by ring
        _ ≤ 3 * ((m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T) := Nat.mul_le_mul_left _ h4
        _ = (3 * (m + 1) * (m + 1 + 1)) * (2 ^ (m + 1) * T) := by ring
        _ ≤ 64 * (m + 1 + 1) ^ 4 * (2 ^ (m + 1) * T) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by ring
    exact absurd (lt_of_le_of_lt h5 l₁) (lt_irrefl _)

end AuxNs3019
