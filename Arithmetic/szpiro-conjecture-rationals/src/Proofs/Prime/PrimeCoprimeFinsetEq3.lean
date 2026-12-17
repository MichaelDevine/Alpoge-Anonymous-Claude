module
public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private theorem aux_eq_lem_14058 (d : ℕ) (A B : ℤ) :
    aux_sym_2112 ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = (d : ℤ) ^ 12 * aux_sym_2112 A B := by
  unfold aux_sym_2112; ring

private theorem iff_of_prime_lem_4 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (k m : ℕ)
    (X : ℤ) : (p : ℤ) ^ k ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ^ k ∣ X := by
  refine ⟨fun h => ?_, fun h => h.mul_left _⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) ((d : ℤ) ^ m) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow k m ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
  exact hcop.dvd_of_dvd_mul_left h

private theorem iff_of_prime_lem_11 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (m : ℕ) (X : ℤ) :
    (p : ℤ) ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ∣ X := by
  simpa using iff_of_prime_lem_4 hp hpd 1 m X

private theorem eq_of_prime_lem_62 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : aux_sym_2112 A B ≠ 0) :
    auxDef_13015 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = auxDef_13015 p A B := by
  have := Fact.mk hp
  have hd : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hpd (dvd_zero p))
  have hnd : ¬ (p : ℤ) ∣ (d : ℤ) ^ 12 := by
    simpa using (iff_of_prime_lem_11 hp hpd 12 1).not.mpr (by exact_mod_cast hp.not_dvd_one)
  rw [auxDef_13015, auxDef_13015, aux_eq_lem_14058, padicValInt.mul (pow_ne_zero _ hd) hD,
    padicValInt.eq_zero_of_not_dvd hnd, zero_add]

private theorem eq_of_prime_lem_5 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : aux_sym_2112 A B ≠ 0) :
    auxDef_9711 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = auxDef_9711 p A B := by
  simp only [auxDef_9711, auxDef_1166, eq_of_prime_lem_62 hp hpd hD, aux_eq_lem_14058,
    iff_of_prime_lem_11 hp hpd]

private theorem of_prime_lem_107 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (h : auxDef_9249 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B)) : auxDef_9249 p A B := by
  simpa only [auxDef_9249, aux_eq_lem_14058, iff_of_prime_lem_11 hp hpd,
    iff_of_prime_lem_4 hp hpd] using h

private theorem aux_lem_11092 {d J : ℕ} (hd : d ≠ 0) (aux_sym_5952 : J ≠ 0) (p : ℕ) :
    (36 * d * J ^ 3).factorization p =
      (36 : ℕ).factorization p + d.factorization p + 3 * J.factorization p := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ aux_sym_5952),
    Nat.factorization_mul (by norm_num) hd, Nat.factorization_pow]
  simp

private theorem aux_ne_zero_lem_69 (hI : primeDef_159) {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0) :
    auxDef_5920 A B ≠ 0 := by
  intro h
  have h_step_18732 := (hI A B hD).1
  rw [h, mul_zero, eq_comm, Int.natAbs_eq_zero] at h_step_18732
  exact hD h_step_18732

private theorem aux_le_lem_8077 (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) :
    0 ≤ aux_sym_1667 f p e A B := by
  unfold aux_sym_1667
  split_ifs <;> positivity

private theorem aux_le_lem_9577 (hI : primeDef_159) (f : ℕ → ℤ → ℤ → ℕ) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : aux_sym_2112 A' B' ≠ 0) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hs : aux_sym_10987 p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0) :
    e ≤ (36 * d * auxDef_5920 A' B' ^ 3).factorization p ∧
      aux_sym_1667 f p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤
        (p : ℝ) ^ (auxDef_5920 A' B').factorization p := by
  obtain ⟨h_step_15218, -, -, h_step_5316⟩ := (hI A' B' hD).2 p hp
  have aux_sym_5952 := aux_ne_zero_lem_69 hI hD
  have hM := aux_lem_11092 (by omega : d ≠ 0) aux_sym_5952 p
  have h_step_48463 : p < 5 → 2 ≤ (36 : ℕ).factorization p := fun h5 => by
    rw [← hp.pow_dvd_iff_le_factorization (by norm_num)]
    interval_cases p <;> first | (norm_num at hp; done) | norm_num
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rcases Nat.lt_or_ge e 2 with aux_sym_5187 | aux_sym_5187
  · obtain rfl : e = 1 := by omega
    have aux_sym_4750 : auxDef_9249 p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
      by_contra h
      simp [aux_sym_10987, h] at hs
    refine ⟨?_, by simpa [aux_sym_1667] using one_le_pow₀ hp1⟩
    by_cases h5 : p < 5
    · have := h_step_48463 h5
      omega
    by_cases hpd : p ∣ d
    · have := (hp.dvd_iff_one_le_factorization (by omega)).mp hpd
      omega
    · have := (h_step_5316 (by omega)).mp (of_prime_lem_107 hp hpd aux_sym_4750)
      omega
  · have aux_sym_8036 : ¬ (e = 0) ∧ ¬ (e = 1) := by omega
    simp only [aux_sym_10987, aux_sym_8036.1, aux_sym_8036.2, ↓reduceIte] at hs
    split_ifs at hs with hc
    · obtain ⟨-, aux_sym_4750, h_step_23599, hidx⟩ := hc
      have hpd : ¬ p ∣ d := by
        rintro ⟨k, rfl⟩
        exact h_step_23599 ⟨Dvd.intro (k ^ 4 * A') (by push_cast; ring),
          Dvd.intro (k ^ 6 * B') (by push_cast; ring)⟩
      rw [eq_of_prime_lem_5 hp hpd hD, ← h_step_15218]         at hidx
      refine ⟨?_, ?_⟩
      · by_cases h5 : p < 5
        · have := h_step_48463 h5
          omega
        · have := (h_step_5316 (by omega)).mp (of_prime_lem_107 hp hpd aux_sym_4750)
          omega
      · simp only [aux_sym_1667, show ¬ e < 2        by omega, ↓reduceIte]
        rw [← hidx, Nat.add_sub_cancel]
        exact div_le_self (by positivity) (one_le_pow₀ hp1)
    · exact absurd rfl hs

private theorem prod_mem_lem_3 (n : ℕ) {J : ℕ} (aux_sym_5952 : J ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ J.factorization p ∣ J := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self aux_sym_5952,
    Finsupp.prod_of_support_subset (s := n.primeFactors ∪ J.factorization.support) _
      Finset.subset_union_right _ fun _ _ => pow_zero _]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left

theorem aux_lem_2195 : auxDef_7322 := by
  intro hI f d A' B' hd _ hD n hn hs
  have aux_sym_5952 := aux_ne_zero_lem_69 hI hD
  rw [aux_sym_9229, Finsupp.prod, Nat.support_factorization, Finset.prod_ne_zero_iff] at hs
  have hloc := fun p (hp : p ∈ n.primeFactors) =>
    aux_le_lem_9577 hI f hd hD (Nat.prime_of_mem_primeFactors hp)
      (((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hp)) (hs p hp)
  refine ⟨(Nat.factorization_le_iff_dvd (by omega)
    (mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) (pow_ne_zero _ aux_sym_5952))).mp ?_, ?_⟩
  · rw [Finsupp.le_def]
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact (hloc p hp).1
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      simp [hp]
  · calc prodDef_65 f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')
        = ∏ p ∈ n.primeFactors,
            aux_sym_1667 f p (n.factorization p) ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
          rw [prodDef_65, Finsupp.prod, Nat.support_factorization]
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ (auxDef_5920 A' B').factorization p :=
          Finset.prod_le_prod₀ (fun p _ => aux_le_lem_8077 f _ _ _ _) fun p hp => (hloc p hp).2
      _ ≤ auxDef_5920 A' B' := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_5952) (prod_mem_lem_3 n aux_sym_5952)

end AuxNs3019.AuxNs531
