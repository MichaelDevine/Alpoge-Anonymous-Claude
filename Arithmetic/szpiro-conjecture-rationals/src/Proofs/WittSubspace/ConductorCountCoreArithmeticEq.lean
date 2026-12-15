module
public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private theorem core_arithmetic_eq_lem_21826 (d : ℕ) (A B : ℤ) :
    wittSubspaceDef_222 ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = (d : ℤ) ^ 12 * wittSubspaceDef_222 A B := by
  unfold wittSubspaceDef_222; ring

private theorem witt_subspace_iff_of_prime_lem {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (k m : ℕ)
    (X : ℤ) : (p : ℤ) ^ k ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ^ k ∣ X := by
  refine ⟨fun h => ?_, fun h => h.mul_left _⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) ((d : ℤ) ^ m) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow k m ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
  exact hcop.dvd_of_dvd_mul_left h

private theorem witt_subspace_iff_of_prime_lem_6 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (m : ℕ) (X : ℤ) :
    (p : ℤ) ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ∣ X := by
  simpa using witt_subspace_iff_of_prime_lem hp hpd 1 m X

private theorem witt_subspace_eq_of_prime_lem_64 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : wittSubspaceDef_222 A B ≠ 0) :
    padicValDef p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = padicValDef p A B := by
  have := Fact.mk hp
  have hd : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hpd (dvd_zero p))
  have hnd : ¬ (p : ℤ) ∣ (d : ℤ) ^ 12 := by
    simpa using (witt_subspace_iff_of_prime_lem_6 hp hpd 12 1).not.mpr (by exact_mod_cast hp.not_dvd_one)
  rw [padicValDef, padicValDef, core_arithmetic_eq_lem_21826, padicValInt.mul (pow_ne_zero _ hd) hD,
    padicValInt.eq_zero_of_not_dvd hnd, zero_add]

private theorem witt_subspace_eq_of_prime_lem_6 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : wittSubspaceDef_222 A B ≠ 0) :
    wittSubspaceDef_744 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = wittSubspaceDef_744 p A B := by
  simp only [wittSubspaceDef_744, IsWittSubspaceLtPred6, witt_subspace_eq_of_prime_lem_64 hp hpd hD, core_arithmetic_eq_lem_21826,
    witt_subspace_iff_of_prime_lem_6 hp hpd]

private theorem witt_subspace_prop_of_prime_lem_56 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (h : IsWittSubspaceLtPred32 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B)) : IsWittSubspaceLtPred32 p A B := by
  simpa only [IsWittSubspaceLtPred32, core_arithmetic_eq_lem_21826, witt_subspace_iff_of_prime_lem_6 hp hpd,
    witt_subspace_iff_of_prime_lem hp hpd] using h

private theorem witt_subspace_eq_lem_1152 {d J : ℕ} (hd : d ≠ 0) (matrix_eq_zero_lem_168 : J ≠ 0) (p : ℕ) :
    (36 * d * J ^ 3).factorization p =
      (36 : ℕ).factorization p + d.factorization p + 3 * J.factorization p := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ matrix_eq_zero_lem_168),
    Nat.factorization_mul (by norm_num) hd, Nat.factorization_pow]
  simp

private theorem witt_subspace_ne_zero_lem_14 (hI : IsPrimeIffPred20) {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0) :
    wittSubspaceDef_476 A B ≠ 0 := by
  intro h
  have h_le_hyp_5224 := (hI A B hD).1
  rw [h, mul_zero, eq_comm, Int.natAbs_eq_zero] at h_le_hyp_5224
  exact hD h_le_hyp_5224

private theorem witt_subspace_le_lem_1024 (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) :
    0 ≤ IsWittSubspaceLtPred12 f p e A B := by
  unfold IsWittSubspaceLtPred12
  split_ifs <;> positivity

private theorem abelian_heights_le_lem_1072 (hI : IsPrimeIffPred20) (f : ℕ → ℤ → ℤ → ℕ) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : wittSubspaceDef_222 A' B' ≠ 0) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hs : wittSubspaceDef_1056 p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0) :
    e ≤ (36 * d * wittSubspaceDef_476 A' B' ^ 3).factorization p ∧
      IsWittSubspaceLtPred12 f p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤
        (p : ℝ) ^ (wittSubspaceDef_476 A' B').factorization p := by
  obtain ⟨h_step_hyp_17242, -, -, h_step_hyp_6094⟩ := (hI A' B' hD).2 p hp
  have matrix_eq_zero_lem_168 := witt_subspace_ne_zero_lem_14 hI hD
  have hM := witt_subspace_eq_lem_1152 (by omega : d ≠ 0) matrix_eq_zero_lem_168 p
  have h_eq_hyp_8478 : p < 5 → 2 ≤ (36 : ℕ).factorization p := fun h5 => by
    rw [← hp.pow_dvd_iff_le_factorization (by norm_num)]
    interval_cases p <;> first | (norm_num at hp; done) | norm_num
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rcases Nat.lt_or_ge e 2 with matrix_linear_eq_lem_6442 | matrix_linear_eq_lem_6442
  · obtain rfl : e = 1 := by omega
    have artin_galois_eq_lem_4258 : IsWittSubspaceLtPred32 p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
      by_contra h
      simp [wittSubspaceDef_1056, h] at hs
    refine ⟨?_, by simpa [IsWittSubspaceLtPred12] using one_le_pow₀ hp1⟩
    by_cases h5 : p < 5
    · have := h_eq_hyp_8478 h5
      omega
    by_cases hpd : p ∣ d
    · have := (hp.dvd_iff_one_le_factorization (by omega)).mp hpd
      omega
    · have := (h_step_hyp_6094 (by omega)).mp (witt_subspace_prop_of_prime_lem_56 hp hpd artin_galois_eq_lem_4258)
      omega
  · have coeff_ne_zero_of_val_lem : ¬ (e = 0) ∧ ¬ (e = 1) := by omega
    simp only [wittSubspaceDef_1056, coeff_ne_zero_of_val_lem.1, coeff_ne_zero_of_val_lem.2, ↓reduceIte] at hs
    split_ifs at hs with hc
    · obtain ⟨-, artin_galois_eq_lem_4258, h_step_hyp_26672, hidx⟩ := hc
      have hpd : ¬ p ∣ d := by
        rintro ⟨k, rfl⟩
        exact h_step_hyp_26672 ⟨Dvd.intro (k ^ 4 * A') (by push_cast; ring),
          Dvd.intro (k ^ 6 * B') (by push_cast; ring)⟩
      rw [witt_subspace_eq_of_prime_lem_6 hp hpd hD, ← h_step_hyp_17242]         at hidx
      refine ⟨?_, ?_⟩
      · by_cases h5 : p < 5
        · have := h_eq_hyp_8478 h5
          omega
        · have := (h_step_hyp_6094 (by omega)).mp (witt_subspace_prop_of_prime_lem_56 hp hpd artin_galois_eq_lem_4258)
          omega
      · simp only [IsWittSubspaceLtPred12, show ¬ e < 2        by omega, ↓reduceIte]
        rw [← hidx, Nat.add_sub_cancel]
        exact div_le_self (by positivity) (one_le_pow₀ hp1)
    · exact absurd rfl hs

private theorem prod_mem_lem_34 (n : ℕ) {J : ℕ} (matrix_eq_zero_lem_168 : J ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ J.factorization p ∣ J := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self matrix_eq_zero_lem_168,
    Finsupp.prod_of_support_subset (s := n.primeFactors ∪ J.factorization.support) _
      Finset.subset_union_right _ fun _ _ => pow_zero _]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left

theorem witt_subspace_eq_lem_212 : IsCoreArithmeticEqPred1550 := by
  intro hI f d A' B' hd _ hD n hn hs
  have matrix_eq_zero_lem_168 := witt_subspace_ne_zero_lem_14 hI hD
  rw [wittSubspaceDef_884, Finsupp.prod, Nat.support_factorization, Finset.prod_ne_zero_iff] at hs
  have hloc := fun p (hp : p ∈ n.primeFactors) =>
    abelian_heights_le_lem_1072 hI f hd hD (Nat.prime_of_mem_primeFactors hp)
      (((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hp)) (hs p hp)
  refine ⟨(Nat.factorization_le_iff_dvd (by omega)
    (mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) (pow_ne_zero _ matrix_eq_zero_lem_168))).mp ?_, ?_⟩
  · rw [Finsupp.le_def]
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact (hloc p hp).1
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      simp [hp]
  · calc wittSubspaceDef_886 f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')
        = ∏ p ∈ n.primeFactors,
            IsWittSubspaceLtPred12 f p (n.factorization p) ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
          rw [wittSubspaceDef_886, Finsupp.prod, Nat.support_factorization]
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ (wittSubspaceDef_476 A' B').factorization p :=
          Finset.prod_le_prod₀ (fun p _ => witt_subspace_le_lem_1024 f _ _ _ _) fun p hp => (hloc p hp).2
      _ ≤ wittSubspaceDef_476 A' B' := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero matrix_eq_zero_lem_168) (prod_mem_lem_34 n matrix_eq_zero_lem_168)

end Corollaries.ConductorCount
