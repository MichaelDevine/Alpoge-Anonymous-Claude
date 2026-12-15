module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNotPart3
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphLePart7
public import Proofs.CombinatoricsGraph.CorollariesPrimeProdLe

@[expose] public section

namespace Corollaries

private lemma core_arithmetic_eq_of_prime_lem_76 {p m : ℕ} (hp : p.Prime) (hm : m < p ^ 2) :
    (Nat.factorial m).factorization p = m / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  rw [Nat.factorization_factorial hp (b := 2) (Nat.log_lt_of_lt_pow hm0.ne' hm)]
  simp

private lemma prod_mem_of_prime_lem_8 {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  rw [Nat.factorization_prod fun q hq => pow_ne_zero _ (hs q hq).ne_zero, Finset.sum_apply']
  split_ifs with hps
  · rw [Finset.sum_eq_single p (fun q hq hqp => by
        simp [Nat.factorization_pow, (hs q hq).factorization, hqp]) (by simp [hps])]
    simp [Nat.factorization_pow, (hs p hps).factorization]
  · refine Finset.sum_eq_zero fun q hq => ?_
    have hqp : q ≠ p := fun h => hps (h ▸ hq)
    simp [Nat.factorization_pow, (hs q hq).factorization, hqp]
private lemma core_arithmetic_le_of_prime_coprime_lem_2 {n d k y p : ℕ} (hn : 0 < n) (hp : p.Prime) (hcop : p.Coprime d)
    (hy : prodDef_106 n d k = y ^ 2) (h_le_hyp_1824 : k ≤ coreArithmeticDef_436 n d k) (hsq : coreArithmeticDef_436 n d k < p ^ 2) :
    (prodDef_106 n d k).factorization p ≤ (Nat.factorial k).factorization p +
      ((Nat.factorial k).factorization p - 2 * (Nat.factorial (k / 2)).factorization p) := by
  have h_lt_hyp_1428 : k < p ^ 2 := lt_of_le_of_lt h_le_hyp_1824 hsq
  have log_height_le_lem_26 : k / 2 / p = k / p / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [core_arithmetic_eq_of_prime_lem_76 hp h_lt_hyp_1428,
    core_arithmetic_eq_of_prime_lem_76 hp (lt_of_le_of_lt (Nat.div_le_self _ _) h_lt_hyp_1428), log_height_le_lem_26]
  have hlo := card_le_of_coprime_lem_4 n k hp.pos hcop
  have hhi := card_le_of_coprime_lem_12 n k hp.pos hcop
  have hcard := card_dvd_of_prime_lem k hn hp hsq
  have heven : (prodDef_106 n d k).factorization p = 2 * y.factorization p := by
    rw [hy, Nat.factorization_pow]
    simp
  omega

private lemma core_arithmetic_le_of_prime_lem_34 {n d k p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (h_le_hyp_7664 : p ≤ Nat.sqrt (coreArithmeticDef_436 n d k)) :
    (prodDef_106 n d k).factorization p ≤
      (Nat.factorial k).factorization p + (IsPrimeProdLePred2 (coreArithmeticDef_436 n d k)).factorization p := by
  have hmem : p ∈ (Finset.range (Nat.sqrt (coreArithmeticDef_436 n d k) + 1)).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h_le_hyp_7664), hp⟩
  have hS : (IsPrimeProdLePred2 (coreArithmeticDef_436 n d k)).factorization p = Nat.log p (coreArithmeticDef_436 n d k) := by
    unfold IsPrimeProdLePred2
    rw [prod_mem_of_prime_lem_8 (fun q hq => (Finset.mem_filter.1 hq).2)]
    simp [hmem]
  rw [hS]
  exact combinatorics_graph_le_of_prime_lem_32 k hn hp hpd
theorem prod_mem_of_coprime_lem_4 {n d k y : ℕ} (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hy : prodDef_106 n d k = y ^ 2) (hH : coreArithmeticDef_436 n d k * coreArithmeticDef_436 n d k < k ^ 3) :
    prodDef_106 n d k * ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ∣
      Nat.factorial k * (Nat.factorial k / Nat.factorial (k / 2) ^ 2) * IsPrimeProdLePred2 (coreArithmeticDef_436 n d k) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hH
    · exact hk
  have h_le_hyp_1824 : k ≤ coreArithmeticDef_436 n d k := by
    have := Nat.le_mul_of_pos_right (k - 1) hd
    unfold coreArithmeticDef_436
    omega
  have h_step_hyp_31872 : IsCoprimeLePred12 n d k y 2 := ⟨hn, hd, hnd, le_rfl, hy⟩
  have h_ne_zero_hyp_1368 : prodDef_106 n d k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le hn (Nat.le_add_right _ _))
  have hD0 : ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have h_step_hyp_50074 : Nat.factorial (k / 2) ^ 2 ∣ Nat.factorial k := by
    rw [sq]
    exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial (by omega))
  have val_fld_5594 : Nat.factorial k / Nat.factorial (k / 2) ^ 2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) h_step_hyp_50074) (by positivity)).ne'
  have hS0 : IsPrimeProdLePred2 (coreArithmeticDef_436 n d k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (Finset.mem_filter.1 hp).2.ne_zero
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero h_ne_zero_hyp_1368 hD0)
    (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) val_fld_5594) hS0)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul h_ne_zero_hyp_1368 hD0, Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) val_fld_5594) hS0,
    Nat.factorization_mul (Nat.factorial_ne_zero _) val_fld_5594, Nat.factorization_div h_step_hyp_50074, Nat.factorization_pow]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [prod_mem_of_prime_lem_8 (fun q hq => Nat.prime_of_mem_primeFactors hq)]
  have h_prod_le_hyp_10 : (if p ∈ d.primeFactors then (Nat.factorial k).factorization p else 0) ≤
      (Nat.factorial k).factorization p := by
    split_ifs <;> omega
  by_cases hA : (prodDef_106 n d k).factorization p = 0
  · rw [hA]
    omega
  have hpd : ¬ p ∣ d := by
    intro hpd
    refine hA (Nat.factorization_eq_zero_of_not_dvd fun h_step_hyp_53576 => ?_)
    rw [prodDef_106, (Nat.Prime.prime hp).dvd_finsetProd_iff] at h_step_hyp_53576
    obtain ⟨i, -, hi⟩ := h_step_hyp_53576
    have hpn : p ∣ n := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpd i)).1 hi
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hnd hpn hpd)
  have hpk : p < k := lt_of_not_ge fun hkp =>
    hA (Nat.factorization_eq_zero_of_not_dvd (core_arithmetic_dvd_of_prime_lem_6 h_step_hyp_31872 hp hkp hH))
  have h_nat_deg_hyp : p ∉ d.primeFactors := fun h => hpd (Nat.dvd_of_mem_primeFactors h)
  simp only [h_nat_deg_hyp, ite_false]
  have hcop : p.Coprime d := (Nat.Prime.coprime_iff_not_dvd hp).2 hpd
  by_cases hsq : coreArithmeticDef_436 n d k < p ^ 2
  · have := core_arithmetic_le_of_prime_coprime_lem_2 hn hp hcop hy h_le_hyp_1824 hsq
    omega
  · have := core_arithmetic_le_of_prime_lem_34 hn hp hpd (Nat.le_sqrt'.2 (not_lt.1 hsq))
    omega
end Corollaries
