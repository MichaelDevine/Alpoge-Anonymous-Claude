module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

namespace Arithmetic2.Roth

theorem prod_mem_lem_102 (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (q : ℕ) :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l).factorization q =
      if P q then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun l hl =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).ne_zero),
    Finsupp.finset_sum_apply]
  have h : ∀ l ∈ n.primeFactors.filter P,
      (l ^ n.factorization l).factorization q = if l = q then n.factorization l else 0 := by
    intro l hl
    rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).factorization_pow,
      Finsupp.single_apply]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  by_cases hq : q ∈ n.primeFactors
  · simp [Finset.mem_filter, hq]
  · have h0 : n.factorization q = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq
    simp [Finset.mem_filter, hq, h0]

theorem prod_ne_zero_lem_10 (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l hl =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).ne_zero

theorem prod_mem_lem_124 (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  refine (Nat.factorization_le_iff_dvd (prod_ne_zero_lem_10 n P) hn).1
    (Finsupp.le_def.2 fun q => ?_)
  rw [prod_mem_lem_102]
  split_ifs <;> simp

theorem core_arithmetic_ne_zero_lem_82 : IsPrimeCoprimeNeZeroPred2 := by
  intro a₀ y m ha hy hm hk
  have hA : a₀.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ha
  have hY : y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hy
  have hM : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  have hk' : ∀ l k : ℕ, l.Prime → l ^ k ∣ y.natAbs → l ^ k ∣ m.natAbs → l ^ k ∣ a₀.natAbs := by
    intro l k hl h1 h2
    have h := hk l k hl (by exact_mod_cast Int.ofNat_dvd_left.2 h1)
      (by exact_mod_cast Int.ofNat_dvd_left.2 h2)
    exact Int.ofNat_dvd_left.1 (by exact_mod_cast h)
  have h_eq_hyp_7304 : IsProdLePred4 a₀ y m ∣ y.natAbs := prod_mem_lem_124 _ _
  have val_fld_5594 : IsProdLePred4 a₀ y m ≠ 0 := prod_ne_zero_lem_10 _ _
  have h_step_hyp_35444 : ∀ q, (IsProdLePred4 a₀ y m).factorization q =
      if q ∣ m.natAbs ∧ y.natAbs.factorization q ≤ a₀.natAbs.factorization q
      then y.natAbs.factorization q else 0 := fun q => prod_mem_lem_102 _ _ q
  have h1 : wittSubspaceDef_428 a₀ y m * IsProdLePred4 a₀ y m = y.natAbs := Nat.div_mul_cancel h_eq_hyp_7304
  have h_le_hyp_6554 : wittSubspaceDef_428 a₀ y m ≠ 0 := fun h => hY (by rw [← h1, h, zero_mul])
  have h_le_hyp_3910 : ∀ q, (wittSubspaceDef_428 a₀ y m).factorization q =
      if q ∣ m.natAbs ∧ y.natAbs.factorization q ≤ a₀.natAbs.factorization q
      then 0 else y.natAbs.factorization q := by
    intro q
    show (y.natAbs / IsProdLePred4 a₀ y m).factorization q = _
    rw [Nat.factorization_div h_eq_hyp_7304, Finsupp.tsub_apply, h_step_hyp_35444]
    split_ifs <;> simp
  have h2 : IsProdLePred4 a₀ y m ∣ a₀.natAbs := by
    refine (Nat.factorization_le_iff_dvd val_fld_5594 hA).1 (Finsupp.le_def.2 fun q => ?_)
    rw [h_step_hyp_35444]
    split_ifs with h
    · exact h.2
    · exact Nat.zero_le _
  have h3 : prodDef_60 a₀ y m ∣ m.natAbs := prod_mem_lem_124 _ _
  have hS0 : prodDef_60 a₀ y m ≠ 0 := prod_ne_zero_lem_10 _ _
  have h_eq_hyp_9568 : ∀ q, (prodDef_60 a₀ y m).factorization q =
      if ¬ q ∣ wittSubspaceDef_428 a₀ y m then m.natAbs.factorization q else 0 :=
    fun q => prod_mem_lem_102 _ _ q
  have h4 : m.natAbs / prodDef_60 a₀ y m ∣ a₀.natAbs := by
    have hD0 : m.natAbs / prodDef_60 a₀ y m ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) h3) (Nat.pos_of_ne_zero hS0)).ne'
    refine (Nat.factorization_le_iff_dvd hD0 hA).1 (Finsupp.le_def.2 fun q => ?_)
    rw [Nat.factorization_div h3, Finsupp.tsub_apply, h_eq_hyp_9568]
    by_cases hq : q ∣ wittSubspaceDef_428 a₀ y m
    · rw [if_neg (not_not.2 hq), Nat.sub_zero]
      by_cases hp : q.Prime
      · have h_mem_hyp_3974 := (hp.dvd_iff_one_le_factorization h_le_hyp_6554).1 hq
        rw [h_le_hyp_3910] at h_mem_hyp_3974
        split_ifs at h_mem_hyp_3974 with hP
        · omega
        · by_cases h_dvd_hyp_212 : q ∣ m.natAbs
          · have hlt : ¬ y.natAbs.factorization q ≤ a₀.natAbs.factorization q :=
              fun h => hP ⟨h_dvd_hyp_212, h⟩
            have hd := hk' q (min (y.natAbs.factorization q) (m.natAbs.factorization q)) hp
              ((hp.pow_dvd_iff_le_factorization hY).2 (min_le_left _ _))
              ((hp.pow_dvd_iff_le_factorization hM).2 (min_le_right _ _))
            have hle := (hp.pow_dvd_iff_le_factorization hA).1 hd
            omega
          · rw [Nat.factorization_eq_zero_of_not_dvd h_dvd_hyp_212]
            exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    · rw [if_pos hq]
      simp
  have h5 : Nat.Coprime (prodDef_60 a₀ y m) (wittSubspaceDef_428 a₀ y m) := by
    refine Nat.coprime_of_dvd fun q hq h_mem_hyp_2486 h_mem_hyp_3974 => ?_
    have h := (hq.dvd_iff_one_le_factorization hS0).1 h_mem_hyp_2486
    rw [h_eq_hyp_9568] at h
    rw [if_neg (not_not.2 h_mem_hyp_3974)] at h
    omega
  exact ⟨h1, h2, h3, h4, h5⟩

end Arithmetic2.Roth
