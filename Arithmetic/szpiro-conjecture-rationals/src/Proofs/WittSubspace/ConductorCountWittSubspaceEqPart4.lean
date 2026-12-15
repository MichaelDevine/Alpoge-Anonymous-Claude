module

public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private theorem witt_subspace_eq_of_prime_lem_118 {p : ℕ} (hp : p.Prime) (h : p < 5) :
    p = 2 ∨ p = 3 := by
  interval_cases p <;> first | omega | norm_num at hp

private theorem abs_lt_of_prime_lem {p : ℕ} (hp : p.Prime) (h : p ∣ 36) : p < 5 := by
  rcases hp.dvd_mul.1 (show p ∣ 2 ^ 2 * 3 ^ 2 by norm_num [h]) with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega

private theorem witt_subspace_dvd_of_prime_lem_12 {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0) {p e : ℕ}
    (hp : p.Prime) (he : e ≠ 0) (hs : wittSubspaceDef_1056 p e A B ≠ 0) :
    p ^ e ∣ 36 * (wittSubspaceDef_222 A B).natAbs ^ 3 := by
  have := Fact.mk hp
  have hD' : (wittSubspaceDef_222 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have zmodDef_48 : p ^ padicValDef p A B ∣ (wittSubspaceDef_222 A B).natAbs := pow_padicValNat_dvd
  have h_step_hyp_47216 : p < 5 → p ^ 2 ∣ 36 := fun h5 => by
    rcases witt_subspace_eq_of_prime_lem_118 hp h5 with rfl | rfl <;> norm_num
  unfold wittSubspaceDef_1056 at hs
  by_cases h1 : e = 1
  · subst h1
    have artin_galois_eq_lem_4258 : IsWittSubspaceLtPred32 p A B := by
      by_contra h
      simp [h] at hs
    rw [pow_one]
    rcases artin_galois_eq_lem_4258 with h5 | ⟨h2, -⟩
    · exact ((dvd_pow_self p two_ne_zero).trans (h_step_hyp_47216 h5)).mul_right _
    · have h_nat_deg_hyp : p ∣ (wittSubspaceDef_222 A B).natAbs :=
        Int.ofNat_dvd_left.1 ((dvd_pow_self _ two_ne_zero).trans h2)
      exact (h_nat_deg_hyp.trans (dvd_pow_self _ three_ne_zero)).mul_left _
  · simp only [he, h1, ↓reduceIte] at hs
    have hc : wittSubspaceDef_222 A B ≠ 0 ∧ IsWittSubspaceLtPred32 p A B ∧ IsWittSubspaceDvdPred2 p A B ∧
        wittSubspaceDef_744 p A B + 2 = e := by
      by_contra h
      simp [h] at hs
    obtain ⟨-, artin_galois_eq_lem_4258, -, hk⟩ := hc
    have hle : e ≤ padicValDef p A B + 2 := by
      rw [← hk, wittSubspaceDef_744]
      omega
    rcases artin_galois_eq_lem_4258 with h5 | ⟨h2, -⟩
    · calc p ^ e ∣ p ^ (2 + padicValDef p A B) := pow_dvd_pow p (by omega)
        _ = p ^ 2 * p ^ padicValDef p A B := pow_add _ _ _
        _ ∣ 36 * (wittSubspaceDef_222 A B).natAbs ^ 3 :=
          mul_dvd_mul (h_step_hyp_47216 h5) (zmodDef_48.trans (dvd_pow_self _ three_ne_zero))
    · have h2' : 2 ≤ padicValDef p A B :=
        (padicValNat_dvd_iff_le hD').1 (Int.ofNat_dvd_left.1 (by exact_mod_cast h2))
      calc p ^ e ∣ p ^ (padicValDef p A B * 3) := pow_dvd_pow p (by omega)
        _ = (p ^ padicValDef p A B) ^ 3 := pow_mul _ _ _
        _ ∣ (wittSubspaceDef_222 A B).natAbs ^ 3 := pow_dvd_pow_of_dvd zmodDef_48 3
        _ ∣ 36 * (wittSubspaceDef_222 A B).natAbs ^ 3 := dvd_mul_left _ _

private theorem witt_subspace_dvd_lem_6 {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hs : wittSubspaceDef_884 n A B ≠ 0) : n ∣ 36 * (wittSubspaceDef_222 A B).natAbs ^ 3 := by
  have hM : 36 * (wittSubspaceDef_222 A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.2 hD))
  refine (Nat.factorization_prime_le_iff_dvd (by omega) hM).1 fun p hp => ?_
  by_cases he : n.factorization p = 0
  · rw [he]
    exact Nat.zero_le _
  · have hloc := Finsupp.prod_ne_zero_iff.1 hs p (Finsupp.mem_support_iff.2 he)
    exact (hp.pow_dvd_iff_le_factorization hM).1 (witt_subspace_dvd_of_prime_lem_12 hD hp he hloc)

private theorem sum_ne_zero_lem_34 (p K : ℕ) (A B : ℤ) :
    ∑ e ∈ Finset.range (K + 1), (if wittSubspaceDef_1056 p e A B ≠ 0 then 1 else 0) ≤ 3 := by
  calc _ ≤ ∑ e ∈ Finset.range (K + 1), ((if e = 0 then 1 else 0) + (if e = 1 then 1 else 0) +
        (if e = wittSubspaceDef_744 p A B + 2 then 1 else 0)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hs : wittSubspaceDef_1056 p e A B = 0
        · simp [hs]
        · have : e = 0 ∨ e = 1 ∨ e = wittSubspaceDef_744 p A B + 2 := by
            by_contra h
            simp only [not_or] at h
            exact hs (by simp [wittSubspaceDef_1056, h.1, h.2.1, Ne.symm h.2.2])
          rcases this with rfl | rfl | rfl <;> simp [hs]
    _ ≤ 1 + 1 + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        gcongr <;> (rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)

private theorem card_ne_zero_lem_12 {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0)
    (hfac : IsPrimeIffPred20) (mvpoly_poly_tot_deg_le_lem_206 : SumProdStruct12) :
    ((36 * (wittSubspaceDef_222 A B).natAbs ^ 3).divisors.filter fun n => wittSubspaceDef_884 n A B ≠ 0).card ≤
      9 * 3 ^ (IsProdLePred24 A B).primeFactors.card := by
  set M := 36 * (wittSubspaceDef_222 A B).natAbs ^ 3 with h_step_hyp_22732
  have hD' : (wittSubspaceDef_222 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hD')
  set g : ℕ → ℕ → ℕ := fun p e => if wittSubspaceDef_1056 p e A B ≠ 0 then 1 else 0 with hg
  have hg0 : ∀ p, g p 0 = 1 := fun p => by simp [hg, wittSubspaceDef_1056]
  have hcard : (M.divisors.filter fun n => wittSubspaceDef_884 n A B ≠ 0).card =
      ∑ n ∈ M.divisors, n.factorization.prod g := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hs
    · exact (Finset.prod_eq_one fun p hp => by simp [hg, Finsupp.prod_ne_zero_iff.1 hs p hp]).symm
    · obtain ⟨p, hp, hp0⟩ :
          ∃ p ∈ n.factorization.support, wittSubspaceDef_1056 p (n.factorization p) A B = 0 := by
        by_contra h
        push Not at h
        exact hs (Finsupp.prod_ne_zero_iff.2 h)
      exact (Finset.prod_eq_zero hp (by simp [hg, hp0])).symm
  have hsub : M.primeFactors ⊆ insert 2 (insert 3 (IsProdLePred24 A B).primeFactors) := by
    intro p h_not_hyp_164
    obtain ⟨hp, hpdvd, -⟩ := Nat.mem_primeFactors.1 h_not_hyp_164
    by_cases h5 : p < 5
    · rcases witt_subspace_eq_of_prime_lem_118 hp h5 with rfl | rfl <;> simp
    · have h_nat_deg_hyp : p ∣ (wittSubspaceDef_222 A B).natAbs := by
        rcases hp.dvd_mul.1 hpdvd with h_eq_hyp_8478 | deriv_coeff_nat_deg_le_lem_6
        · exact absurd (abs_lt_of_prime_lem hp h_eq_hyp_8478) h5
        · exact hp.dvd_of_dvd_pow deriv_coeff_nat_deg_le_lem_6
      have h_eq_hyp_1204 : (IsProdLePred24 A B).factorization p = IsWittSubspaceLtPred6 p A B :=
        ((hfac A B hD).2 p hp).2.2.1
      have hpos : IsWittSubspaceLtPred6 p A B ≠ 0 := by
        simp only [IsWittSubspaceLtPred6, h5, Int.ofNat_dvd_left.2 h_nat_deg_hyp, ↓reduceIte]
        split_ifs <;> norm_num
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, h_eq_hyp_1204]
      exact hpos
  calc (M.divisors.filter fun n => wittSubspaceDef_884 n A B ≠ 0).card
      = ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e := by
        rw [hcard, mvpoly_poly_tot_deg_le_lem_206 ℕ g hg0 M hM]
    _ ≤ 3 ^ M.primeFactors.card :=
        Finset.prod_le_pow_card _ _ _ fun p _ => sum_ne_zero_lem_34 p _ A B
    _ ≤ 3 ^ (2 + (IsProdLePred24 A B).primeFactors.card) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        refine (Finset.card_le_card hsub).trans ?_
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le 3 (IsProdLePred24 A B).primeFactors
        omega
    _ = 9 * 3 ^ (IsProdLePred24 A B).primeFactors.card := by
        rw [pow_add]
        norm_num

theorem witt_subspace_eq_lem_368 : IsCoreArithmeticEqPred2578 := fun hfac mvpoly_poly_tot_deg_le_lem_206 _ _ hD =>
  ⟨fun _ hn hs => witt_subspace_dvd_lem_6 hD hn hs, card_ne_zero_lem_12 hD hfac mvpoly_poly_tot_deg_le_lem_206⟩

end Corollaries.ConductorCount
