module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private theorem aux_sym_9146 {p : ℕ} (hp : p.Prime) (h : p < 5) :
    p = 2 ∨ p = 3 := by
  interval_cases p <;> first | omega | norm_num at hp

private theorem lt_of_prime_lem_20 {p : ℕ} (hp : p.Prime) (h : p ∣ 36) : p < 5 := by
  rcases hp.dvd_mul.1 (show p ∣ 2 ^ 2 * 3 ^ 2 by norm_num [h]) with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega

private theorem of_prime_lem_135 {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0) {p e : ℕ}
    (hp : p.Prime) (he : e ≠ 0) (hs : aux_sym_10987 p e A B ≠ 0) :
    p ^ e ∣ 36 * (aux_sym_2112 A B).natAbs ^ 3 := by
  have := Fact.mk hp
  have hD' : (aux_sym_2112 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have aux_sym_1515 : p ^ auxDef_13015 p A B ∣ (aux_sym_2112 A B).natAbs := pow_padicValNat_dvd
  have h_step_41736 : p < 5 → p ^ 2 ∣ 36 := fun h5 => by
    rcases aux_sym_9146 hp h5 with rfl | rfl <;> norm_num
  unfold aux_sym_10987 at hs
  by_cases h1 : e = 1
  · subst h1
    have aux_sym_4750 : auxDef_9249 p A B := by
      by_contra h
      simp [h] at hs
    rw [pow_one]
    rcases aux_sym_4750 with h5 | ⟨h2, -⟩
    · exact ((dvd_pow_self p two_ne_zero).trans (h_step_41736 h5)).mul_right _
    · have h_step_5827 : p ∣ (aux_sym_2112 A B).natAbs :=
        Int.ofNat_dvd_left.1 ((dvd_pow_self _ two_ne_zero).trans h2)
      exact (h_step_5827.trans (dvd_pow_self _ three_ne_zero)).mul_left _
  · simp only [he, h1, ↓reduceIte] at hs
    have hc : aux_sym_2112 A B ≠ 0 ∧ auxDef_9249 p A B ∧ aux_sym_5260 p A B ∧
        auxDef_9711 p A B + 2 = e := by
      by_contra h
      simp [h] at hs
    obtain ⟨-, aux_sym_4750, -, hk⟩ := hc
    have hle : e ≤ auxDef_13015 p A B + 2 := by
      rw [← hk, auxDef_9711]
      omega
    rcases aux_sym_4750 with h5 | ⟨h2, -⟩
    · calc p ^ e ∣ p ^ (2 + auxDef_13015 p A B) := pow_dvd_pow p (by omega)
        _ = p ^ 2 * p ^ auxDef_13015 p A B := pow_add _ _ _
        _ ∣ 36 * (aux_sym_2112 A B).natAbs ^ 3 :=
          mul_dvd_mul (h_step_41736 h5) (aux_sym_1515.trans (dvd_pow_self _ three_ne_zero))
    · have h2' : 2 ≤ auxDef_13015 p A B :=
        (padicValNat_dvd_iff_le hD').1 (Int.ofNat_dvd_left.1 (by exact_mod_cast h2))
      calc p ^ e ∣ p ^ (auxDef_13015 p A B * 3) := pow_dvd_pow p (by omega)
        _ = (p ^ auxDef_13015 p A B) ^ 3 := pow_mul _ _ _
        _ ∣ (aux_sym_2112 A B).natAbs ^ 3 := pow_dvd_pow_of_dvd aux_sym_1515 3
        _ ∣ 36 * (aux_sym_2112 A B).natAbs ^ 3 := dvd_mul_left _ _

private theorem aux_lem_5933 {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hs : aux_sym_9229 n A B ≠ 0) : n ∣ 36 * (aux_sym_2112 A B).natAbs ^ 3 := by
  have hM : 36 * (aux_sym_2112 A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.2 hD))
  refine (Nat.factorization_prime_le_iff_dvd (by omega) hM).1 fun p hp => ?_
  by_cases he : n.factorization p = 0
  · rw [he]
    exact Nat.zero_le _
  · have hloc := Finsupp.prod_ne_zero_iff.1 hs p (Finsupp.mem_support_iff.2 he)
    exact (hp.pow_dvd_iff_le_factorization hM).1 (of_prime_lem_135 hD hp he hloc)

private theorem finset_sum_ne_zero_lem (p K : ℕ) (A B : ℤ) :
    ∑ e ∈ Finset.range (K + 1), (if aux_sym_10987 p e A B ≠ 0 then 1 else 0) ≤ 3 := by
  calc _ ≤ ∑ e ∈ Finset.range (K + 1), ((if e = 0 then 1 else 0) + (if e = 1 then 1 else 0) +
        (if e = auxDef_9711 p A B + 2 then 1 else 0)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hs : aux_sym_10987 p e A B = 0
        · simp [hs]
        · have : e = 0 ∨ e = 1 ∨ e = auxDef_9711 p A B + 2 := by
            by_contra h
            simp only [not_or] at h
            exact hs (by simp [aux_sym_10987, h.1, h.2.1, Ne.symm h.2.2])
          rcases this with rfl | rfl | rfl <;> simp [hs]
    _ ≤ 1 + 1 + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        gcongr <;> (rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)

private theorem card_ne_zero_lem_2 {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0)
    (hfac : primeDef_159) (aux_sym_8200 : finsetSumProdDef_5) :
    ((36 * (aux_sym_2112 A B).natAbs ^ 3).divisors.filter fun n => aux_sym_9229 n A B ≠ 0).card ≤
      9 * 3 ^ (aux_sym_9248 A B).primeFactors.card := by
  set M := 36 * (aux_sym_2112 A B).natAbs ^ 3 with h_step_20107
  have hD' : (aux_sym_2112 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hD')
  set g : ℕ → ℕ → ℕ := fun p e => if aux_sym_10987 p e A B ≠ 0 then 1 else 0 with hg
  have hg0 : ∀ p, g p 0 = 1 := fun p => by simp [hg, aux_sym_10987]
  have hcard : (M.divisors.filter fun n => aux_sym_9229 n A B ≠ 0).card =
      ∑ n ∈ M.divisors, n.factorization.prod g := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hs
    · exact (Finset.prod_eq_one fun p hp => by simp [hg, Finsupp.prod_ne_zero_iff.1 hs p hp]).symm
    · obtain ⟨p, hp, hp0⟩ :
          ∃ p ∈ n.factorization.support, aux_sym_10987 p (n.factorization p) A B = 0 := by
        by_contra h
        push Not at h
        exact hs (Finsupp.prod_ne_zero_iff.2 h)
      exact (Finset.prod_eq_zero hp (by simp [hg, hp0])).symm
  have hsub : M.primeFactors ⊆ insert 2 (insert 3 (aux_sym_9248 A B).primeFactors) := by
    intro p h_step_41104
    obtain ⟨hp, hpdvd, -⟩ := Nat.mem_primeFactors.1 h_step_41104
    by_cases h5 : p < 5
    · rcases aux_sym_9146 hp h5 with rfl | rfl <;> simp
    · have h_step_5827 : p ∣ (aux_sym_2112 A B).natAbs := by
        rcases hp.dvd_mul.1 hpdvd with h_step_48463 | aux_sym_5406
        · exact absurd (lt_of_prime_lem_20 hp h_step_48463) h5
        · exact hp.dvd_of_dvd_pow aux_sym_5406
      have h_step_6903 : (aux_sym_9248 A B).factorization p = auxDef_1166 p A B :=
        ((hfac A B hD).2 p hp).2.2.1
      have hpos : auxDef_1166 p A B ≠ 0 := by
        simp only [auxDef_1166, h5, Int.ofNat_dvd_left.2 h_step_5827, ↓reduceIte]
        split_ifs <;> norm_num
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, h_step_6903]
      exact hpos
  calc (M.divisors.filter fun n => aux_sym_9229 n A B ≠ 0).card
      = ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e := by
        rw [hcard, aux_sym_8200 ℕ g hg0 M hM]
    _ ≤ 3 ^ M.primeFactors.card :=
        Finset.prod_le_pow_card _ _ _ fun p _ => finset_sum_ne_zero_lem p _ A B
    _ ≤ 3 ^ (2 + (aux_sym_9248 A B).primeFactors.card) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        refine (Finset.card_le_card hsub).trans ?_
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le 3 (aux_sym_9248 A B).primeFactors
        omega
    _ = 9 * 3 ^ (aux_sym_9248 A B).primeFactors.card := by
        rw [pow_add]
        norm_num

theorem aux_lem_3771 : auxDef_12085 := fun hfac aux_sym_8200 _ _ hD =>
  ⟨fun _ hn hs => aux_lem_5933 hD hn hs, card_ne_zero_lem_2 hD hfac aux_sym_8200⟩

end AuxNs3019.AuxNs531
