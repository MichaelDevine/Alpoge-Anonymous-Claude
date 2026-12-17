module
public import Proofs.ZMod.ZmodCoprimeFinsetLt

@[expose] public section

namespace AuxNs3019

private lemma aux_lt_lem_1016 {n : ℕ} (d : ℕ) (hn : 0 < n) (i : ℕ) : 0 < n + i * d := by
  omega

private lemma aux_le_lem_638 {n d k i : ℕ} (hi : i < k) : n + i * d ≤ auxDef_2036 n d k := by
  unfold auxDef_2036
  have := Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)
  omega

private lemma finset_card_mem_of_prime_lem {n d p k b : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hb : auxDef_2036 n d k < p ^ b) :
    (finsetProdDef_22 n d k).factorization p =
      ∑ j ∈ Finset.Ico 1 b, ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card := by
  unfold finsetProdDef_22
  rw [Nat.factorization_prod (fun i _ => (aux_lt_lem_1016 d hn i).ne'), Finsupp.finsetSum_apply,
    Finset.sum_congr rfl (fun i hi => Nat.factorization_eq_card_pow_dvd_of_lt hp (aux_lt_lem_1016 d hn i)
      ((aux_le_lem_638 (Finset.mem_range.mp hi)).trans_lt hb))]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem log_le_of_prime_lem_5 {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) :
    (finsetProdDef_22 n d k).factorization p ≤ (Nat.factorial k).factorization p + Nat.log p (auxDef_2036 n d k) := by
  set L := Nat.log p (auxDef_2036 n d k)
  rw [finset_card_mem_of_prime_lem hn hp (Nat.lt_pow_succ_log_self hp.one_lt _),
    Nat.factorization_factorial hp (show Nat.log p k < L + 1 + Nat.log p k by omega)]
  have h_step_40890 : ∀ j ∈ Finset.Ico 1 (L + 1),
      ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card ≤ k / p ^ j + 1 := fun j _ =>
    finset_card_le_of_coprime_lem_2 n k (pow_pos hp.pos j)
      (Nat.Coprime.pow_left j (hp.coprime_iff_not_dvd.mpr hpd))
  calc _ ≤ ∑ j ∈ Finset.Ico 1 (L + 1), (k / p ^ j + 1) := Finset.sum_le_sum h_step_40890
    _ = ∑ j ∈ Finset.Ico 1 (L + 1), k / p ^ j + L := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right
        (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))) L

theorem finset_card_eq_of_prime_lem {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hH : auxDef_2036 n d k < p ^ 2) :
    (finsetProdDef_22 n d k).factorization p = ((Finset.range k).filter (fun i => p ∣ n + i * d)).card := by
  rw [finset_card_mem_of_prime_lem hn hp hH, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
    pow_one]

end AuxNs3019
