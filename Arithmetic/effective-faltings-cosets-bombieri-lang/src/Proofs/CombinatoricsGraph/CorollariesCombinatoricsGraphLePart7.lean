module
public import Proofs.CoreArithmetic.CorollariesCardLtCoprime

@[expose] public section

namespace Corollaries

private lemma combinatorics_graph_le_lem_2388 {n : ℕ} (d : ℕ) (hn : 0 < n) (i : ℕ) : 0 < n + i * d := by
  omega

private lemma combinatorics_graph_le_lem_180 {n d k i : ℕ} (hi : i < k) : n + i * d ≤ coreArithmeticDef_436 n d k := by
  unfold coreArithmeticDef_436
  have := Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)
  omega

private lemma card_sum_mem_of_prime_lem {n d p k b : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hb : coreArithmeticDef_436 n d k < p ^ b) :
    (prodDef_106 n d k).factorization p =
      ∑ j ∈ Finset.Ico 1 b, ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card := by
  unfold prodDef_106
  rw [Nat.factorization_prod (fun i _ => (combinatorics_graph_le_lem_2388 d hn i).ne'), Finsupp.finsetSum_apply,
    Finset.sum_congr rfl (fun i hi => Nat.factorization_eq_card_pow_dvd_of_lt hp (combinatorics_graph_le_lem_2388 d hn i)
      ((combinatorics_graph_le_lem_180 (Finset.mem_range.mp hi)).trans_lt hb))]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem combinatorics_graph_le_of_prime_lem_32 {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) :
    (prodDef_106 n d k).factorization p ≤ (Nat.factorial k).factorization p + Nat.log p (coreArithmeticDef_436 n d k) := by
  set L := Nat.log p (coreArithmeticDef_436 n d k)
  rw [card_sum_mem_of_prime_lem hn hp (Nat.lt_pow_succ_log_self hp.one_lt _),
    Nat.factorization_factorial hp (show Nat.log p k < L + 1 + Nat.log p k by omega)]
  have h_card_hyp_132 : ∀ j ∈ Finset.Ico 1 (L + 1),
      ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card ≤ k / p ^ j + 1 := fun j _ =>
    card_le_of_coprime_lem_12 n k (pow_pos hp.pos j)
      (Nat.Coprime.pow_left j (hp.coprime_iff_not_dvd.mpr hpd))
  calc _ ≤ ∑ j ∈ Finset.Ico 1 (L + 1), (k / p ^ j + 1) := Finset.sum_le_sum h_card_hyp_132
    _ = ∑ j ∈ Finset.Ico 1 (L + 1), k / p ^ j + L := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right
        (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))) L

theorem card_dvd_of_prime_lem {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hH : coreArithmeticDef_436 n d k < p ^ 2) :
    (prodDef_106 n d k).factorization p = ((Finset.range k).filter (fun i => p ∣ n + i * d)).card := by
  rw [card_sum_mem_of_prime_lem hn hp hH, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
    pow_one]

end Corollaries
