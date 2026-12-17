module
public import Proofs.Finset.FinsetProd6

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

namespace AuxNs2033

theorem finset_prod_le_lem_4 (hB : AuxNs5394) (hR : AuxNs5331) (n k : ℕ) :
    (∏ m ∈ Finset.Ioc n (n + k), prodDef_55 m) * aux_sym_9553 (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 ≤
      (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
  have h1 : (∏ m ∈ Finset.Ioc n (n + k), prodDef_55 m) *
      (∏ m ∈ Finset.Ioc n (n + k), aux_sym_9553 m) ^ 2 ≤ (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun m hm => hB m ?_
    exact lt_of_le_of_lt (Nat.zero_le n) (Finset.mem_Ioc.mp hm).1
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)) h1
  exact hR _ id

theorem prod_le_lem_45 (n k : ℕ) (hn : 1 ≤ n) :
    ∏ m ∈ Finset.Ioc n (n + k), m ≤ ((1 + k) * n) ^ k := by
  have h := Finset.prod_le_pow_card (Finset.Ioc n (n + k)) (fun m => m) ((1 + k) * n)
    (fun m hm => by
      have := (Finset.mem_Ioc.mp hm).2
      nlinarith)
  simpa [Nat.card_Ioc] using h

theorem aux_eq_lem_4679 (n : ℝ) (hn : 0 < n) (k : ℕ) (ε : ℝ) :
    (n ^ ((k : ℝ) - 1 - ε / 2)) ^ 2 * n ^ (2 + ε) = n ^ (2 * k) := by
  rw [← Real.rpow_natCast (n ^ _), ← Real.rpow_mul hn.le, ← Real.rpow_add hn,
    ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

end AuxNs2033

open AuxNs2033 in
theorem aux_lem_15736 : AuxNs2033 := by
  intro hB hR hS k hk ε hε
  obtain ⟨c, hc, aux_sym_7077⟩ := hS k hk (ε / 2) (by positivity)
  refine ⟨((1 + k : ℝ) ^ (2 * k)) / c ^ 2, fun n hn => ?_⟩
  have aux_sym_1930 : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  have h_step_3470 := aux_sym_7077 n hn
  have h_step_12408 : (0 : ℝ) < aux_sym_9553 P := lt_of_lt_of_le (by positivity) h_step_3470
  have h_step_7688 : ((∏ m ∈ Finset.Ioc n (n + k), prodDef_55 m : ℕ) : ℝ) * (aux_sym_9553 P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast finset_prod_le_lem_4 hB hR n k
  have h_step_39703 : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast prod_le_lem_45 n k hn
  have hP2 : (P : ℝ) ^ 2 ≤ ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h_step_39703 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
        rw [← aux_eq_lem_4679 (n : ℝ) aux_sym_1930 k ε, ← hx]
        field_simp
  have hcx : (c * x) ^ 2 ≤ (aux_sym_9553 P : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_step_3470 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), prodDef_55 m : ℕ) : ℝ) * (aux_sym_9553 P : ℝ) ^ 2 ≤
      ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (aux_sym_9553 P : ℝ) ^ 2 :=
    h_step_7688.trans (hP2.trans (mul_le_mul_of_nonneg_left hcx (by positivity)))
  have := le_of_mul_le_mul_right hfin (pow_pos h_step_12408 2)
  simpa using this

end aux_sym_5167.AuxNs3164
