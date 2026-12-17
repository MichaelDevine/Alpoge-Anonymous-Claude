module
public import Proofs.Polynomial.PolyCoprimeFinsetLe2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Polynomial

def auxDef_12240 (k c : ℕ) : ℕ := (k ^ k * c) ^ 4

theorem aux_mono_lem_16 (k : ℕ) : Monotone (auxDef_12240 k) := fun _ _ h =>
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 4

private lemma computable_lem_767 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_lem_654 : Primrec₂ auxDef_12240 :=
  computable_lem_767.comp (Primrec.nat_mul.comp (computable_lem_767.comp Primrec.fst Primrec.fst) Primrec.snd)
    (Primrec.const 4)

private lemma aux_eq_lem_12065 (y : ℕ) {l : ℕ} (hl : l ≠ 0) : aux_sym_9553 (y ^ l) = aux_sym_9553 y := by
  unfold aux_sym_9553
  rw [Nat.primeFactors_pow y hl]

private lemma aux_le_lem_8673 {y : ℕ} (hy : 0 < y) : aux_sym_9553 y ≤ y :=
  Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)

private lemma aux_le_lem_4579 (n d k : ℕ) : finsetProdDef_22 n d k ≤ (k * max n d) ^ k := by
  unfold finsetProdDef_22
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma aux_lt_lem_941 {n : ℕ} (d k : ℕ) (hn : 0 < n) : 0 < finsetProdDef_22 n d k :=
  Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)

theorem aux_le_lem_4000 {K : ℕ → ℕ → ℕ → ℕ} (hK : polyCoeffDef_20 K) {n d k y l : ℕ}
    (h : coprimeDef_18 n d k y l) (aux_sym_8910 : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ auxDef_12240 k (K k (k ^ k) 3) ∧ d ≤ auxDef_12240 k (K k (k ^ k) 3) := by
  set c : ℕ := K k (k ^ k) 3 with h_step_47321
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, m = max n d := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans hn ((le_max_left n d).trans_eq hm.symm)
  have h_step_53201 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_step_8699 : (0 : ℝ) < m := by linarith
  have h_step_35672 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h_step_17229 : l ≠ 0 := by omega
  have aux_sym_6640 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have aux_sym_8976 := card_prod_le_of_coprime_lem hK k 3 (s := Finset.range k) subset_rfl hn hnd
  rw [Finset.card_range] at aux_sym_8976
  have aux_sym_8200 : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [aux_sym_8200, aux_eq_lem_12065 y h_step_17229, ← Nat.cast_max, ← hm, ← h_step_47321] at aux_sym_8976
  have aux_sym_4030 : (1 : ℝ) / ((3 : ℕ) + 1) = 1 / 4 := by norm_num
  rw [aux_sym_4030] at aux_sym_8976
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := aux_lt_lem_941 d k hn
      rw [hy, h0, zero_pow h_step_17229] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (aux_sym_9553 y : ℝ) ≤ y := by exact_mod_cast aux_le_lem_8673 hypos
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_step_48071 : y ^ l ≤ (k * m) ^ k := by rw [← hy, hm]; exact aux_le_lem_4579 n d k
  have h_step_39273 : (y : ℝ) ^ l ≤ ((k : ℝ) * m) ^ k := by exact_mod_cast h_step_48071
  have h_step_33460 : (y : ℝ) ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
    calc (y : ℝ) = ((y : ℝ) ^ l) ^ ((l : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (Nat.cast_nonneg y) h_step_17229).symm
      _ ≤ (((k : ℝ) * m) ^ k) ^ ((l : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h_step_39273 (by positivity)
      _ = ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
  have h_step_51192 : (k : ℝ) / l ≤ k := div_le_self (Nat.cast_nonneg k) (by linarith)
  have aux_sym_4200 : (1 : ℝ) / 4 ≤ (k : ℝ) - 2 - 1 / 4 - k / l := by
    rcases aux_sym_8910 with h5 | ⟨h4, h3⟩
    · have h_step_29185 : (5 : ℝ) ≤ k := by exact_mod_cast h5
      have : (k : ℝ) / l ≤ k / 2 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) h_step_35672
      linarith
    · have h_step_2251 : (3 : ℝ) ≤ l := by exact_mod_cast h3
      have h_step_14080 : (k : ℝ) = 4 := by exact_mod_cast h4
      have : (k : ℝ) / l ≤ k / 3 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) h_step_2251
      rw [h_step_14080] at this ⊢
      linarith
  have hchain : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ c * aux_sym_9553 y := aux_sym_8976
      _ ≤ c * y := mul_le_mul_of_nonneg_left hyR hc0
      _ ≤ c * ((k : ℝ) * m) ^ ((k : ℝ) / l) := mul_le_mul_of_nonneg_left h_step_33460 hc0
      _ = c * ((k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ c * ((k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le aux_sym_6640 h_step_51192) (by positivity)) hc0
      _ = (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]; ring
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add h_step_8699]
    congr 1
    ring
  have h_step_43288 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le h_step_53201 aux_sym_4200
  have hq : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k * c := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
            mul_le_mul_of_nonneg_left h_step_43288 hpos.le
        _ = (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := hsplit.symm
        _ ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have h_step_12318 : (m : ℝ) ≤ ((k : ℝ) ^ k * c) ^ 4 := by
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow h_step_8699.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k * c) ^ 4 := pow_le_pow_left₀ (by positivity) hq 4
  have h_step_9677 : m ≤ auxDef_12240 k c := by
    unfold auxDef_12240
    exact_mod_cast h_step_12318
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans h_step_9677, ((le_max_right n d).trans_eq hm.symm).trans h_step_9677⟩

end AuxNs3019
