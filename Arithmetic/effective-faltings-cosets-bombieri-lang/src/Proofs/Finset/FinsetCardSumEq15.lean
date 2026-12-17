module
public import Proofs.General.AuxLtLemmas18
public import Proofs.Polynomial.PolyCoprimeFinsetLe

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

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

private lemma aux_le_lem_4944 {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ finsetProdDef_22 n d k := by
  have hdvd : n + 1 * d ∣ finsetProdDef_22 n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd (aux_lt_lem_941 d k hn) hdvd
  omega

private lemma aux_le_lem_2069 (hF : polyDef_176) (k : ℕ) :
    ∃ B : ℕ, ∀ n d y l : ℕ, coprimeDef_18 n d k y l → (5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) → n ≤ B ∧ d ≤ B := by
  obtain ⟨c, hc, hcb⟩ := coprime_finset_le_lem hF k k (ε := 1 / 4) (by norm_num)
  refine ⟨⌈((k : ℝ) ^ k / c) ^ 4⌉₊, fun n d y l h aux_sym_8910 => ?_⟩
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
  have aux_sym_8976 := hcb (Finset.range k) subset_rfl (Finset.card_range k) n d hn hd hnd
  have aux_sym_8200 : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [aux_sym_8200, aux_eq_lem_12065 y h_step_17229, ← Nat.cast_max, ← hm] at aux_sym_8976
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := aux_lt_lem_941 d k hn
      rw [hy, h0, zero_pow h_step_17229] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (aux_sym_9553 y : ℝ) ≤ y := by exact_mod_cast aux_le_lem_8673 hypos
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
  have hchain : c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ y := le_trans aux_sym_8976 hyR
      _ ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := h_step_33460
      _ = (k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le aux_sym_6640 h_step_51192) (by positivity)
      _ = (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add h_step_8699]
    congr 1
    ring
  have h_step_43288 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le h_step_53201 aux_sym_4200
  have hq : c * (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4)) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4))
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_43288 hc.le) hpos.le
        _ = c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := by rw [hsplit]; ring
        _ ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have h_step_12318 : (m : ℝ) ≤ ((k : ℝ) ^ k / c) ^ 4 := by
    have h1 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact hq
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow h_step_8699.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k / c) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have h_step_9677 : m ≤ ⌈((k : ℝ) ^ k / c) ^ 4⌉₊ := by
    have := le_trans h_step_12318 (Nat.le_ceil _)
    exact_mod_cast this
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans h_step_9677, ((le_max_right n d).trans_eq hm.symm).trans h_step_9677⟩

theorem aux_le_lem_3435 (hF : polyDef_176) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | coprimeDef_18 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  obtain ⟨k₀, hk₀⟩ := aux_lt_lem_647 hF
  choose B hB using aux_le_lem_2069 hF
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ k ∈ Finset.range k₀, B k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (k₀ * D) ^ k₀ := ⟨_, rfl⟩
  refine ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
    ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
      (Set.finite_Iic (X + k₀ + D)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, aux_sym_8910⟩
  dsimp only at h aux_sym_8910
  have hk : k < k₀ := hk₀ n d k y l h
  obtain ⟨hnB, h_step_33835⟩ := hB k n d y l h aux_sym_8910
  have hBD : B k ≤ D := hD ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := h_step_33835.trans hBD
  obtain ⟨aux_sym_1930, aux_sym_6653, -, hl, hy⟩ := h
  have h_step_17229 : l ≠ 0 := by omega
  have aux_sym_969 : 2 ≤ k := by rcases aux_sym_8910 with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy, hX]
    calc finsetProdDef_22 n d k ≤ (k * max n d) ^ k := aux_le_lem_4579 n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have h_step_18055 : 2 ≤ y ^ l := hy ▸ aux_le_lem_4944 aux_sym_1930 aux_sym_6653 aux_sym_969
  have h_step_49017 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow h_step_17229] at h_step_18055
    · exact h
  have h_step_44705 : y ≤ X := (Nat.le_self_pow h_step_17229 y).trans hP
  have h_step_43164 : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left h_step_49017 l).trans hP)
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end AuxNs3019
