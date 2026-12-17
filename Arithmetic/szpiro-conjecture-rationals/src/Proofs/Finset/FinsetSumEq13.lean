module

public import Proofs.Prime.PrimeCoprimeFinset5

@[expose] public section

namespace AuxNs3019.AuxNs531

open Real

private theorem aux_eq_lem_4300 (f : ℕ → ℤ → ℤ → ℕ) : auxDef_8328 f 1 = 1 := by
  simp [auxDef_8328, finsetSumDef_74, aux_sym_9229, prodDef_65]

private theorem aux_le_lem_8930 {q : ℝ} (hq : 1 ≤ q) (h : 5 ≤ q ^ 36) :
    6 / 5 ≤ q ^ 5 := by
  by_contra! hlt
  have aux_sym_2439 : 0 ≤ q := zero_le_one.trans hq
  have h_step_3077 : q ≤ 6 / 5 := (le_self_pow₀ hq (by norm_num)).trans hlt.le
  have : q ^ 36 ≤ (6 / 5) ^ 7 * (6 / 5) :=
    calc q ^ 36 = (q ^ 5) ^ 7 * q := by ring
      _ ≤ (6 / 5) ^ 7 * (6 / 5) := by gcongr
  norm_num at this
  linarith

private theorem finset_sum_le_lem_126 {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 5 / 6) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 6 := by
  have hr : r < 1 := by linarith
  calc ∑ j ∈ Finset.range n, r ^ j ≤ ∑' j, r ^ j :=
        Summable.sum_le_tsum _ (fun j _ => pow_nonneg h0 j) (summable_geometric_of_lt_one h0 hr)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one h0 hr
    _ ≤ 6 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem aux_lem_31544 : auxDef_7502 := by
  intro hcoeff h_step_50091 f p hp aux_sym_8215
  obtain ⟨hc1, h_step_54076⟩ := hcoeff f p hp aux_sym_8215
  obtain ⟨hd, hsum, -⟩ := h_step_50091 p aux_sym_8215
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine ⟨?_, fun E => ?_⟩
  · rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, aux_eq_lem_4300,
      hc1, h_step_54076]
    convert hsum using 1
    ring
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 36)
  have aux_sym_1386 : 1 ≤ q := one_le_rpow (by exact_mod_cast hp.one_lt.le) (by norm_num)
  have aux_sym_2439 : 0 < q := zero_lt_one.trans_le aux_sym_1386
  have h_step_15364 (n : ℕ) : (p : ℝ) ^ ((1 : ℝ) / 36 * n) = q ^ n := rpow_mul_natCast hp0 _ n
  have hpq : (p : ℝ) = q ^ 36 := by rw [← h_step_15364]; norm_num
  have h_step_39268 (e : ℕ) : ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) = q ^ e := (rpow_pow_comm hp0 _ e).symm
  have aux_sym_3318 (k : ℕ) : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (q ^ 30) ^ k := by
    rw [← rpow_pow_comm hp0, ← h_step_15364]
    norm_num
  have h_step_26588 : (p : ℝ) ^ (-(13 : ℝ) / 12) = (q ^ 39)⁻¹ := by
    rw [← h_step_15364, ← rpow_neg hp0]
    norm_num
  have hr0 : 0 ≤ (q ^ 5)⁻¹ := by positivity
  have hr1 : (q ^ 5)⁻¹ ≤ 5 / 6 :=
    calc (q ^ 5)⁻¹ ≤ (6 / 5)⁻¹ :=
          inv_anti₀ (by norm_num) (aux_le_lem_8930 aux_sym_1386 (by rw [← hpq]; exact_mod_cast aux_sym_8215))
      _ = 5 / 6 := by norm_num
  have aux_sym_6647 : |auxDef_8328 f (p ^ 0)| * q ^ 0 = 1 := by simp [aux_eq_lem_4300]
  have aux_sym_3753 : |auxDef_8328 f (p ^ (0 + 1))| * q ^ (0 + 1) ≤ (q ^ 39)⁻¹ := by
    rw [zero_add, pow_one, pow_one, hc1, hpq, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    calc 1 / (q ^ 36) ^ 2 * q = (q ^ 39 * q ^ 32)⁻¹ := by field_simp
      _ ≤ (q ^ 39)⁻¹ :=
        inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_1386))
  have htwo : |auxDef_8328 f (p ^ (0 + 1 + 1))| * q ^ (0 + 1 + 1) = 0 := by
    have h := h_step_54076 0
    simp only [aux_sym_2327, ↓reduceIte, zero_mul] at h
    simp [h]
  have h_step_12338 (j : ℕ) : |auxDef_8328 f (p ^ (j + 1 + 1 + 1))| * q ^ (j + 1 + 1 + 1) ≤
      3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j := by
    obtain ⟨aux_sym_6653, aux_sym_1538⟩ := hd (j + 1)
    rw [hpq] at aux_sym_1538
    rw [h_step_54076, aux_sym_3318, abs_of_nonneg (mul_nonneg aux_sym_6653 (pow_nonneg (pow_nonneg aux_sym_2439.le _) _))]
    calc aux_sym_2327 p (j + 1) * (q ^ 30) ^ (j + 1) * q ^ (j + 1 + 1 + 1)
        ≤ 3 / (q ^ 36) ^ (j + 1 + 1) * (q ^ 30) ^ (j + 1) * q ^ (j + 1 + 1 + 1) := by gcongr
      _ = 3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j := by rw [inv_pow]; field_simp; ring
  have htail : ∑ j ∈ Finset.range E, |auxDef_8328 f (p ^ (j + 1 + 1 + 1))| * q ^ (j + 1 + 1 + 1) ≤
      18 * (q ^ 39)⁻¹ :=
    calc _ ≤ ∑ j ∈ Finset.range E, 3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j :=
          Finset.sum_le_sum fun j _ => h_step_12338 j
      _ = 3 * (q ^ 39)⁻¹ * ∑ j ∈ Finset.range E, (q ^ 5)⁻¹ ^ j := by rw [Finset.mul_sum]
      _ ≤ 3 * (q ^ 39)⁻¹ * 6 := by gcongr; exact finset_sum_le_lem_126 hr0 hr1 E
      _ = 18 * (q ^ 39)⁻¹ := by ring
  rw [h_step_26588]
  simp_rw [h_step_39268]
  calc ∑ e ∈ Finset.range E, |auxDef_8328 f (p ^ e)| * q ^ e
      ≤ ∑ e ∈ Finset.range (E + 1 + 1 + 1), |auxDef_8328 f (p ^ e)| * q ^ e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun e _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg aux_sym_2439.le e)
    _ ≤ 18 * (q ^ 39)⁻¹ + 0 + (q ^ 39)⁻¹ + 1 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        exact add_le_add (add_le_add (add_le_add htail htwo.le) aux_sym_3753) aux_sym_6647.le
    _ ≤ 1 + 20 * (q ^ 39)⁻¹ := by
        have : 0 ≤ (q ^ 39)⁻¹ := by positivity
        linarith

end AuxNs3019.AuxNs531
