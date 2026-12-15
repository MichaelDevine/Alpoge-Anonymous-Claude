module

public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero

@[expose] public section

namespace Corollaries.ConductorCount

open Real

private theorem core_arithmetic_le_lem_1776 (f : ℕ → ℤ → ℤ → ℕ) : wittSubspaceDef_632 f 1 = 1 := by
  simp [wittSubspaceDef_632, sumDef_338, wittSubspaceDef_884, wittSubspaceDef_886]

private theorem core_arithmetic_le_lem_5666 {q : ℝ} (hq : 1 ≤ q) (h : 5 ≤ q ^ 36) :
    6 / 5 ≤ q ^ 5 := by
  by_contra! hlt
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := zero_le_one.trans hq
  have h_le_hyp_872 : q ≤ 6 / 5 := (le_self_pow₀ hq (by norm_num)).trans hlt.le
  have : q ^ 36 ≤ (6 / 5) ^ 7 * (6 / 5) :=
    calc q ^ 36 = (q ^ 5) ^ 7 * q := by ring
      _ ≤ (6 / 5) ^ 7 * (6 / 5) := by gcongr
  norm_num at this
  linarith

private theorem sum_le_lem_1358 {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 5 / 6) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 6 := by
  have hr : r < 1 := by linarith
  calc ∑ j ∈ Finset.range n, r ^ j ≤ ∑' j, r ^ j :=
        Summable.sum_le_tsum _ (fun j _ => pow_nonneg h0 j) (summable_geometric_of_lt_one h0 hr)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one h0 hr
    _ ≤ 6 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem coeff_eq_lem_956 : IsCoreArithmeticEqPred1600 := by
  intro hcoeff h_step_hyp_56592 f p hp prop_fld_1748
  obtain ⟨hc1, h_eq_hyp_9468⟩ := hcoeff f p hp prop_fld_1748
  obtain ⟨hd, hsum, -⟩ := h_step_hyp_56592 p prop_fld_1748
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine ⟨?_, fun E => ?_⟩
  · rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, core_arithmetic_le_lem_1776,
      hc1, h_eq_hyp_9468]
    convert hsum using 1
    ring
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 36)
  have polynomial_rings_eq_lem_774 : 1 ≤ q := one_le_rpow (by exact_mod_cast hp.one_lt.le) (by norm_num)
  have polynomial_rings_eq_lem_1442 : 0 < q := zero_lt_one.trans_le polynomial_rings_eq_lem_774
  have h_le_hyp_4208 (n : ℕ) : (p : ℝ) ^ ((1 : ℝ) / 36 * n) = q ^ n := rpow_mul_natCast hp0 _ n
  have hpq : (p : ℝ) = q ^ 36 := by rw [← h_le_hyp_4208]; norm_num
  have h_step_hyp_44462 (e : ℕ) : ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) = q ^ e := (rpow_pow_comm hp0 _ e).symm
  have nat_deg_eq_of_mvpoly_poly_lem_12 (k : ℕ) : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (q ^ 30) ^ k := by
    rw [← rpow_pow_comm hp0, ← h_le_hyp_4208]
    norm_num
  have h_card_le_hyp_212 : (p : ℝ) ^ (-(13 : ℝ) / 12) = (q ^ 39)⁻¹ := by
    rw [← h_le_hyp_4208, ← rpow_neg hp0]
    norm_num
  have hr0 : 0 ≤ (q ^ 5)⁻¹ := by positivity
  have hr1 : (q ^ 5)⁻¹ ≤ 5 / 6 :=
    calc (q ^ 5)⁻¹ ≤ (6 / 5)⁻¹ :=
          inv_anti₀ (by norm_num) (core_arithmetic_le_lem_5666 polynomial_rings_eq_lem_774 (by rw [← hpq]; exact_mod_cast prop_fld_1748))
      _ = 5 / 6 := by norm_num
  have witt_subspace_eq_zero_lem_174 : |wittSubspaceDef_632 f (p ^ 0)| * q ^ 0 = 1 := by simp [core_arithmetic_le_lem_1776]
  have matrix_linear_le_lem_796 : |wittSubspaceDef_632 f (p ^ (0 + 1))| * q ^ (0 + 1) ≤ (q ^ 39)⁻¹ := by
    rw [zero_add, pow_one, pow_one, hc1, hpq, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    calc 1 / (q ^ 36) ^ 2 * q = (q ^ 39 * q ^ 32)⁻¹ := by field_simp
      _ ≤ (q ^ 39)⁻¹ :=
        inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ polynomial_rings_eq_lem_774))
  have htwo : |wittSubspaceDef_632 f (p ^ (0 + 1 + 1))| * q ^ (0 + 1 + 1) = 0 := by
    have h := h_eq_hyp_9468 0
    simp only [IsWittSubspaceEqZeroPred8, ↓reduceIte, zero_mul] at h
    simp [h]
  have h_abs_hyp_36 (j : ℕ) : |wittSubspaceDef_632 f (p ^ (j + 1 + 1 + 1))| * q ^ (j + 1 + 1 + 1) ≤
      3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j := by
    obtain ⟨core_arithmetic_exists_lem_828, core_arithmetic_eq_lem_3242⟩ := hd (j + 1)
    rw [hpq] at core_arithmetic_eq_lem_3242
    rw [h_eq_hyp_9468, nat_deg_eq_of_mvpoly_poly_lem_12, abs_of_nonneg (mul_nonneg core_arithmetic_exists_lem_828 (pow_nonneg (pow_nonneg polynomial_rings_eq_lem_1442.le _) _))]
    calc IsWittSubspaceEqZeroPred8 p (j + 1) * (q ^ 30) ^ (j + 1) * q ^ (j + 1 + 1 + 1)
        ≤ 3 / (q ^ 36) ^ (j + 1 + 1) * (q ^ 30) ^ (j + 1) * q ^ (j + 1 + 1 + 1) := by gcongr
      _ = 3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j := by rw [inv_pow]; field_simp; ring
  have htail : ∑ j ∈ Finset.range E, |wittSubspaceDef_632 f (p ^ (j + 1 + 1 + 1))| * q ^ (j + 1 + 1 + 1) ≤
      18 * (q ^ 39)⁻¹ :=
    calc _ ≤ ∑ j ∈ Finset.range E, 3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j :=
          Finset.sum_le_sum fun j _ => h_abs_hyp_36 j
      _ = 3 * (q ^ 39)⁻¹ * ∑ j ∈ Finset.range E, (q ^ 5)⁻¹ ^ j := by rw [Finset.mul_sum]
      _ ≤ 3 * (q ^ 39)⁻¹ * 6 := by gcongr; exact sum_le_lem_1358 hr0 hr1 E
      _ = 18 * (q ^ 39)⁻¹ := by ring
  rw [h_card_le_hyp_212]
  simp_rw [h_step_hyp_44462]
  calc ∑ e ∈ Finset.range E, |wittSubspaceDef_632 f (p ^ e)| * q ^ e
      ≤ ∑ e ∈ Finset.range (E + 1 + 1 + 1), |wittSubspaceDef_632 f (p ^ e)| * q ^ e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun e _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg polynomial_rings_eq_lem_1442.le e)
    _ ≤ 18 * (q ^ 39)⁻¹ + 0 + (q ^ 39)⁻¹ + 1 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        exact add_le_add (add_le_add (add_le_add htail htwo.le) matrix_linear_le_lem_796) witt_subspace_eq_zero_lem_174.le
    _ ≤ 1 + 20 * (q ^ 39)⁻¹ := by
        have : 0 ≤ (q ^ 39)⁻¹ := by positivity
        linarith

end Corollaries.ConductorCount
