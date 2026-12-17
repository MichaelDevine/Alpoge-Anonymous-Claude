import Mathlib

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs4633.LaurentComplexNs2

private theorem of_complex_norm_lem_18 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    Summable fun k : ℕ => c k * s ^ k := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖s‖ ^ k)
    (summable_geometric_of_lt_one (norm_nonneg _) hs) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc k)

private theorem coeff_sum_eq_of_laurent_lem {a : ℕ} {y : ℂ⸨X⸩} (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) {s : ℂ}
    (hs : s ≠ 0) :
    ∑' n : ℤ, y.coeff n * s ^ n = s ^ (-(a : ℤ)) * ∑' k : ℕ, y.coeff ((k : ℤ) - a) * s ^ k := by
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - a := by
    intro i j hij
    simpa using hij
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · congr 1
    ext k
    rw [sub_eq_neg_add, zpow_add₀ hs, zpow_natCast]
    ring
  · intro n hn
    have hn' : y.coeff n ≠ 0 := left_ne_zero_of_mul hn
    have : -(a : ℤ) ≤ n := by
      by_contra h
      exact hn' (hy0 n (lt_of_not_ge h))
    refine ⟨(n + a).toNat, ?_⟩
    simp only
    rw [Int.toNat_of_nonneg (by omega)]
    ring

private theorem norm_sum_le_of_complex_lem_37 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖(∑' k : ℕ, c k * s ^ k) - c 0‖ ≤ ‖s‖ / (1 - ‖s‖) := by
  have hsum := of_complex_norm_lem_18 hc hs
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => ‖s‖ * ‖s‖ ^ k) (‖s‖ * (1 - ‖s‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hs).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (div_eq_mul_inv _ _).symm)
  rw [norm_mul, norm_pow, pow_succ']
  calc ‖c (k + 1)‖ * (‖s‖ * ‖s‖ ^ k) ≤ 1 * (‖s‖ * ‖s‖ ^ k) := by
        gcongr
        exact hc _
    _ = ‖s‖ * ‖s‖ ^ k := one_mul _

private theorem norm_sum_le_of_complex_lem_9 {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s t : ℂ}
    (hs : ‖s‖ ≤ 1 / 20) (ht : ‖t‖ ≤ 1 / 20) :
    ‖(∑' k : ℕ, c k * s ^ k) - ∑' k : ℕ, c k * t ^ k‖ ≤ 10 / 9 * ‖s - t‖ := by
  have hs1 : ‖s‖ < 1 := by linarith
  have aux_sym_799 : ‖t‖ < 1 := by linarith
  have hS := of_complex_norm_lem_18 hc hs1
  have hT := of_complex_norm_lem_18 hc aux_sym_799
  rw [hS.tsum_eq_zero_add, hT.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  rw [add_sub_add_left_eq_sub,
    ← ((summable_nat_add_iff 1).mpr hS).tsum_sub ((summable_nat_add_iff 1).mpr hT)]
  have hg : HasSum (fun k : ℕ => ‖s - t‖ * (1 / 10 : ℝ) ^ k) (‖s - t‖ * (1 - 1 / 10)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (by ring))
  rw [← mul_sub, norm_mul, ← geom_sum₂_mul, norm_mul]
  have h_step_54523 : ‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 10 : ℝ) ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have h_step_12338 : ∀ i ∈ Finset.range (k + 1), ‖s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 20 : ℝ) ^ k := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖s‖ ^ i * ‖t‖ ^ (k + 1 - 1 - i) ≤ (1 / 20 : ℝ) ^ i * (1 / 20 : ℝ) ^ (k + 1 - 1 - i) := by
            gcongr
        _ = (1 / 20 : ℝ) ^ k := by
            rw [← pow_add]
            congr 1
            omega
    refine (Finset.sum_le_card_nsmul _ _ _ h_step_12338).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    calc ((k + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ k ≤ 2 ^ k * (1 / 20 : ℝ) ^ k := by gcongr
      _ = (1 / 10 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  calc ‖c (k + 1)‖ * (‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ * ‖s - t‖)
      ≤ 1 * ((1 / 10 : ℝ) ^ k * ‖s - t‖) := by
        gcongr
        exact hc _
    _ = ‖s - t‖ * (1 / 10 : ℝ) ^ k := by ring

theorem coeff_sum_ne_zero_of_laurent_lem {k : ℕ} {z : ℂ⸨X⸩} (hz : z.coeff (-(k : ℤ)) = 1) (h_step_18726 : ∀ n < -(k : ℤ), z.coeff n = 0)
    (aux_sym_10234 : ∀ n, ‖z.coeff n‖ ≤ 1) {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 2) :
    ∑' n : ℤ, z.coeff n * s ^ n ≠ 0 := by
  rw [coeff_sum_eq_of_laurent_lem h_step_18726 hs0]
  refine mul_ne_zero (zpow_ne_zero _ hs0) fun h0 => ?_
  have hb := norm_sum_le_of_complex_lem_37 (c := fun j : ℕ => z.coeff ((j : ℤ) - k)) (fun j => aux_sym_10234 _)
    (s := s) (by linarith)
  simp only [Nat.cast_zero, zero_sub, hz] at hb
  rw [h0, zero_sub, norm_neg, norm_one] at hb
  have hpos : 0 < 1 - ‖s‖ := by linarith
  rw [le_div_iff₀ hpos] at hb
  linarith

theorem aux_eq_lem_5972 {a : ℕ} {y z : ℂ⸨X⸩} (hy : y.coeff (-(a : ℤ)) = 1)
    (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) (hz : z.coeff (-((a + 1 : ℕ) : ℤ)) = 1)
    (h_step_18726 : ∀ n < -((a + 1 : ℕ) : ℤ), z.coeff n = 0) (hy1 : ∀ n, ‖y.coeff n‖ ≤ 1)
    (aux_sym_10234 : ∀ n, ‖z.coeff n‖ ≤ 1) {s t : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 20) (aux_sym_9449 : t ≠ 0)
    (ht : ‖t‖ < 1 / 20)
    (h : (∑' n : ℤ, y.coeff n * s ^ n) * (∑' n : ℤ, z.coeff n * t ^ n) =
      (∑' n : ℤ, y.coeff n * t ^ n) * (∑' n : ℤ, z.coeff n * s ^ n)) : s = t := by
  set aux_sym_1371 : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - a) with h_step_52055
  set aux_sym_7755 : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - ((a + 1 : ℕ) : ℤ)) with hcz
  have h_step_21068 : ∀ j, ‖aux_sym_1371 j‖ ≤ 1 := fun j => hy1 _
  have h_step_42472 : ∀ j, ‖aux_sym_7755 j‖ ≤ 1 := fun j => aux_sym_10234 _
  have h_step_52221 : aux_sym_1371 0 = 1 := by simp [h_step_52055, hy]
  have h_step_887 : aux_sym_7755 0 = 1 := by simp only [hcz, Nat.cast_zero, zero_sub]; exact hz
  rw [coeff_sum_eq_of_laurent_lem hy0 hs0, coeff_sum_eq_of_laurent_lem hy0 aux_sym_9449, coeff_sum_eq_of_laurent_lem h_step_18726 hs0,
    coeff_sum_eq_of_laurent_lem h_step_18726 aux_sym_9449] at h
  set aux_sym_990 := ∑' k : ℕ, aux_sym_1371 k * s ^ k
  set aux_sym_9424 := ∑' k : ℕ, aux_sym_1371 k * t ^ k
  set aux_sym_4529 := ∑' k : ℕ, aux_sym_7755 k * s ^ k
  set aux_sym_2361 := ∑' k : ℕ, aux_sym_7755 k * t ^ k
  have aux_sym_2965 : s ^ (-(a : ℤ)) = s * s ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ hs0]; congr 1; push_cast; ring
  have h_step_16013 : t ^ (-(a : ℤ)) = t * t ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ aux_sym_9449]; congr 1; push_cast; ring
  rw [aux_sym_2965, h_step_16013] at h
  have hu : s ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hs0
  have aux_sym_6589 : t ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ aux_sym_9449
  have key : s * aux_sym_990 * aux_sym_2361 = t * aux_sym_9424 * aux_sym_4529 := by
    have : s ^ (-((a + 1 : ℕ) : ℤ)) * t ^ (-((a + 1 : ℕ) : ℤ)) * (s * aux_sym_990 * aux_sym_2361 - t * aux_sym_9424 * aux_sym_4529) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (mul_ne_zero hu aux_sym_6589)
    · exact sub_eq_zero.mp h1
  have hs' : ‖s‖ ≤ 1 / 20 := hs.le
  have ht' : ‖t‖ ≤ 1 / 20 := ht.le
  have h_step_41736 : ∀ w : ℂ, ‖w‖ ≤ 1 / 20 → ‖w‖ / (1 - ‖w‖) ≤ 1 / 19 := by
    intro w hw
    rw [div_le_iff₀ (by linarith)]
    linarith
  have aux_sym_8407 : ‖aux_sym_990 - 1‖ ≤ 1 / 19 := by
    have := norm_sum_le_of_complex_lem_37 h_step_21068 (s := s) (by linarith); rw [h_step_52221] at this
    exact this.trans (h_step_41736 s hs')
  have aux_sym_6691 : ‖aux_sym_2361 - 1‖ ≤ 1 / 19 := by
    have := norm_sum_le_of_complex_lem_37 h_step_42472 (s := t) (by linarith); rw [h_step_887] at this
    exact this.trans (h_step_41736 t ht')
  have aux_sym_5404 : ‖aux_sym_4529 - 1‖ ≤ 1 / 19 := by
    have := norm_sum_le_of_complex_lem_37 h_step_42472 (s := s) (by linarith); rw [h_step_887] at this
    exact this.trans (h_step_41736 s hs')
  have l1 : ‖aux_sym_9424 - aux_sym_990‖ ≤ 10 / 9 * ‖s - t‖ := by
    rw [norm_sub_rev]; exact norm_sum_le_of_complex_lem_9 h_step_21068 hs' ht'
  have aux_sym_1247 : ‖aux_sym_4529 - aux_sym_2361‖ ≤ 10 / 9 * ‖s - t‖ := norm_sum_le_of_complex_lem_9 h_step_42472 hs' ht'
  have h_step_44629 : 18 / 19 ≤ ‖aux_sym_990‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - aux_sym_990); simp at this
    rw [norm_sub_rev] at aux_sym_8407; linarith [norm_sub_rev (1 : ℂ) aux_sym_990]
  have h_step_53893 : ‖aux_sym_990‖ ≤ 20 / 19 := by
    have := norm_le_insert' aux_sym_990 1; simp at this; linarith
  have h_step_19724 : 18 / 19 ≤ ‖aux_sym_2361‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - aux_sym_2361); simp at this
    linarith [norm_sub_rev (1 : ℂ) aux_sym_2361]
  have h_step_10329 : ‖aux_sym_4529‖ ≤ 20 / 19 := by
    have := norm_le_insert' aux_sym_4529 1; simp at this; linarith
  have aux_sym_7377 : (s - t) * (aux_sym_990 * aux_sym_2361) = t * ((aux_sym_9424 - aux_sym_990) * aux_sym_4529 + aux_sym_990 * (aux_sym_4529 - aux_sym_2361)) := by
    linear_combination key
  have hn := congrArg norm aux_sym_7377
  rw [norm_mul, norm_mul, norm_mul] at hn
  have hd : ‖(aux_sym_9424 - aux_sym_990) * aux_sym_4529 + aux_sym_990 * (aux_sym_4529 - aux_sym_2361)‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) * 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 : ‖aux_sym_9424 - aux_sym_990‖ * ‖aux_sym_4529‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) :=
      mul_le_mul l1 h_step_10329 (norm_nonneg _) (by positivity)
    have e2 : ‖aux_sym_990‖ * ‖aux_sym_4529 - aux_sym_2361‖ ≤ 20 / 19 * (10 / 9 * ‖s - t‖) :=
      mul_le_mul h_step_53893 aux_sym_1247 (norm_nonneg _) (by norm_num)
    linarith
  have aux_sym_8200 : 18 / 19 * (18 / 19) ≤ ‖aux_sym_990‖ * ‖aux_sym_2361‖ :=
    mul_le_mul h_step_44629 h_step_19724 (by norm_num) (norm_nonneg _)
  have hst : ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) := by
    calc ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ ‖s - t‖ * (‖aux_sym_990‖ * ‖aux_sym_2361‖) :=
          mul_le_mul_of_nonneg_left aux_sym_8200 (norm_nonneg _)
      _ = ‖t‖ * ‖(aux_sym_9424 - aux_sym_990) * aux_sym_4529 + aux_sym_990 * (aux_sym_4529 - aux_sym_2361)‖ := hn
      _ ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) :=
          mul_le_mul ht' hd (norm_nonneg _) (by norm_num)
  have : ‖s - t‖ = 0 := by nlinarith [norm_nonneg (s - t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs4633.LaurentComplexNs2
