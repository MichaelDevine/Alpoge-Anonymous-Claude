module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero

public section

namespace Corollaries.ConvexMeasureNs782

open AbcStatement

private lemma coprime_lt_lem_8 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : wittSubspaceDef_222 A B ≠ 0) :
    0 < (IsConvexMeasureLtPred52 A B).1 ∧ 0 < (IsConvexMeasureLtPred52 A B).2 ∧
      (IsConvexMeasureLtPred52 A B).1.Coprime (IsConvexMeasureLtPred52 A B).2 := by
  have hg0 : 0 < convexMeasureDef_674 A B := Nat.gcd_pos_of_pos_right _ (by positivity)
  have h_step_hyp_36490 : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hsq : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hu : convexMeasureDef_626 A B * convexMeasureDef_674 A B = 4 * A ^ 3 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (h_step_hyp_36490 ▸ Nat.gcd_dvd_left _ _))
  have core_arithmetic_eq_lem_15176 : convexMeasureDef_720 A B * convexMeasureDef_674 A B = 27 * B ^ 2 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hsq ▸ Nat.gcd_dvd_right _ _))
  have hw : convexMeasureDef_356 A B * convexMeasureDef_674 A B = wittSubspaceDef_222 A B := by
    rw [convexMeasureDef_356, add_mul, hu, core_arithmetic_eq_lem_15176, wittSubspaceDef_222]
  have hu0 : convexMeasureDef_626 A B ≠ 0 := left_ne_zero_of_mul (by rw [hu]; positivity)
  have abs_sum_le_lem_246 : convexMeasureDef_720 A B ≠ 0 := left_ne_zero_of_mul (by rw [core_arithmetic_eq_lem_15176]; positivity)
  have hw0 : convexMeasureDef_356 A B ≠ 0 := left_ne_zero_of_mul (by rw [hw]; exact hD)
  have hcop : IsCoprime (convexMeasureDef_626 A B) (convexMeasureDef_720 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := Int.gcd_mul_right (convexMeasureDef_626 A B) (convexMeasureDef_674 A B) (convexMeasureDef_720 A B)
    rw [hu, core_arithmetic_eq_lem_15176, Int.natAbs_natCast, Int.gcd_eq_natAbs, h_step_hyp_36490, hsq] at h
    exact (Nat.mul_eq_right hg0.ne').mp h.symm
  obtain ⟨x, y, hxy⟩ := hcop
  have hwu : IsCoprime (convexMeasureDef_356 A B) (convexMeasureDef_626 A B) :=
    ⟨y, x - y, by rw [convexMeasureDef_356]; linear_combination hxy⟩
  have hvw : IsCoprime (convexMeasureDef_720 A B) (convexMeasureDef_356 A B) :=
    ⟨y - x, x, by rw [convexMeasureDef_356]; linear_combination hxy⟩
  unfold IsConvexMeasureLtPred52
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr abs_sum_le_lem_246,
      Int.isCoprime_iff_nat_coprime.mp ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, Int.isCoprime_iff_nat_coprime.mp hwu⟩
  · exact ⟨Int.natAbs_pos.mpr abs_sum_le_lem_246, Int.natAbs_pos.mpr hw0, Int.isCoprime_iff_nat_coprime.mp hvw⟩

private lemma coprime_le_lem_12 (hPR : IsCoreArithmeticNeZeroPred20) {K : ℕ → ℕ}
    (hH : IsCoprimeLePred8 K) {X Z : ℝ} (hX : 1 ≤ X) (IsConvexMeasureExistsPred82 : 1 ≤ Z) {s : ℕ} (hs : 1 ≤ s)
    {A B : ℤ} (hAB : IsConvexMeasureNeZeroPred6 X Z A B) (hst : IsProdLePred18 A B = s) :
    0 < (IsConvexMeasureLtPred52 A B).1 ∧ 0 < (IsConvexMeasureLtPred52 A B).2 ∧
      (IsConvexMeasureLtPred52 A B).1.Coprime (IsConvexMeasureLtPred52 A B).2 ∧
      (((IsConvexMeasureLtPred52 A B).1 + (IsConvexMeasureLtPred52 A B).2 : ℕ) : ℝ) ≤ convexMeasureDef_796 K * X ^ 8 ∧
      (naturalRadical ((IsConvexMeasureLtPred52 A B).1 * (IsConvexMeasureLtPred52 A B).2 * ((IsConvexMeasureLtPred52 A B).1 + (IsConvexMeasureLtPred52 A B).2)) :
          ℝ) ≤
        (((IsConvexMeasureLtPred52 A B).1 + (IsConvexMeasureLtPred52 A B).2 : ℕ) : ℝ) *
          (abelianHeightsDef_430 * X * Z ^ (-(1 : ℝ) / 6) / s) := by
  obtain ⟨h_step_hyp_26672, hA, hB, hD, hN, h_mem_hyp_2262⟩ := hAB
  obtain ⟨ha, hb, hab⟩ := coprime_lt_lem_8 hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B h_step_hyp_26672 hA hB hD
  rw [hst] at h1
  set a := (IsConvexMeasureLtPred52 A B).1
  set b := (IsConvexMeasureLtPred52 A B).2
  have h_le_hyp_11060 : ((a + b : ℕ) : ℝ) ≤ 31 * (artin_galois_eq_lem_3504 A B : ℝ) := by exact_mod_cast h2
  set r : ℝ := (naturalRadical (a * b * (a + b)) : ℝ)
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_step_hyp_13634
  set H : ℝ := (artin_galois_eq_lem_3504 A B : ℝ)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc : 0 < c := by rw [h_step_hyp_13634]; exact_mod_cast Nat.add_pos_left ha b
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hR : (1 : ℝ) ≤ abelianHeightsDef_430 := by unfold abelianHeightsDef_430; norm_num
  have key : r * s ≤ abelianHeightsDef_430 * X * c * H ^ (-(1 : ℝ) / 6) := by
    calc r * s ≤ abelianHeightsDef_430 * IsProdLePred24 A B * c * H ^ (-(1 : ℝ) / 6) := h1
      _ ≤ abelianHeightsDef_430 * X * c * H ^ (-(1 : ℝ) / 6) := by gcongr
  have h_lt_hyp_2112 : 0 < c / 31 := by positivity
  have h_step_hyp_58808 : H ^ (-(1 : ℝ) / 6) ≤ (c / 31) ^ (-(1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_nonpos h_lt_hyp_2112 (by linarith) (by norm_num)
  have h_le_hyp_344 : c * (c / 31) ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
    calc c * (c / 31) ^ (-(1 : ℝ) / 6)
        = 31 * ((c / 31) ^ (1 : ℝ) * (c / 31) ^ (-(1 : ℝ) / 6)) := by rw [Real.rpow_one]; ring
      _ = 31 * (c / 31) ^ ((5 : ℝ) / 6) := by rw [← Real.rpow_add h_lt_hyp_2112]; norm_num
      _ ≤ 31 * c ^ ((5 : ℝ) / 6) := by gcongr; linarith
  have hL : r ≤ 31 * abelianHeightsDef_430 * X * c ^ ((5 : ℝ) / 6) := by
    calc r ≤ r * s := le_mul_of_one_le_right hr hs'
      _ ≤ abelianHeightsDef_430 * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ abelianHeightsDef_430 * X * (c * (c / 31) ^ (-(1 : ℝ) / 6)) := by
          rw [mul_assoc _ c]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_hyp_58808 hc.le) (by positivity)
      _ ≤ abelianHeightsDef_430 * X * (31 * c ^ ((5 : ℝ) / 6)) := by gcongr
      _ = 31 * abelianHeightsDef_430 * X * c ^ ((5 : ℝ) / 6) := by ring
  have val_fld_5668 : (1 : ℝ) ≤ 31 * abelianHeightsDef_430 * X := by nlinarith
  refine ⟨ha, hb, hab, ?_, ?_⟩
  · calc c ≤ (K 34 : ℝ) ^ 7 * (31 * abelianHeightsDef_430 * X) ^ 8 := hH _ val_fld_5668 a b ha hb hab hL
      _ = ((K 34 ^ 7 * (31 * abelianHeightsDef_430) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast; ring
      _ ≤ convexMeasureDef_796 K * X ^ 8 := by
          gcongr
          unfold convexMeasureDef_796
          exact_mod_cast le_max_right _ _
  · rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc r * s ≤ abelianHeightsDef_430 * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ abelianHeightsDef_430 * X * c * Z ^ (-(1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) h_mem_hyp_2262 (by norm_num))
            (by positivity)
      _ = c * (abelianHeightsDef_430 * X * Z ^ (-(1 : ℝ) / 6)) := by ring

private lemma combinatorics_graph_le_of_coprime_lem_8 {K : ℕ → ℕ} (hK : IsFinPlaceLogHeightDiscrNeZeroPred K) (m : ℕ) {X₁ Y : ℝ}
    (hX₁ : 1 ≤ X₁) (hY : 0 < Y) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : ((a + b : ℕ) : ℝ) ≤ X₁) (hr : (naturalRadical (a * b * (a + b)) : ℝ) ≤ ((a + b : ℕ) : ℝ) * Y) :
    max 1 Y ≤ max 1 (K m : ℝ) * X₁ ^ (1 / ((m : ℝ) + 1)) * Y := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have hd : 0 ≤ d := by positivity
  have h_mem_hyp_2866 : 1 ≤ X₁ ^ d := Real.one_le_rpow hX₁ hd
  have hM : 1 ≤ max 1 (K m : ℝ) := le_max_left _ _
  rcases le_total 1 Y with h | h
  · rw [max_eq_right h]
    calc Y = 1 * 1 * Y := by ring
      _ ≤ max 1 (K m : ℝ) * X₁ ^ d * Y := by gcongr
  rw [max_eq_left h]
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_step_hyp_13634
  have hc0 : 0 < c := by rw [h_step_hyp_13634]; exact_mod_cast Nat.add_pos_left ha b
  have habc : c ≤ K m * (naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + d) := hK m a b (a + b) ha hb hab rfl
  have h1 : (naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + d) ≤ (c * Y) ^ (1 + d) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity)
  have h2 : (c * Y) ^ (1 + d) = c * c ^ d * Y ^ (1 + d) := by
    rw [Real.mul_rpow hc0.le hY.le, Real.rpow_add hc0, Real.rpow_one]
  have h3 : Y ^ (1 + d) ≤ Y := by
    calc Y ^ (1 + d) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hY h (by linarith)
      _ = Y := Real.rpow_one Y
  have h4 : c ^ d ≤ X₁ ^ d := Real.rpow_le_rpow hc0.le hc hd
  have h_le_hyp_10896 : (K m : ℝ) ≤ max 1 (K m : ℝ) := le_max_right _ _
  refine le_of_mul_le_mul_left ?_ hc0
  calc c * 1 = c := mul_one c
    _ ≤ K m * (naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + d) := habc
    _ ≤ max 1 (K m : ℝ) * (c * c ^ d * Y ^ (1 + d)) := by rw [← h2]; gcongr
    _ ≤ max 1 (K m : ℝ) * (c * X₁ ^ d * Y) := by gcongr
    _ = c * (max 1 (K m : ℝ) * X₁ ^ d * Y) := by ring

private lemma card_le_lem_960 (hO : IsCardLePred104) (m : ℕ) {X₁ : ℝ} (hX₁ : 1 ≤ X₁)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : ((a + b : ℕ) : ℝ) ≤ X₁) :
    6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card ≤
      36 * coreArithmeticDef_2496 m * X₁ ^ (3 * (1 / ((m : ℝ) + 1))) := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have core_arithmetic_exists_lem_828 : 0 ≤ d := by positivity
  have core_arithmetic_eq_lem_3242 : d ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hN : 1 ≤ 6 * a * b * (a + b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_le_hyp_4490 : ((6 * a * b * (a + b) : ℕ) : ℝ) ≤ 6 * ((a + b : ℕ) : ℝ) ^ 3 := by
    have hab : a * b ≤ (a + b) ^ 2 := by nlinarith
    have : 6 * a * b * (a + b) ≤ 6 * (a + b) ^ 3 := by
      calc 6 * a * b * (a + b) = 6 * (a * b) * (a + b) := by ring
        _ ≤ 6 * (a + b) ^ 2 * (a + b) := by gcongr
        _ = 6 * (a + b) ^ 3 := by ring
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := Nat.cast_nonneg _
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ^ d ≤ 6 := by
    calc (6 : ℝ) ^ d ≤ 6 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) core_arithmetic_eq_lem_3242
      _ = 6 := Real.rpow_one 6
  have deriv_coeff_nat_deg_le_lem_6 : (((a + b : ℕ) : ℝ) ^ 3) ^ d ≤ (X₁ ^ 3) ^ d :=
    Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hc0 hc 3) core_arithmetic_exists_lem_828
  have h_le_hyp_8760 : X₁ ^ (3 * d) = (X₁ ^ 3) ^ d := by
    rw [Real.rpow_mul (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc 6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card
      ≤ 6 * (coreArithmeticDef_2496 m * ((6 * a * b * (a + b) : ℕ) : ℝ) ^ d) := by gcongr; exact hO m _ hN
    _ ≤ 6 * (coreArithmeticDef_2496 m * (6 * ((a + b : ℕ) : ℝ) ^ 3) ^ d) := by gcongr
    _ = 6 * coreArithmeticDef_2496 m * (6 ^ d * (((a + b : ℕ) : ℝ) ^ 3) ^ d) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ ≤ 6 * coreArithmeticDef_2496 m * (6 * (X₁ ^ 3) ^ d) := by gcongr
    _ = 36 * coreArithmeticDef_2496 m * X₁ ^ (3 * d) := by rw [h_le_hyp_8760]; ring

theorem combinatorics_graph_eq_lem_5280 : IsCoreArithmeticEqPred1984 := by
  intro hPR hF hO K C hK hH hC n X Z hX IsConvexMeasureExistsPred82 s hs S hS
  set d : ℝ := 1 / (((80 * n + 79 : ℕ) : ℝ) + 1) with hd
  set X₁ : ℝ := convexMeasureDef_796 K * X ^ 8 with hX₁
  set Y : ℝ := abelianHeightsDef_430 * X * Z ^ (-(1 : ℝ) / 6) / s with hY
  have hA1 : (2 : ℝ) ≤ convexMeasureDef_796 K := by
    unfold convexMeasureDef_796; exact_mod_cast le_max_left _ _
  have h_le_hyp_1170 : 2 ≤ X₁ := by
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ convexMeasureDef_796 K * X ^       8 := mul_le_mul hA1 (one_le_pow₀ hX) zero_le_one (by positivity)
  have h_mem_hyp_2608 : 0 < Y := by
    have : (0 : ℝ) < abelianHeightsDef_430 := by unfold abelianHeightsDef_430; positivity
    have : (0 : ℝ) < s := by exact_mod_cast hs
    have : (0 : ℝ) < Z := by linarith
    have : (0 : ℝ) < X := by linarith
    positivity
  set T := S.image fun q : ℤ × ℤ ↦ IsConvexMeasureLtPred52 q.1 q.2 with h_step_hyp_58650
  have hT : ∀ t ∈ T, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X₁ ∧
      (naturalRadical (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact coprime_le_lem_12 hPR hH hX IsConvexMeasureExistsPred82 hs (hS q hq).1 (hS q hq).2
  rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
  have h_le_hyp_644 : max 1 Y ≤ max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y := by
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT _ (Finset.mem_image_of_mem _ hq₀)
    exact combinatorics_graph_le_of_coprime_lem_8 hK _ (by linarith) h_mem_hyp_2608 ha hb hab hc hr
  have hcell : (T.card : ℝ) ≤ C (80 * n + 79) * max 1 Y * X₁ ^ d := by
    refine hC _ X₁ (max 1 Y) h_le_hyp_1170 (le_max_left _ _) T fun t ht ↦ ?_
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT t ht
    exact ⟨ha, hb, hab, hc, hr.trans (by gcongr; exact le_max_right _ _)⟩
  have h_step_hyp_26934 : ∀ t ∈ T, ((S.filter fun q ↦ IsConvexMeasureLtPred52 q.1 q.2 = t).card : ℝ) ≤
      36 * coreArithmeticDef_2496 (80 * n + 79) * X₁ ^ (3 * d) := by
    intro t ht
    obtain ⟨ha, hb, -, hc, -⟩ := hT t ht
    have h := hF t.1 t.2 s (S.filter fun q ↦ IsConvexMeasureLtPred52 q.1 q.2 = t) fun q hq ↦ by
      rw [Finset.mem_filter] at hq
      obtain ⟨⟨h_step_hyp_26672, hA, hB, hD, -, -⟩, primeSpectrumIdealPrimeDef⟩ := hS q hq.1
      exact ⟨h_step_hyp_26672, hA, hB, hD, hq.2, primeSpectrumIdealPrimeDef⟩
    calc ((S.filter fun q ↦ IsConvexMeasureLtPred52 q.1 q.2 = t).card : ℝ)
        ≤ 6 * (2 : ℝ) ^ (6 * t.1 * t.2 * (t.1 + t.2)).primeFactors.card := by exact_mod_cast h
      _ ≤ _ := card_le_lem_960 hO _ (by linarith) ha hb hc
  have hcard : (S.card : ℝ) ≤ T.card * (36 * coreArithmeticDef_2496 (80 * n + 79) * X₁ ^ (3 * d)) := by
    calc (S.card : ℝ) = ∑ t ∈ T, ((S.filter fun q ↦ IsConvexMeasureLtPred52 q.1 q.2 = t).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_image (fun q : ℤ × ℤ ↦ IsConvexMeasureLtPred52 q.1 q.2) S
      _ ≤ ∑ _t ∈ T, (36 * coreArithmeticDef_2496 (80 * n + 79) * X₁ ^ (3 * d)) := Finset.sum_le_sum h_step_hyp_26934
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_le_hyp_12274 : 0 < X₁ := by linarith
  have hm : ((80 * n + 79 : ℕ) : ℝ) + 1 = 80 * ((n : ℝ) + 1) := by push_cast; ring
  have h_step_hyp_24122 : X₁ ^ (5 * d) ≤ convexMeasureDef_796 K * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
    have h_le_hyp_10114 : 5 * d ≤ 1 := by
      rw [hd, hm, mul_one_div, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [hX₁, Real.mul_rpow (by linarith) (by positivity)]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by linarith)
    · calc (convexMeasureDef_796 K : ℝ) ^ (5 * d) ≤ (convexMeasureDef_796 K : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) h_le_hyp_10114
        _ = convexMeasureDef_796 K := Real.rpow_one _
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hd, hm]
      congr 1
      field_simp
      norm_num
  have hF0 : 0 ≤ 36 * (coreArithmeticDef_2496 (80 * n + 79) : ℝ) * X₁ ^ (3 * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.rpow_nonneg h_le_hyp_12274.le _)
  have h_card_le_hyp_146 : (T.card : ℝ) ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) *
      X₁ ^ d :=
    hcell.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_644 (Nat.cast_nonneg _))
      (Real.rpow_nonneg h_le_hyp_12274.le _))
  calc (S.card : ℝ) ≤ T.card * (36 * coreArithmeticDef_2496 (80 * n + 79) * X₁ ^ (3 * d)) := hcard
    _ ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) * X₁ ^ d *
          (36 * coreArithmeticDef_2496 (80 * n + 79) * X₁ ^ (3 * d)) := mul_le_mul_of_nonneg_right h_card_le_hyp_146 hF0
    _ = 36 * coreArithmeticDef_2496 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          X₁ ^ (5 * d) := by
        rw [show 5 * d = d + d + 3 * d by ring, Real.rpow_add h_le_hyp_12274, Real.rpow_add h_le_hyp_12274]
        ring
    _ ≤ 36 * coreArithmeticDef_2496 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          (convexMeasureDef_796 K * X ^ (1 / (2 * ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left h_step_hyp_24122 <| mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (zero_le_one.trans (le_max_left _ _))) h_mem_hyp_2608.le
    _ = convexMeasureDef_498 K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, hY]
        unfold convexMeasureDef_498
        push_cast
        ring

end Corollaries.ConvexMeasureNs782
