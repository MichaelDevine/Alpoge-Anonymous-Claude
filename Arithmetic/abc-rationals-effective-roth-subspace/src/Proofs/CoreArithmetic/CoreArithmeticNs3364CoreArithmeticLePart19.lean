import Proofs.CombinatoricsGraph.CoreArithmeticNs3364WeightsAbsLe1072Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart16
import Proofs.CoreArithmetic.CoreArithmeticNs2618CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace CoreArithmeticLawsNs2
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : CoreArithmeticLawsNs2 K dep τ)

theorem core_arithmetic_le_lem_5156 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (N : ℕ)
    (s t : WittSubspaceNs122 dep → ℝ≥0) (y : A.M.F) (hN : 0 < N) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hy : K.CoreArithmeticNs3568 a.frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.mvpolyPolyFinrankDef 50) 10 (K.Q ^ 10)) :
    N * (K.logHeightFinrankDef_6 a.infPlaceAbsInfPlaceDef (G.wt dep s t) - 3 * K.mvpolyPolyFinrankDef 9 * K.coreArithmeticDef_152 * K.J) ≤
      d.D y := by
  have h_eq_hyp_1620 := a.wittSubspaceDef_534 N s t y hN hst hy
  have h_eq_hyp_2968 : CoreArithmeticNs60.IsMvpolyPolyPropPred200 K.level a.frame y (N * K.mvpolyPolyFinrankDef 50) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    simpa using hy.core_arithmetic_prop_lem_586 h
  have htop := a.top y _ (hy.1.core_arithmetic_prop_lem_3634 h le_rfl)
    (mul_nonneg N.cast_nonneg (h.core_arithmetic_le_lem_6698 50).le) h_eq_hyp_2968
  unfold CoreArithmeticNs2618.logPrimePrimeDef at htop
  have sumDef_588 := (CombinatoricsGraphNs514.core_arithmetic_prop_of_card_lem_42 (Z' := a.frame) h 1 a.val_fld_160 (fun α => (a.size α).2)
    (card_le_lem_654 h hs).2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.core_arithmetic_le_lem_5590 (show 10 < 59 by norm_num)
    omega
  have h_step_hyp_16176 := (abs_le.1 (hy.abs_le_lem_2208 h sumDef_588 hy le_rfl le_rfl hc).2.2.1).2
  have hgd := (sum_le_lem_398 h hs N s t hst).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have val_fld_4140 := h.core_arithmetic_le_lem_2964
  have hP : 0 ≤ (N : ℝ) * K.J * K.coreArithmeticDef_152 := by positivity
  have core_arithmetic_eq_lem_2660 : K.Q * K.mvpolyPolyFinrankDef 10 = K.mvpolyPolyFinrankDef 9 := h.core_arithmetic_eq_lem_18716 9
  have h_eq_hyp_7662 := h.core_arithmetic_eq_lem_7064 (a := 11) (i := 39) (j := 50) rfl
  have h_eq_hyp_8392 : K.mvpolyPolyFinrankDef 50 ≤ K.coreArithmeticDef_152 := h.core_arithmetic_le_lem_1632 (Nat.zero_le 50) |>.trans_eq
    K.core_arithmetic_eq_lem_9314
  have matrix_linear_le_lem_1420 := h.core_arithmetic_le_lem_548 (show 9 < 10 by norm_num)
  have h_lt_hyp_1800 := h.core_arithmetic_le_lem_548 (show 9 < 39 by norm_num)
  have h_lt_hyp_1836 := h.core_arithmetic_le_lem_548 (show 9 < 40 by norm_num)
  have h_eq_hyp_1038 := h.core_arithmetic_le_lem_6698 10
  have h_eq_hyp_3816 := h.core_arithmetic_le_lem_6698 40
  have a1 : K.mvpolyPolyFinrankDef 10 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤
      9 / 10 * K.mvpolyPolyFinrankDef 9 * (N * K.J * K.coreArithmeticDef_152) +
        K.mvpolyPolyFinrankDef 10 * (N * K.J * K.coreArithmeticDef_152) :=
    calc K.mvpolyPolyFinrankDef 10 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254
        ≤ K.mvpolyPolyFinrankDef 10 * K.J * (N * (9 / 10 * K.Q * K.coreArithmeticDef_152) + N * K.coreArithmeticDef_152) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left h_eq_hyp_8392 (N.cast_nonneg (α := ℝ))]
      _ = 9 / 10 * (K.Q * K.mvpolyPolyFinrankDef 10) * (N * K.J * K.coreArithmeticDef_152) +
          K.mvpolyPolyFinrankDef 10 * (N * K.J * K.coreArithmeticDef_152) := by ring
      _ = _ := by rw [core_arithmetic_eq_lem_2660]
  have a2 : (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_152 * K.J * (N * K.mvpolyPolyFinrankDef 50) =
      K.mvpolyPolyFinrankDef 39 * (N * K.J * K.coreArithmeticDef_152) := by
    rw [← h_eq_hyp_7662]; ring
  have a3 : K.mvpolyPolyFinrankDef 40 * K.J ≤ K.mvpolyPolyFinrankDef 40 * (N * K.J * K.coreArithmeticDef_152) :=
    mul_le_mul_of_nonneg_left (by nlinarith [one_le_mul_of_one_le_of_one_le hN1 val_fld_4140]) h_eq_hyp_3816.le
  nlinarith [mul_le_mul_of_nonneg_right matrix_linear_le_lem_1420 hP, mul_le_mul_of_nonneg_right h_lt_hyp_1800 hP,
    mul_le_mul_of_nonneg_right h_lt_hyp_1836 hP, mul_nonneg (h.core_arithmetic_le_lem_6698 9).le hP]

theorem core_arithmetic_le_lem_4626 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ)
    (w : MatrixLinearNs1586 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ)
    (hx : K.CoreArithmeticNs3568 a.frame w x (K.mvpolyPolyFinrankDef 60) 100 1) (hn : norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ K.Q * K.coreArithmeticDef_152)
    (hD : CoreArithmeticNs2618.logPrimePrimeDef d a.q a.Λ x ≤ 2 * K.mvpolyPolyFinrankDef 9 * K.coreArithmeticDef_152 * K.J) :
    ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.mvpolyPolyFinrankDef 4 ∧
      -(K.mvpolyPolyFinrankDef 4 * K.J) ≤ CoreArithmeticNs2618.logPrimeDef_4 d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_34918, hComp⟩ :=
    CoreArithmeticNs60.core_arithmetic_prop_lem_3226 core_arithmetic_eq_lem_20226 core_arithmetic_eq_lem_12288 CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  obtain ⟨h_step_hyp_41426, hL2, h_lt_hyp_998, h_step_hyp_4592⟩ := h.core_arithmetic_le_lem_824
  set L : ℕ := ⌈K.mvpolyPolyFinrankDef 4⌉₊
  obtain ⟨hfin, val_fld_5684, h_coeff_ne_zero_hyp_14⟩ := hx.1
  obtain ⟨hrf, h_sum_eq_hyp_28, h_finrank_le_hyp_54, hrn, -, c, hc1, norm_le_lem_26, h_eq_hyp_4572⟩ :=
    CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.core_arithmetic_eq_lem_8106 A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.convex_measure_eq_lem_7024 hfin val_fld_5684 h_lt_hyp_998
  set r := ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr : K.CoreArithmeticNs656 2 r :=
    ⟨hrf, h_sum_eq_hyp_28.mono (by omega), by push_cast at h_coeff_ne_zero_hyp_14 ⊢; linarith [h.core_arithmetic_le_lem_4090]⟩
  have h_eq_hyp_2968 : CoreArithmeticNs60.IsMvpolyPolyPropPred200 K.level a.frame r (K.mvpolyPolyFinrankDef 60) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine h_step_hyp_34918 K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (ConvexMeasureNs1968.convex_measure_eq_lem_3780 _ _) (ConvexMeasureNs1968.convex_measure_eq_lem_7178 _ _) (hx.core_arithmetic_prop_lem_586 h)) le_rfl ?_ ?_
    · push_cast; linarith [h.normDef_24.1]
    · push_cast; nlinarith [h.core_arithmetic_le_lem_5734, h.core_arithmetic_le_lem_3050 10]
  have htop := a.top r _ (hr.core_arithmetic_prop_lem_3634 h
    (le_trans (by norm_num) (h.prop_fld_278.trans (Nat.le_self_pow (by norm_num) _))))
    (h.core_arithmetic_le_lem_6698 60).le h_eq_hyp_2968
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have val_fld_4140 := h.core_arithmetic_le_lem_2964
  have hP : 0 ≤ K.coreArithmeticDef_152 * K.J := by positivity
  have core_arithmetic_eq_lem_2660 : K.Q * K.mvpolyPolyFinrankDef 10 = K.mvpolyPolyFinrankDef 9 := h.core_arithmetic_eq_lem_18716 9
  have h_eq_hyp_8504 := h.core_arithmetic_eq_lem_7064 (a := 11) (i := 49) (j := 60) rfl
  have witt_subspace_eq_lem_2668 : K.mvpolyPolyFinrankDef 4 * K.mvpolyPolyFinrankDef 4 = K.mvpolyPolyFinrankDef 8 * K.coreArithmeticDef_152 :=
    K.core_arithmetic_eq_lem_14398 4 4
  have t1 : K.mvpolyPolyFinrankDef 10 * K.J * norm_integral_eq_of_measurable_lem r.matrix_linear_eq_lem_3254 ≤ K.mvpolyPolyFinrankDef 9 * (K.coreArithmeticDef_152 * K.J) :=
    calc K.mvpolyPolyFinrankDef 10 * K.J * norm_integral_eq_of_measurable_lem r.matrix_linear_eq_lem_3254 ≤ K.mvpolyPolyFinrankDef 10 * K.J * (K.Q * K.coreArithmeticDef_152) := by
          gcongr
          · exact mul_nonneg (h.core_arithmetic_le_lem_6698 10).le matrix_eq_zero_lem_168.le
          · exact hrn.trans hn
      _ = K.mvpolyPolyFinrankDef 9 * (K.coreArithmeticDef_152 * K.J) := by rw [← core_arithmetic_eq_lem_2660]; ring
  have t2 : (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_152 * K.J * K.mvpolyPolyFinrankDef 60 =
      K.mvpolyPolyFinrankDef 49 * (K.coreArithmeticDef_152 * K.J) := by
    rw [← h_eq_hyp_8504]; ring
  have matrix_linear_le_lem_2088 : K.mvpolyPolyFinrankDef 40 * K.J ≤ K.mvpolyPolyFinrankDef 40 * (K.coreArithmeticDef_152 * K.J) := by
    nlinarith [mul_le_mul_of_nonneg_left val_fld_4140 (mul_nonneg (h.core_arithmetic_le_lem_6698 40).le matrix_eq_zero_lem_168.le)]
  have matrix_linear_lt_lem_352 := mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_548 (show 9 < 49 by norm_num)) hP
  have matrix_linear_eq_lem_12402 := mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_548 (show 9 < 40 by norm_num)) hP
  have matrix_linear_prop_lem_1706 := mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_548 (show 8 < 9 by norm_num)) hP
  refine ⟨c, ?_, ?_, ?_⟩
  · have : (⌊b⌋ : ℝ) + 1 ≤ c := by exact_mod_cast hc1
    linarith [Int.lt_floor_add_one b]
  · have : (c : ℝ) ≤ ⌊b⌋ + L := by exact_mod_cast norm_le_lem_26
    linarith [Int.floor_le b]
  · by_contra hlt
    push Not at hlt
    have h_le_hyp_4022 : (0 : ℝ) < L := by exact_mod_cast h_lt_hyp_998
    have h1 : (L : ℝ) * CoreArithmeticNs2618.logPrimeDef_4 d a.q a.Λ (x.step c) ≤ -(K.mvpolyPolyFinrankDef 8 * (K.coreArithmeticDef_152
        * K.J)) :=
      calc (L : ℝ) * CoreArithmeticNs2618.logPrimeDef_4 d a.q a.Λ (x.step c) ≤ L * -(K.mvpolyPolyFinrankDef 4 * K.J) :=
          by gcongr
        _ ≤ K.mvpolyPolyFinrankDef 4 * -(K.mvpolyPolyFinrankDef 4 * K.J) :=
          mul_le_mul_of_nonpos_right h_step_hyp_41426 (by nlinarith [h.core_arithmetic_le_lem_6698 4])
        _ = -(K.mvpolyPolyFinrankDef 4 * K.mvpolyPolyFinrankDef 4 * K.J) := by ring
        _ = _ := by rw [witt_subspace_eq_lem_2668]; ring
    unfold CoreArithmeticNs2618.logPrimePrimeDef at htop hD h_eq_hyp_4572
    linarith [mul_pos (h.core_arithmetic_le_lem_6698 9) (mul_pos h.core_arithmetic_le_lem_2562 matrix_eq_zero_lem_168)]

private theorem core_arithmetic_exists_of_abs_lem (h : K.CombinatoricsGraphNs192) (hs : CardStruct94 K dep τ) (s t : WittSubspaceNs122 dep → ℝ≥0) :
    ∃ y : A.M.F, A.ConvexMeasureReductionNs2 y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.CoreArithmeticNs540 y ∧
      K.CoreArithmeticNs3568 a.frame (G.wt dep s t) y (K.mvpolyPolyFinrankDef 60) 100 1 ∧
      d.D y ≤ K.logHeightFinrankDef_6 a.infPlaceAbsInfPlaceDef (G.wt dep s t) + K.mvpolyPolyFinrankDef 60 * K.coreArithmeticDef_152 * K.J ∧
      norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ K.Q * K.coreArithmeticDef_152 ∧
      CoreArithmeticNs2618.logPrimePrimeDef d a.q a.Λ y ≤ 2 * K.mvpolyPolyFinrankDef 9 * K.coreArithmeticDef_152 * K.J) := by
  have hK := h.core_arithmetic_eq_lem_8706
  by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
  swap
  · exact ⟨0, (CombinatoricsGraphNs514.core_arithmetic_eq_lem_11552 hK).1, fun h' => absurd h' hst⟩
  have hw := sum_le_lem_398 hK hs 1 s t hst
  have h_sum_hyp_258 : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have := hK.core_arithmetic_le_lem_3370 (show 1 < 28 by norm_num)
    rw [pow_one] at this
    linarith [hw.2, hK.core_arithmetic_le_lem_6550]
  have hcard := (card_le_lem_654 hK hs).2.2
  obtain ⟨y, h_tendsto_hyp_20, hy, hD⟩ := h.core_arithmetic_prop_lem_2318 a.frame a.infPlaceAbsInfPlaceDef (G.wt dep s t)
    (fun α => ⟨(a.size α).1, core_arithmetic_eq_lem_20226.2.1 a.frame a.infPlaceAbsInfPlaceDef 0 a.val_fld_160 α⟩) hcard h_sum_hyp_258
  have sumDef_588 := (CombinatoricsGraphNs514.core_arithmetic_prop_of_card_lem_42 (Z' := a.frame) hK 1 a.val_fld_160 (fun α => (a.size α).2)
    hcard).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := hK.core_arithmetic_le_lem_5590 (show 0 < 59 by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have h_step_hyp_16176 := (abs_le.1 (hy.abs_le_lem_2208 hK sumDef_588 hy (by norm_num) (by norm_num) hc).2.2.1).2
  have hgd : CoreArithmeticNs3958.coreArithmeticDef_1642 K.level (G.wt dep s t) 0 ≤ 9 / 10 * K.Q * K.coreArithmeticDef_152 :=
      by simpa using hw.1
  have hy' : K.CoreArithmeticNs3568 a.frame (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.mvpolyPolyFinrankDef 50) 10
      (K.Q ^ 10) := by
    simpa using hy.mono hK (hK.core_arithmetic_le_lem_1632 (show 50 ≤ 60 by norm_num)) (by norm_num)
      (hK.core_arithmetic_le_lem_418 10)
  have h_eq_hyp_1620 := a.wittSubspaceDef_534 1 s t y one_pos hst hy'
  simp only [Nat.cast_one, one_mul] at h_eq_hyp_1620
  have h_eq_hyp_4608 : K.mvpolyPolyFinrankDef 60 ≤ K.coreArithmeticDef_152 :=
    (hK.core_arithmetic_le_lem_1632 (Nat.zero_le 60)).trans_eq K.core_arithmetic_eq_lem_9314
  have h_le_hyp_12122 : K.mvpolyPolyFinrankDef 60 * K.coreArithmeticDef_152 * K.J ≤ K.mvpolyPolyFinrankDef 9 * K.coreArithmeticDef_152 * K.J := by
    gcongr
    · exact hK.core_arithmetic_le_lem_4924.le
    · exact hK.core_arithmetic_le_lem_2562.le
    · exact hK.core_arithmetic_le_lem_1632 (by norm_num)
  refine ⟨y, hy.1.1, fun _ => ⟨h_tendsto_hyp_20, hy, hD, ?_, ?_⟩⟩
  · nlinarith [hK.core_arithmetic_le_lem_5358, hK.core_arithmetic_le_lem_2562]
  · unfold CoreArithmeticNs2618.logPrimePrimeDef
    linarith

theorem core_arithmetic_exists_lem_242 (h : K.CombinatoricsGraphNs192) (hs : CardStruct94 K dep τ) : Nonempty a.CoreArithmeticNs64 := by
  choose x hxf hxr using a.core_arithmetic_exists_of_abs_lem h hs
  have hl : ∀ s t (b : ℝ), ∃ l : ℤ, b * K.coreArithmeticDef_1074 ≤ l ∧
      l ≤ b * K.coreArithmeticDef_1074 + 2 * K.mvpolyPolyFinrankDef 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.mvpolyPolyFinrankDef 4 * K.J) ≤ CoreArithmeticNs2618.logPrimeDef_4 d a.q a.Λ ((x s
          t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hy, -, hn, hD⟩ := hxr s t hst
      obtain ⟨l, hl⟩ := a.core_arithmetic_le_lem_4626 h.core_arithmetic_eq_lem_8706 hs _ _ (b * K.coreArithmeticDef_1074) hy hn hD
      exact ⟨l, hl.1, hl.2.1, fun _ => hl.2.2⟩
    · refine ⟨⌈b * K.coreArithmeticDef_1074⌉, Int.le_ceil _, ?_, fun h' => absurd h' hst⟩
      linarith [Int.ceil_lt_add_one (b * K.coreArithmeticDef_1074),
        h.core_arithmetic_eq_lem_8706.core_arithmetic_le_lem_5662 (show 4 ≤ 60 by norm_num)]
  choose level h_step_hyp_15066 h_step_hyp_35016 h_step_hyp_62602 using hl
  exact ⟨⟨x, level, hxf, hxr, fun s t b => ⟨h_step_hyp_15066 s t b, h_step_hyp_35016 s t b⟩, h_step_hyp_62602⟩⟩

end CoreArithmeticLawsNs2

end ExplicitBounds.CoreArithmeticNs3364
