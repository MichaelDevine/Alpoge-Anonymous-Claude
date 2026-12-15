import Proofs.CombinatoricsGraph.CoreArithmeticNs3364WeightsAbsLe1072Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart16
import Proofs.CoreArithmetic.CoreArithmeticNs2618CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem core_arithmetic_le_lem_5268 {a b m c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hc : 2 * c ≤ 2 * m * a ^ 2 + m ^ 2 * b ^ 2) : √(2 * c) ≤ m * (2 * a + b) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (sub_nonneg.2 hm)]

namespace CoreArithmeticNs1506
variable {R : CoreArithmeticLawsNs4 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem core_arithmetic_prop_lem_3206 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (hg : CoreArithmeticNs1506 R q m)
    (ω : ι → ℝ≥0) (hω : ∀ l, ω l = τ l ∨ ω l = 0) (hc : R.IsPrimePrimeLePred2 q ω) :
    IsLogLePred18 K q (R.submodule_eq_lem_8 q m) R.matrixDef_10 ω (R.primeDef_110 q m ω) := by
  intro x hx
  have lin_indep_exists_lem := (CombinatoricsGraphNs514.core_arithmetic_prop_of_card_lem_42 h (Z' := R.matrixDef_10) 1 R.val_fld_3420 (fun α => (core_arithmetic_le_lem_182 h _).2)
    (card_le_lem_654 h hs).2.2).2.1
  have h_eq_hyp_6882 : ∀ β : WittSubspaceNs122 dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) with e | e <;> simp [e, hs.prop_fld_1948]⟩
  have h_step_hyp_9270 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.core_arithmetic_le_lem_5590 (show 23 < 59 by norm_num)
    have := h.core_arithmetic_le_lem_418 10
    have : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [h.prop_fld_278]) (by norm_num)
    have : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    linarith
  have matrix_linear_le_lem_1420 : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.core_arithmetic_le_lem_5590 (show 10 < 59 by norm_num)
    omega
  have h_sum_hyp_128 := ((R.prop_fld ω).abs_le_lem_2208 h lin_indep_exists_lem (hx.polynomial_rings_eq_zero_lem_4 h (K.Q ^ 13)) (by norm_num) le_rfl h_step_hyp_9270).1
  have hxx := (hx.abs_le_lem_2208 h lin_indep_exists_lem hx le_rfl le_rfl matrix_linear_le_lem_1420).2.2.1
  have h_eq_hyp_4572 := combinatorics_graph_le_lem_304 h hs ω hω
  have hwt := (sum_le_lem_398 h hs 1 0 _ h_eq_hyp_6882).1
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have val_fld_4140 := h.core_arithmetic_le_lem_2964
  have hL := h.core_arithmetic_lt_lem_26
  have hQl {i : ℕ} (hi : 0 < i) : 100 * K.coreArithmeticDef_152 ≤ (K.Q : ℝ) ^ i * K.coreArithmeticDef_152 := by
    have := h.core_arithmetic_le_lem_3370 hi
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have coreArithmeticDef_1504 (i : ℕ) : K.mvpolyPolyFinrankDef i ≤ K.coreArithmeticDef_152 :=
    (h.core_arithmetic_le_lem_1632 (Nat.zero_le i)).trans_eq K.core_arithmetic_eq_lem_9314
  have h_eq_hyp_832 : ((K.Q ^ 13 : ℕ) : ℝ) * K.mvpolyPolyFinrankDef 50 = K.mvpolyPolyFinrankDef 37 := by
    rw [Nat.cast_pow]; exact h.core_arithmetic_eq_lem_7064 rfl
  have h_eq_hyp_3380 : K.coreArithmeticDef_2540 * ((K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) = K.mvpolyPolyFinrankDef 11 * K.J := by
    simp only [CombinatoricsGraphNs514.coreArithmeticDef_2540, CombinatoricsGraphNs514.core_arithmetic_eq_lem_1796]; field_simp
  have artin_galois_ne_zero_lem_828 : 100 * K.mvpolyPolyFinrankDef 11 ≤ K.mvpolyPolyFinrankDef 10 := h.core_arithmetic_le_lem_548 (by norm_num)
  have h_eq_hyp_42 := h.core_arithmetic_le_lem_6698 11
  have ha : norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ K.Q * K.coreArithmeticDef_152 := by
    linarith [(abs_le.1 hxx).2, coreArithmeticDef_1504 50, pow_one (K.Q : ℝ) ▸ hQl one_pos]
  have hδ : dist (R.Θ ω).matrix_linear_eq_lem_3254 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.matrix_linear_eq_lem_3254) ≤ (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152 := by
    rw [← FilteredRingGrading.abs_eq_lem_792]
    refine (FilteredRingGrading.abs_le_lem_1176 (show PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 h_sum_hyp_128).2, coreArithmeticDef_1504 60, coreArithmeticDef_1504 37, hQl two_pos]
  have ht : norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 ≤ (K.Q : ℝ) ^ 13 * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152 := by
    have h₁ : norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 ≤ dist (R.Θ ω).matrix_linear_eq_lem_3254 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.matrix_linear_eq_lem_3254) +
        norm_integral_eq_of_measurable_lem (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.matrix_linear_eq_lem_3254) := dist_triangle _ _ _
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ
    linarith
  have diff_on_diff_exists_lem_8 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have h_log_le_hyp_706 : (m : ℝ) * Real.log (q : ℕ) ≤ K.coreArithmeticDef_2540 :=
    hg.hi.trans (sub_le_self _ h.abelian_heights_le_lem_248.1)
  have h_coeff_eq_hyp_4 : (K.Q : ℝ) ^ 13 * K.coreArithmeticDef_2540 = K.J := h.core_arithmetic_le_lem_3482
  have h_le_hyp_2734 : K.mvpolyPolyFinrankDef 11 * K.J ≤ K.mvpolyPolyFinrankDef 10 * K.J :=
    mul_le_mul_of_nonneg_right (by linarith) matrix_eq_zero_lem_168.le
  constructor
  ·
    have hd : dist (R.primeDef_110 q m ω) (R.submodule_eq_lem_8 q m) ≤ m * norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 := by
      unfold CoreArithmeticLawsNs4.primeDef_110 CoreArithmeticLawsNs4.submodule_eq_lem_8
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054]
      refine ((A.pl q).abs_eq_zero_lem_218 _ _).1.trans_eq ?_
      rw [← CoreArithmeticNs178.core_arithmetic_eq_lem_8996, dist_comm, CoreArithmeticNs3666.convex_measure_le_lem_3588, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884,
        NNReal.coe_natCast]
    calc Real.log (q : ℕ) * dist (R.primeDef_110 q m ω) (R.submodule_eq_lem_8 q m)
        ≤ m * Real.log (q : ℕ) * norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 := by
          rw [mul_comm (m : ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd diff_on_diff_exists_lem_8.le
      _ ≤ K.coreArithmeticDef_2540 * ((K.Q : ℝ) ^ 13 * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) :=
          mul_le_mul h_log_le_hyp_706 ht (convex_measure_eq_zero_lem_728 _) hL.le
      _ = K.J * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + K.mvpolyPolyFinrankDef 11 * K.J := by rw [mul_add, h_eq_hyp_3380, ← h_coeff_eq_hyp_4]; ring
      _ ≤ K.J * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + K.mvpolyPolyFinrankDef 10) := by linarith
  ·
    intro v
    have core_arithmetic_eq_lem_15176 := convex_measure_eq_zero_lem_728 v.matrix_linear_eq_lem_3254
    unfold CoreArithmeticLawsNs4.primeDef_110 CoreArithmeticLawsNs4.submodule_eq_lem_8
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054]
    have g1 := CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.convex_measure_eq_lem_4730 A q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_5064, NNReal.coe_natCast] at g1
    have g2 := CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.primeDef_90 A d q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0)
        R.val_fld_2600.1.1
      (R.prop_fld ω).1.1 R.val_fld_2600.1.2.1 (R.prop_fld ω).1.2.1 (h.core_arithmetic_le_lem_418 24)
    push_cast at g2
    have hcol : A.suppSumDef q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1 / (K.Q : ℝ) ^ 30) ^ 2 := by
      refine hc.trans (h.trace.2.trans_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd : 2 * CoreArithmeticNs2618.primeDef_90 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 / (K.Q : ℝ) ^ 12) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m : ℝ) * norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 ^ 2 / (2 * (K.Q : ℝ) ^ 24))) (Nat.cast_nonneg (α := ℝ) m)
      have e : 2 * ((m : ℝ) * ((1 / (K.Q : ℝ) ^ 30) ^ 2 +
          m * norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 ^ 2 / (2 * (K.Q : ℝ) ^ 24))) =
          2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 / (K.Q : ℝ) ^ 12) ^ 2 := by
        field_simp
      linarith
    have h_le_hyp_6660 := convex_measure_eq_zero_lem_728 (R.Θ ω).matrix_linear_eq_lem_3254
    have hsq := core_arithmetic_le_lem_5268 (by positivity) (by positivity) hm1 hcd
    have hb : 2 * (1 / (K.Q : ℝ) ^ 30) + norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 / (K.Q : ℝ) ^ 12 ≤
        3 * ((K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) := by
      have h_le_hyp_10858 : 1 / (K.Q : ℝ) ^ 30 ≤ 1 := (div_le_one (h.core_arithmetic_le_lem_914 30)).2 (h.core_arithmetic_le_lem_3050 30)
      have h12 : norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 / (K.Q : ℝ) ^ 12 ≤ 2 * ((K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) := by
        rw [div_le_iff₀ (h.core_arithmetic_le_lem_914 12)]
        have := mul_le_mul_of_nonneg_left ha (h.core_arithmetic_le_lem_914 13).le
        have := mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_2596 (show 2 ≤ 14 by norm_num))
          (show 0 ≤ K.coreArithmeticDef_152 by linarith)
        linarith
      linarith [hQl two_pos]
    have h_step_hyp_10702 :
        Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * √(2 * CoreArithmeticNs2618.primeDef_90 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0)
            • R.y₀))) ≤
          3 * (norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (K.mvpolyPolyFinrankDef 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg diff_on_diff_exists_lem_8.le core_arithmetic_eq_lem_15176)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul h_log_le_hyp_706 hb (by positivity) hL.le) core_arithmetic_eq_lem_15176
      rw [← h_eq_hyp_3380]
      linarith
    have hip := CoreArithmeticNs3666.convex_measure_le_lem_66 v.matrix_linear_eq_lem_3254 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.matrix_linear_eq_lem_3254) (R.Θ ω).matrix_linear_eq_lem_3254
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064, NNReal.coe_natCast, dist_comm] at hip
    have h_eq_hyp_2408 := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul h_log_le_hyp_706 (mul_le_mul_of_nonneg_left hδ core_arithmetic_eq_lem_15176) (mul_nonneg core_arithmetic_eq_lem_15176 dist_nonneg)
      hL.le).trans_eq (show _ = norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (K.mvpolyPolyFinrankDef 11 * K.J) by rw [← h_eq_hyp_3380]; ring)
    have hN : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 := by
      have e : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
        h.core_arithmetic_eq_lem_23080 _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.core_arithmetic_le_lem_914 13).le
      have h₂ := mul_le_mul_of_nonneg_left h_log_le_hyp_706 (h.core_arithmetic_le_lem_914 13).le
      rw [mul_sub] at h₁
      rw [abs_le]; constructor <;> linarith
    have hε : K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.coreArithmeticDef_152) ≤ K.mvpolyPolyFinrankDef 11 * K.J := by
      calc _ = K.mvpolyPolyFinrankDef 46 * K.J := by rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_1796]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_1632 (by norm_num)) matrix_eq_zero_lem_168.le
    have h_eq_hyp_7716 : -(norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (K.mvpolyPolyFinrankDef 11 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * tensorLiouvilleDef_126 v.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J / (K.Q : ℝ) ^ 47 * (norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (K.Q * K.coreArithmeticDef_152)) :=
            mul_le_mul hN ((CoreArithmeticNs3666.abs_le_lem_606 _ _).trans (mul_le_mul_of_nonneg_left ha core_arithmetic_eq_lem_15176))
              (abs_nonneg _) (by positivity)
        _ = norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.coreArithmeticDef_152)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε core_arithmetic_eq_lem_15176
    have h_eq_hyp_4850 := mul_le_mul_of_nonneg_left artin_galois_ne_zero_lem_828 (mul_nonneg core_arithmetic_eq_lem_15176 matrix_eq_zero_lem_168.le)
    have matrix_linear_exists_lem_712 := mul_le_mul_of_nonneg_left g1 diff_on_diff_exists_lem_8.le
    have h_eq_hyp_5722 := mul_nonneg core_arithmetic_eq_lem_15176 (mul_pos h_eq_hyp_42 matrix_eq_zero_lem_168).le
    push_cast at h_eq_hyp_2408 hdist
    linarith

end CoreArithmeticNs1506

end ExplicitBounds.CoreArithmeticNs3364
