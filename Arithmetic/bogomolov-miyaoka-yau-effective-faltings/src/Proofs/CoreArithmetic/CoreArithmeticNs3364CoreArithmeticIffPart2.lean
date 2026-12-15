import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ}

theorem core_arithmetic_iff_lem_1058 (U : A.M.Sub Unit) : ConvexMeasureNs2026.ConvexMeasureNs836 (FilteredRingGrading.propIndicator U : A.M.F) 1 := by
  refine ⟨fun a => ?_, FilteredRingGrading.convex_measure_le_lem_3596 U (by norm_num), FilteredRingGrading.convex_measure_eq_lem_5914 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [FilteredRingGrading.convex_measure_le_lem_1502, h₀, h₁]

theorem core_arithmetic_eq_lem_11644 (N : ℕ) (y : A.M.F) : d.D ((N : ℝ≥0) • y) = N * d.D y := by
  have e := d.convex_measure_eq_lem_1554 (N : ℝ≥0) 0 y
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at e
  rw [e, NNReal.coe_natCast]

theorem core_arithmetic_le_lem_3930 {y : A.M.F} {R : ℕ} (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (l : ℤ) :
    -d.deg (y.step l) ≤ d.D y := by
  have sum := d.sum_mem_lem_882 (MatrixLinearNs110.ConvexMeasureNs.triv A) polynomial_rings_eq_lem_7266 hy
  simp only [d.convex_measure_eq_zero_lem_158, d.convex_measure_eq_lem_5944] at sum
  rw [sum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (f := fun i : ℤ => -d.deg (y.step i))
      (fun i _ => neg_nonneg.2 (d.nonpos _ (polynomial_rings_eq_lem_7266.2 _))) hl
  · have zero : -d.deg (y.step l) = 0 := by
      rcases le_or_gt l (-(R : ℤ)) with hle | hgt
      · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
        rw [hy.2.1] at mono
        rw [top_le_iff.1 mono, d.matrix_log_prime_eq_zero_lem, neg_zero]
      · have hR : (R : ℤ) + 1 ≤ l := by
          by_contra hc
          exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
        have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
        rw [hy.2.2] at mono
        rw [le_bot_iff.1 mono, d.matrix_linear_eq_zero_lem_1686, neg_zero]
    rw [zero]
    exact Finset.sum_nonneg fun i _ => neg_nonneg.2 (d.nonpos _ (polynomial_rings_eq_lem_7266.2 _))

theorem convex_measure_le_lem_4284 {C : ℝ} (hC : d.IsLogLePred24 C) {y z : A.M.F} {R : ℕ} (hR : 1 ≤ R) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z)
    (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  have h := d.log_le_lem_1104 (MatrixLinearNs110.ConvexMeasureNs.triv A) hC one_pos (by exact_mod_cast hR) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 (convex_measure_iff_lem_166.2 hy)
    (convex_measure_iff_lem_166.2 hz)
  simpa only [d.convex_measure_eq_zero_lem_158] using h

namespace CoreArithmeticNs104.CoreArithmeticNs1444
variable {K : CoreArithmeticNs104 d n} (h : K.CoreArithmeticNs1444)
include h

theorem log_abs_le_lem_158 : K.S.c₀ * K.S.CombinatoricsGraphNs470 * Real.log (2 * K.S.CombinatoricsGraphNs470 / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.S.c₀ := K.S.hA.nonneg
  have ArtinGaloisNs1956 : (1 : ℝ) ≤ K.S.CombinatoricsGraphNs470 := by exact_mod_cast K.S.one_le
  have matrixLinearDef_900 : Real.log (2 * K.S.CombinatoricsGraphNs470 / 1) ≤ 2 * K.S.CombinatoricsGraphNs470 := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_hyp_23450 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self h.core_arithmetic_le_lem_4924.le (h.convex_measure_le_lem_26 60)
  calc K.S.c₀ * K.S.CombinatoricsGraphNs470 * Real.log (2 * K.S.CombinatoricsGraphNs470 / 1) ≤ K.S.c₀ * K.S.CombinatoricsGraphNs470 * (2 * K.S.CombinatoricsGraphNs470) :=
        mul_le_mul_of_nonneg_left matrixLinearDef_900 (mul_nonneg c0 (Nat.cast_nonneg _))
    _ = 2 * K.S.c₀ * (K.S.CombinatoricsGraphNs470 : ℝ) ^ 2 := by ring
    _ ≤ K.D₀ := h.coreArithmeticDef_2634.trans (h_step_hyp_23450.trans h.low.2.2.1)

theorem core_arithmetic_le_lem_1206 {y : A.M.F} {c : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y (c * K.ρ)) (hc : c ≤ K.Q ^ 60) : ConvexMeasureNs2026.ConvexMeasureNs836 y K.S.CombinatoricsGraphNs470 :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

theorem core_arithmetic_le_lem_752 {c : ℕ} (hc : c ≤ K.Q ^ 60) : (c : ℝ) * K.D₀ ≤ K.S.AbelianHeightsNs490 := by
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 60 := by exact_mod_cast hc
  have h_step_hyp_18308 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.convex_measure_le_lem_3906
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.core_arithmetic_le_lem_4090.le
    _ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.core_arithmetic_le_lem_4584 60).le h_step_hyp_18308) h.core_arithmetic_le_lem_4090.le
    _ ≤ K.S.AbelianHeightsNs490 := h.low.2.1

theorem core_arithmetic_eq_lem_16182 : CoreArithmeticStruct174 K := by
  have CoreArithmeticNs646 := h.core_arithmetic_le_lem_4090
  have IsCoreArithmeticExistsPred468 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have h_step_hyp_18308 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.convex_measure_le_lem_3906
  refine ⟨?low, ?mid, ?h_step_hyp_47902, ?mono, ?mv, ?box, ?smul, ?card_eq_lem_318, ?step, ?ind, ?zero⟩
  case low =>
    intro c y hy hc
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    exact ⟨polynomial_rings_eq_lem_7266, h.core_arithmetic_le_lem_1206 hI hc, hD.trans (h.core_arithmetic_le_lem_752 hc)⟩
  case mid =>
    intro c y hy hc
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨polynomial_rings_eq_lem_7266, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' CoreArithmeticNs646.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.core_arithmetic_le_lem_4584 10).le h_step_hyp_18308) CoreArithmeticNs646.le
  case h_step_hyp_47902 =>
    intro y hy
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    have q : K.Q ^ 10 ≤ K.Q ^ 60 := Nat.pow_le_pow_right (by have := h.prop_fld_278; omega) (by norm_num)
    refine ⟨polynomial_rings_eq_lem_7266, h.core_arithmetic_le_lem_1206 hI q, hD.trans ?_⟩
    calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_48 (by norm_num)) IsCoreArithmeticExistsPred468) CoreArithmeticNs646.le
      _ ≤ K.S.AbelianHeightsNs490 := h.low.2.1
  case mono =>
    intro c c' y hy hcc
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    exact ⟨polynomial_rings_eq_lem_7266, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) CoreArithmeticNs646.le)⟩
  case mv =>
    intro g y polynomial_rings_eq_lem_7266
    have hD : d.D (g • y) = d.D y := d.convex_measure_eq_lem_2552 g polynomial_rings_eq_lem_7266
    refine ⟨hD, ConvexMeasureNs118.combinatorics_graph_eq_lem_1390 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, h_step_hyp_13630⟩ := hy
      exact ⟨polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hI g, hD ▸ h_step_hyp_13630⟩
    · obtain ⟨hI, h_step_hyp_13630⟩ := hy
      exact ⟨CoreArithmeticNs1618.convex_measure_le_lem_210 hI g, hD ▸ h_step_hyp_13630⟩
    · obtain ⟨-, hI, h_step_hyp_13630⟩ := hy
      exact ⟨polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hI g, hD ▸ h_step_hyp_13630⟩
  case box =>
    intro c c' y y' hy hy' hcc
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    obtain ⟨h_eq_hyp_1952, hI', hD'⟩ := hy'
    have hc : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right _ _) hcc
    have hc' : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left _ _) hcc
    have hB := convex_measure_le_lem_4284 K.S.hA.box K.S.one_le polynomial_rings_eq_lem_7266 h_eq_hyp_1952 (h.core_arithmetic_le_lem_1206 hI hc) (h.core_arithmetic_le_lem_1206 hI' hc')
    refine ⟨polynomial_rings_eq_lem_7266.box h_eq_hyp_1952, (hI.box hI').mono (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    have coreArithmeticDef_2634 := h.log_abs_le_lem_158
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    refine ⟨polynomial_rings_eq_lem_7266.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [core_arithmetic_eq_lem_11644, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case card_eq_lem_318 =>
    intro y polynomial_rings_eq_lem_7266 hy
    obtain ⟨hI, hD⟩ := hy
    refine ⟨polynomial_rings_eq_lem_7266.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, core_arithmetic_eq_lem_11644]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2
  case step =>
    intro c y l hy
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    exact ⟨polynomial_rings_eq_lem_7266.2 l, (core_arithmetic_le_lem_3930 polynomial_rings_eq_lem_7266 hI l).trans hD⟩
  case ind =>
    intro N T x hT IsPolyCoeffNatDegLePred6 hN hx
    obtain ⟨fx, h_eq_hyp_9140, h_coeff_ne_zero_hyp_14⟩ := hx
    have matrixLinearDef_580 : A.ConvexMeasureReductionNs2 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) := (MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator hT).smul _
    have h_step_hyp_37866 : ConvexMeasureNs2026.ConvexMeasureNs836 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T : A.M.F) (N * 1) := (core_arithmetic_iff_lem_1058 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_le_hyp_1460 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.core_arithmetic_le_lem_4584 9).le CoreArithmeticNs646.le
    have h_step_hyp_36800 : d.D ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [core_arithmetic_eq_lem_11644, d.convex_measure_eq_lem_822]
      calc (N : ℝ) * -d.deg T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_left IsPolyCoeffNatDegLePred6 (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_le_hyp_1460
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_le_hyp_12198 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_48 (by norm_num)) IsCoreArithmeticExistsPred468) CoreArithmeticNs646.le
    have h_le_hyp_9270 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (h.core_arithmetic_le_lem_4868 (i := 0) (j := 10) (by norm_num))
    have h_le_hyp_11670 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨⟨matrixLinearDef_580, h_step_hyp_37866.mono (by rw [mul_one]; exact hN.trans h_le_hyp_11670), h_step_hyp_36800.trans h_le_hyp_12198⟩, ?_⟩
    have hq : (1 : ℕ) ≤ K.Q ^ 60 := h.core_arithmetic_le_lem_702 60
    have h_le_hyp_14250 : K.ρ ≤ K.S.CombinatoricsGraphNs470 := le_trans (Nat.le_mul_of_pos_left _ hq) h.low.1
    have hB := convex_measure_le_lem_4284 K.S.hA.box K.S.one_le fx matrixLinearDef_580 (h_eq_hyp_9140.mono (by rw [one_mul]; exact h_le_hyp_14250))
      (h_step_hyp_37866.mono (by rw [mul_one]; exact hN.trans h_le_hyp_14250))
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_le_hyp_9270
    refine ⟨fx.box matrixLinearDef_580, (h_eq_hyp_9140.box h_step_hyp_37866).mono (by omega), ?_⟩
    have coreArithmeticDef_2634 := h.log_abs_le_lem_158
    have PolynomialRingsNs244 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left CoreArithmeticNs646.le (one_le_mul_of_one_le_of_one_le (h.convex_measure_le_lem_26 9) h_step_hyp_18308)
    have h_step_hyp_52376 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.witt_subspace_le_of_submodule_lem_4 (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e IsCoreArithmeticExistsPred468) CoreArithmeticNs646.le
    rw [Nat.cast_one, one_mul] at h_coeff_ne_zero_hyp_14
    linarith
  case zero =>
    refine ⟨MatrixLinearNs110.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, by rw [zero_mul]; exact ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20, ?_⟩
    rw [d.witt_subspace_eq_lem_1384, Nat.cast_zero, zero_mul]

end CoreArithmeticNs104.CoreArithmeticNs1444

theorem core_arithmetic_eq_lem_6156 : CoreArithmeticNs1654 := by
  intro A d n K h
  exact h.core_arithmetic_eq_lem_16182

theorem core_arithmetic_eq_lem_17508 : IsCoreArithmeticEqPred2862 := fun _ => core_arithmetic_eq_lem_6156

end Arithmetic2.E.CoreArithmeticNs3364
