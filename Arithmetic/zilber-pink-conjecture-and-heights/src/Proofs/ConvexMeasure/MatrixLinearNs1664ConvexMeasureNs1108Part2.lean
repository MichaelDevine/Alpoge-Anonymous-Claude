module

public import Proofs.ConvexMeasure.MatrixLinearNs1664ConvexMeasureNs1442Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1664ConvexMeasureEqPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X G L P R T T' W : ConvexMeasureNs34 a} {η : CurveReduction p M}

structure ConvexMeasureNs1108 (L G : ConvexMeasureNs34 a) (η : CurveReduction p M) : Prop where
  fin : η.ConvexMeasureNs310
  finrank_abs_zmod_eq_lem : norm_integral_eq_of_measurable_lem η ^ 2 = convex_measure_eq_lem_828 G G / 2
  fib : ∀ s, η.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s) = G.convex_measure_eq_lem_6218 s
  deg : ∀ Z, ConvexMeasureNs92 Z L → deg_ne_lem Z η = (p - 1) * convex_measure_eq_lem_828 L G / 2 - (p + 1) * IsZmodLePred2 Z L G

theorem ConvexMeasureNs1442.convex_measure_eq_lem_3096 (h : ConvexMeasureNs1442 L G η) : ConvexMeasureNs1108 L G η :=
  ⟨h.fin, h.finrank_abs_zmod_eq_lem, h.convex_measure_eq_lem_120, fun _ IsConvexMeasureExistsPred82 => h.convex_measure_eq_lem_3452 IsConvexMeasureExistsPred82⟩

theorem ConvexMeasureNs1108.smul (h : ConvexMeasureNs1108 L G η) (t : ℝ≥0) : ConvexMeasureNs1108 L (t • G) (t • η) where
  fin := h.fin.smul t
  finrank_abs_zmod_eq_lem := by rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_4916, mul_pow, h.finrank_abs_zmod_eq_lem]; ring
  fib s := by rw [ConvexMeasureNs1422.convex_measure_le_lem_1786, h.fib, convex_measure_eq_lem_6080]
  deg Z IsConvexMeasureExistsPred82 := by
    rw [show MatrixLinearNs1664.deg_ne_lem Z (t • η) = t * MatrixLinearNs1664.deg_ne_lem Z η from ConvexMeasureNs1422.sum_mem_lem_910 _ _ _ _, h.deg Z IsConvexMeasureExistsPred82,
      convex_measure_eq_lem_5060, convex_measure_le_lem_1342]
    ring

theorem convex_measure_ne_zero_lem_152 (hL : L.ConvexMeasureNs1760) {c : ℝ≥0} (hG : Le G (c • L)) :
    ∃ η : CurveReduction p M, ConvexMeasureNs1108 L G η := by
  obtain ⟨w, hw, -⟩ := convex_measure_lt_lem_242 hL
  have hc : c + 1 ≠ 0 := by positivity
  obtain ⟨B, hB⟩ : Le ((c + 1)⁻¹ • G) L := by
    have := convex_measure_eq_lem_284 (convex_measure_eq_zero_lem_752 hG) (c + 1)
    simpa only [ConvexMeasureNs34.convex_measure_eq_lem_70, inv_mul_cancel₀ hc, ConvexMeasureNs34.convex_measure_eq_lem_98] using
      (hG.trans (convex_measure_eq_lem_1682 L (by simp : c ≤ c + 1)) this).smul (c + 1)⁻¹
  have := ((convex_measure_eq_lem_2850 hw hB OnePoint.infty).convex_measure_eq_lem_3096).smul (c + 1)
  exact ⟨_, by rwa [convex_measure_ne_zero_lem hc] at this⟩

variable [IsAlgClosed K] (hM : M.mass_2 = 1)
include hM

theorem convex_measure_le_lem_1626 (hR : R.ConvexMeasureNs1760) (hP : P.ConvexMeasureNs1760) (hPR : ConvexMeasureNs92 P R) {c : ℝ≥0}
    (hG : Le G (c • R)) :
    (p - 1) * convex_measure_eq_lem_828 R G / 2 ≤ IsZmodLePred2 ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := convex_measure_ne_zero_lem_152 hR hG
  set Q := (2 / ((p : ℝ≥0) + 1)) • P
  have hip := (abs_le.mp (abs_le_lem_606 η (polynomial_rings_mem_of_has_deriv_deriv_lem Q))).2
  rw [convex_measure_eq_lem_3802, hP.convex_measure_eq_zero_lem_560 hM, mul_zero] at hip
  have hQ : (2 : ℝ≥0) • P = ((p : ℝ≥0) + 1) • Q := by
    rw [ConvexMeasureNs34.convex_measure_eq_lem_70, mul_div_cancel₀ _ (by positivity)]
  rw [hQ, convex_measure_eq_lem_6386]
  push_cast
  linarith [hη.deg Q (convex_measure_eq_lem_7078 hPR _), convex_measure_le_lem_1108 Q hη.fin]

omit [IsAlgClosed K] hM in
theorem convex_measure_le_lem_1664 (hR : R.ConvexMeasureNs1760) (h : ConvexMeasureNs92 X R) :
    X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * IsZmodLePred2 X R R +
      2 * ((p + 1) * dist (X.convex_measure_eq_lem_6218 OnePoint.infty) (R.convex_measure_eq_lem_6218 OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, h_mem_hyp_2010⟩ := convex_measure_lt_lem_242 hR
  have hd : ∀ Z : ConvexMeasureNs34 a, MatrixLinearNs1664.deg_ne_lem Z (polynomial_rings_mem_of_has_deriv_deriv_lem R) = ((p : ℝ) - 1) * MatrixLinearNs1664.deg_ne_lem Z w := fun Z => by
    rw [← h_mem_hyp_2010, show MatrixLinearNs1664.deg_ne_lem Z (((p : ℝ≥0) - 1) • w) = _ from ConvexMeasureNs1422.sum_mem_lem_910 _ _ _ _]
    simp [NNReal.coe_sub (Nat.one_le_cast.2 (Fact.out : p.Prime).pos), MatrixLinearNs1664.deg_ne_lem]
  have h0 : IsZmodLePred2 R R R = 0 := by simpa [ConvexMeasureNs34.convex_measure_eq_lem_98] using abs_le_lem_418 R.matrix_linear_eq_lem_12230 1 1
  have he := linearRecurrenceDef_4 h
  rw [hd, hd, hw.convex_measure_eq_lem_3452 h, hw.convex_measure_eq_lem_3452 R.matrix_linear_eq_lem_12230, h0] at he
  linear_combination he

section CoreArithmeticNs2976
variable (hc : ConvexMeasureNs92 T T') (hW : ConvexMeasureNs1172 (((p : ℝ≥0) + 1) • G) T' W)
  (hW' : ConvexMeasureNs1172 ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem convex_measure_ne_zero_lem_216 : ConvexMeasureNs92 G T ∧ ConvexMeasureNs92 G T' := by
  have hp : ((p : ℝ≥0) + 1) ≠ 0 := by positivity
  exact ⟨convex_measure_eq_lem_3960 hp (hW.symm.convex_measure_eq_lem_5748 hc.symm (convex_measure_eq_lem_1020 hW')),
    convex_measure_eq_lem_3960 hp hW.1⟩

omit hc in
theorem convex_measure_eq_lem_4452 {Z : ConvexMeasureNs34 a} (hG : ConvexMeasureNs92 G Z) (hL : ConvexMeasureNs92 L Z) (hT : ConvexMeasureNs92 T Z)
    (hT' : ConvexMeasureNs92 T' Z) :
    (p + 1) * convex_measure_eq_lem_828 G Z + convex_measure_eq_lem_828 T' Z = 2 * convex_measure_eq_lem_828 L Z + convex_measure_eq_lem_828 T Z := by
  have h₁ := hW.convex_measure_eq_lem_828 (convex_measure_eq_lem_7078 hG _) hT'
  have h₂ := hW'.convex_measure_eq_lem_828 (convex_measure_eq_lem_7078 hL _) hT
  rw [convex_measure_eq_lem_2292] at h₁ h₂
  push_cast at h₁ h₂
  linarith

end CoreArithmeticNs2976

theorem convex_measure_eq_lem_6932 (hL : L.ConvexMeasureNs1760) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0}
    (hT : Le T (c • L)) (hT' : Le T' (c • L)) (hc : ConvexMeasureNs92 T T') (h0 : convex_measure_eq_lem_828 T T' = 0)
    (hW : ConvexMeasureNs1172 (((p : ℝ≥0) + 1) • G) T' W) (hW' : ConvexMeasureNs1172 ((2 : ℝ≥0) • L) T W) (s) :
    G.star 1 (linear_recurrence_le_lem p s) = T.convex_measure_eq_lem_6218 s ⊞₂ T'.convex_measure_eq_lem_6218 s := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨h_step_hyp_14776, h_step_hyp_18732⟩ := convex_measure_ne_zero_lem_216 hc hW hW'
  obtain ⟨h_eq_hyp_9156, h_mem_hyp_3310, h_step_hyp_15984⟩ :=
    And.intro h₁.convex_measure_eq_lem_100 (And.intro (convex_measure_eq_zero_lem_752 hT) (convex_measure_eq_zero_lem_752 hT'))
  have h_le_hyp_10430 := convex_measure_eq_lem_4452 hW hW' G.matrix_linear_eq_lem_12230 h_eq_hyp_9156.symm h_step_hyp_14776.symm h_step_hyp_18732.symm
  have eL := convex_measure_eq_lem_4452 hW hW' h_eq_hyp_9156 L.matrix_linear_eq_lem_12230 h_mem_hyp_3310 h_step_hyp_15984
  have eT := convex_measure_eq_lem_4452 hW hW' h_step_hyp_14776 h_mem_hyp_3310.symm T.matrix_linear_eq_lem_12230 hc.symm
  have h_eq_hyp_9426 := convex_measure_eq_lem_4452 hW hW' h_step_hyp_18732 h_step_hyp_15984.symm hc T'.matrix_linear_eq_lem_12230
  rw [convex_measure_eq_lem_6982 T' G, convex_measure_eq_lem_6982 L G, convex_measure_eq_lem_6982 T G] at h_le_hyp_10430
  rw [convex_measure_eq_lem_6982 T' L, convex_measure_eq_lem_6982 T L] at eL
  rw [convex_measure_eq_lem_6982 T' T, h0] at eT
  rw [h0] at h_eq_hyp_9426
  obtain ⟨ξ, hξ⟩ := convex_measure_ne_zero_lem_152 hL hT
  have h_step_hyp_11046 : MatrixLinearNs1664.deg_ne_lem G ξ = convex_measure_eq_lem_828 T T / 2 := by
    rw [hξ.deg G h_eq_hyp_9156, convex_measure_eq_lem_2722, convex_measure_eq_lem_5312 h₁ h_step_hyp_14776 h_mem_hyp_3310.symm]
    linear_combination eT / 2
  have hL' : Le ((p : ℝ≥0)⁻¹ • L) G := by
    simpa only [ConvexMeasureNs34.convex_measure_eq_lem_70, inv_mul_cancel₀ hp0, ConvexMeasureNs34.convex_measure_eq_lem_98] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨val_fld_48, h_step_hyp_30254⟩ := convex_measure_ne_zero_lem_152 (L := (p : ℝ≥0)⁻¹ • L)
    (by simpa [zpow_neg_one] using hL.convex_measure_ne_zero_lem_150 hM (-1)) (c := c * p)
    (by rwa [ConvexMeasureNs34.convex_measure_eq_lem_70, mul_assoc, mul_inv_cancel₀ hp0, mul_one])
  have iL : convex_measure_eq_lem_828 L T' = p * convex_measure_eq_lem_828 ((p : ℝ≥0)⁻¹ • L) T' := by
    rw [convex_measure_eq_lem_2292, ← mul_assoc]; push_cast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), one_mul]
  have h_step_hyp_3100 : MatrixLinearNs1664.deg_ne_lem G val_fld_48 = convex_measure_eq_lem_828 T' T' / 2 := by
    rw [h_step_hyp_30254.deg G hL'.convex_measure_eq_lem_100.symm, convex_measure_eq_lem_5312 hL' (convex_measure_eq_lem_7078 h_step_hyp_15984.symm _) h_step_hyp_18732]
    linear_combination -h_eq_hyp_9426 / 2 - iL
  have hf : tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) (val_fld_48.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) = 0 := by
    rw [hξ.fib, h_step_hyp_30254.fib, convex_measure_ne_lem_34 hc, h0, zero_div]
  have hS : norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem G) ^ 2 ≤ abelian_heights_eq_lem_3072 G L ^ 2 := by
    rw [convex_measure_eq_lem_3802]; exact pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_lem_3124 hM G hL) 2
  have hg := convex_measure_eq_lem_4760 h_eq_hyp_9156
  rw [← convex_measure_le_lem_4158, ← convex_measure_le_lem_4158] at hg
  have hg' : abelian_heights_eq_lem_3072 G L ^ 2 = convex_measure_eq_lem_828 T T / 2 + convex_measure_eq_lem_828 T' T' / 2 := by
    linear_combination hg + ((p + 1) * h_le_hyp_10430 - 2 * eL + eT - h_eq_hyp_9426) / 2
  have hn := convex_measure_le_lem_3988 ξ val_fld_48
  rw [hξ.finrank_abs_zmod_eq_lem, h_step_hyp_30254.finrank_abs_zmod_eq_lem] at hn
  have hD : MatrixLinearNs1664.deg_ne_lem G ξ + MatrixLinearNs1664.deg_ne_lem G val_fld_48 ≤ MatrixLinearNs1664.deg_ne_lem G (ξ ⊞₂ val_fld_48) :=
    ConvexMeasureNs1422.convex_measure_le_lem_2942 _ _ hξ.fin h_step_hyp_30254.fin
  have hi := ConvexMeasureNs1422.convex_measure_le_lem_186 ξ val_fld_48 (linear_recurrence_le_lem p s)
  have heq : ξ ⊞₂ val_fld_48 = polynomial_rings_mem_of_has_deriv_deriv_lem G := (convex_measure_le_lem_2516 G).abs_le_lem_12 (hξ.fin.box h_step_hyp_30254.fin) (by
    change norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem G) ^ 2 ≤ 2 * MatrixLinearNs1664.deg_ne_lem G (ξ ⊞₂ val_fld_48) - norm_integral_eq_of_measurable_lem (ξ ⊞₂ val_fld_48) ^ 2
    linarith)
  have hd := convex_measure_le_lem_1640 G
  rw [← convex_measure_eq_lem_3802, ← heq] at hd
  rw [← convex_measure_eq_lem_3164, ← heq, ConvexMeasureNs1422.convex_measure_eq_lem_4980 ξ val_fld_48 (linear_recurrence_le_lem p s) (by linarith), hξ.fib, h_step_hyp_30254.fib]

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
