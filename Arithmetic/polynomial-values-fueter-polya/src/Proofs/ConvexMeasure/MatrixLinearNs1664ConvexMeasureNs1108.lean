module

public import Proofs.ConvexMeasure.MatrixLinearNs1664ConvexMeasureNs1442
public import Proofs.ConvexMeasure.MatrixLinearNs1664ConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X G L P R T T' W : ConvexMeasureNs34 a} {η : CurveReduction p M}

structure ConvexMeasureNs1108 (L G : ConvexMeasureNs34 a) (η : CurveReduction p M) : Prop where
  fin : η.ConvexMeasureNs310
  finrank_abs_zmod_eq_lem : norm_integral_eq_of_measurable_lem η ^ 2 = convex_measure_eq_lem_828 G G / 2
  fib : ∀ s, η.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s) = G.convex_measure_eq_lem_6218 s
  deg : ∀ Z, ConvexMeasureNs92 Z L → deg_ne_lem Z η = (p - 1) * convex_measure_eq_lem_828 L G / 2 - (p + 1) * IsZmodLePred2 Z L G

theorem ConvexMeasureNs1442.convex_measure_eq_lem_3096 (h : ConvexMeasureNs1442 L G η) : ConvexMeasureNs1108 L G η := ⟨h.fin, h.finrank_abs_zmod_eq_lem, h.convex_measure_eq_lem_120, fun _ => h.convex_measure_eq_lem_3452⟩

theorem ConvexMeasureNs1108.smul (h : ConvexMeasureNs1108 L G η) (t : ℝ≥0) : ConvexMeasureNs1108 L (t • G) (t • η) where
  fin := h.fin.smul t
  finrank_abs_zmod_eq_lem := by rw [convex_measure_eq_lem_6884, mul_pow, h.finrank_abs_zmod_eq_lem, convex_measure_eq_lem_4916]; ring
  fib s := by rw [ConvexMeasureNs1422.convex_measure_le_lem_1786, h.fib, convex_measure_eq_lem_6080]
  deg Z IsConvexMeasureExistsPred82 := by
    have h₁ : MatrixLinearNs1664.deg_ne_lem Z (t • η) = t * MatrixLinearNs1664.deg_ne_lem Z η := ConvexMeasureNs1422.sum_mem_lem_910 _ _ _ _
    rw [h₁, h.deg Z IsConvexMeasureExistsPred82, convex_measure_eq_lem_5060, convex_measure_le_lem_1342]
    ring

theorem convex_measure_ne_zero_lem_152 (hL : L.ConvexMeasureNs1760) {c : ℝ≥0} (hG : Le G (c • L)) : ∃ η : CurveReduction p M, ConvexMeasureNs1108 L G η := by
  have hc : c + 1 ≠ 0 := by positivity
  have h₁ : Le G ((c + 1) • L) :=
    hG.trans (convex_measure_eq_lem_1682 L le_self_add) (convex_measure_eq_lem_284 (convex_measure_eq_zero_lem_752 hG) _)
  have h₂ := h₁.smul (c + 1)⁻¹
  rw [convex_measure_ne_zero_lem_2 hc] at h₂
  obtain ⟨B, hB⟩ := h₂
  obtain ⟨w, hw, -⟩ := convex_measure_lt_lem_242 hL
  exact ⟨_, by simpa only [convex_measure_ne_zero_lem hc] using (convex_measure_eq_lem_2850 hw hB OnePoint.infty).convex_measure_eq_lem_3096.smul (c + 1)⟩

variable [IsAlgClosed K] (hM : M.mass_2 = 1)
include hM

theorem convex_measure_le_lem_1626 (hR : R.ConvexMeasureNs1760) (hP : P.ConvexMeasureNs1760) (hPR : ConvexMeasureNs92 P R) {c : ℝ≥0} (hG : Le G (c • R)) :
    (p - 1) * convex_measure_eq_lem_828 R G / 2 ≤ IsZmodLePred2 ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := convex_measure_ne_zero_lem_152 hR hG
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  have h₁ := convex_measure_le_lem_1108 ((2 / ((p : ℝ≥0) + 1)) • P) hη.fin
  rw [convex_measure_iff_lem_82.1 ((convex_measure_eq_lem_3802 _).trans (hP.convex_measure_eq_zero_lem_560 hM)), convex_measure_eq_zero_lem_128, hη.deg _ (convex_measure_eq_lem_7078 hPR _)] at h₁
  have h₂ := convex_measure_eq_lem_6386 ((p : ℝ≥0) + 1) ((2 / ((p : ℝ≥0) + 1)) • P) R G
  rw [ConvexMeasureNs34.convex_measure_eq_lem_70, mul_div_cancel₀ _ hk] at h₂
  rw [h₂]
  push_cast
  linarith

omit [IsAlgClosed K] hM in
theorem convex_measure_le_lem_1664 (hR : R.ConvexMeasureNs1760) (h : ConvexMeasureNs92 X R) : X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * IsZmodLePred2 X R R +
    2 * ((p + 1) * dist (X.convex_measure_eq_lem_6218 OnePoint.infty) (R.convex_measure_eq_lem_6218 OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := convex_measure_lt_lem_242 hR
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have IsPolyCoeffNatDegLePred6 : ∀ Z : ConvexMeasureNs34 a, deg_ne_lem Z (polynomial_rings_mem_of_has_deriv_deriv_lem R) = (p - 1) * deg_ne_lem Z w := fun Z => by
    have h₁ : deg_ne_lem Z (((p : ℝ≥0) - 1) • w) = ((p : ℝ≥0) - 1 : ℝ≥0) * deg_ne_lem Z w := ConvexMeasureNs1422.sum_mem_lem_910 _ _ _ _
    rw [← hw', h₁, NNReal.coe_sub hp]
    simp
  have h₁ := linearRecurrenceDef_4 h
  rw [IsPolyCoeffNatDegLePred6, IsPolyCoeffNatDegLePred6, hw.convex_measure_eq_lem_3452 h, hw.convex_measure_eq_lem_3452 R.matrix_linear_eq_lem_12230, convex_measure_eq_lem_5312 (Le.core_arithmetic_eq_lem_114 R) R.matrix_linear_eq_lem_12230 R.matrix_linear_eq_lem_12230] at h₁
  linarith

section CoreArithmeticNs2976
variable (hc : ConvexMeasureNs92 T T') (hW : ConvexMeasureNs1172 (((p : ℝ≥0) + 1) • G) T' W) (hW' : ConvexMeasureNs1172 ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem convex_measure_ne_zero_lem_216 : ConvexMeasureNs92 G T ∧ ConvexMeasureNs92 G T' := by
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  exact ⟨convex_measure_eq_lem_3960 hk (hW.symm.convex_measure_eq_lem_5748 hc.symm (convex_measure_eq_lem_1020 hW')), convex_measure_eq_lem_3960 hk hW.1⟩

omit hc in
theorem convex_measure_eq_lem_4452 {Z : ConvexMeasureNs34 a} (hG : ConvexMeasureNs92 G Z) (hL : ConvexMeasureNs92 L Z) (hT : ConvexMeasureNs92 T Z) (hT' : ConvexMeasureNs92 T' Z) :
    (p + 1) * convex_measure_eq_lem_828 G Z + convex_measure_eq_lem_828 T' Z = 2 * convex_measure_eq_lem_828 L Z + convex_measure_eq_lem_828 T Z := by
  have h₁ := hW.convex_measure_eq_lem_828 (convex_measure_eq_lem_7078 hG _) hT'
  have h₂ := hW'.convex_measure_eq_lem_828 (convex_measure_eq_lem_7078 hL _) hT
  rw [convex_measure_eq_lem_2292] at h₁ h₂
  push_cast at h₁ h₂
  linarith
end CoreArithmeticNs2976

theorem convex_measure_eq_lem_6932 (hL : L.ConvexMeasureNs1760) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0} (hT : Le T (c • L))
    (hT' : Le T' (c • L)) (hc : ConvexMeasureNs92 T T') (h0 : convex_measure_eq_lem_828 T T' = 0) (hW : ConvexMeasureNs1172 (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : ConvexMeasureNs1172 ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (linear_recurrence_le_lem p s) = T.convex_measure_eq_lem_6218 s ⊞₂ T'.convex_measure_eq_lem_6218 s := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨h_step_hyp_14776, h_step_hyp_18732⟩ := convex_measure_ne_zero_lem_216 hc hW hW'
  have h_eq_hyp_9156 := h₁.convex_measure_eq_lem_100
  have h_ne_zero_hyp_832 := (convex_measure_eq_zero_lem_752 hT).symm
  have h_eq_hyp_3460 := (convex_measure_eq_zero_lem_752 hT').symm
  have h_le_hyp_10430 := convex_measure_eq_lem_4452 hW hW' G.matrix_linear_eq_lem_12230 h_eq_hyp_9156.symm h_step_hyp_14776.symm h_step_hyp_18732.symm
  have eL := convex_measure_eq_lem_4452 hW hW' h_eq_hyp_9156 L.matrix_linear_eq_lem_12230 h_ne_zero_hyp_832.symm h_eq_hyp_3460.symm
  have eT := convex_measure_eq_lem_4452 hW hW' h_step_hyp_14776 h_ne_zero_hyp_832 T.matrix_linear_eq_lem_12230 hc.symm
  have h_eq_hyp_9426 := convex_measure_eq_lem_4452 hW hW' h_step_hyp_18732 h_eq_hyp_3460 hc T'.matrix_linear_eq_lem_12230
  rw [convex_measure_eq_lem_6982 T' T, h0] at eT
  rw [h0] at h_eq_hyp_9426
  obtain ⟨ξ, hξ⟩ := convex_measure_ne_zero_lem_152 hL hT
  have h_step_hyp_11046 : deg_ne_lem G ξ = convex_measure_eq_lem_828 T T / 2 := by
    rw [hξ.deg G h_eq_hyp_9156, convex_measure_eq_lem_2722, convex_measure_eq_lem_5312 h₁ h_step_hyp_14776 h_ne_zero_hyp_832]
    linarith
  have hL' : ((p : ℝ≥0)⁻¹ • L).ConvexMeasureNs1760 := by simpa only [zpow_neg_one] using hL.convex_measure_ne_zero_lem_150 hM (-1)
  have h₂' : Le ((p : ℝ≥0)⁻¹ • L) G := by simpa only [convex_measure_ne_zero_lem_2 hp] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨val_fld_48, h_step_hyp_30254⟩ := convex_measure_ne_zero_lem_152 (G := T') (c := c * p) hL' (by rwa [← ConvexMeasureNs34.convex_measure_eq_lem_70, convex_measure_ne_zero_lem hp])
  have h_step_hyp_3100 : deg_ne_lem G val_fld_48 = convex_measure_eq_lem_828 T' T' / 2 := by
    rw [h_step_hyp_30254.deg G h₂'.convex_measure_eq_lem_100.symm, convex_measure_eq_lem_5312 h₂' (convex_measure_eq_lem_7078 h_eq_hyp_3460 _) h_step_hyp_18732, convex_measure_eq_lem_2292]
    have : convex_measure_eq_lem_828 T' T' = 2 * convex_measure_eq_lem_828 L T' - (p + 1) * convex_measure_eq_lem_828 G T' := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem G ξ + deg_ne_lem G val_fld_48 ≤ deg_ne_lem G (ξ ⊞₂ val_fld_48) := ConvexMeasureNs1422.convex_measure_le_lem_2942 _ _ hξ.fin h_step_hyp_30254.fin
  have hip : tensorLiouvilleDef_126 ξ val_fld_48 ≤ 0 := by
    simpa only [hξ.fib, h_step_hyp_30254.fib, convex_measure_ne_lem_34 hc, h0, zero_div] using ConvexMeasureNs1422.convex_measure_le_lem_186 ξ val_fld_48 (linear_recurrence_le_lem p s)
  have h_step_hyp_16176 := convex_measure_le_lem_3988 ξ val_fld_48
  rw [hξ.finrank_abs_zmod_eq_lem, h_step_hyp_30254.finrank_abs_zmod_eq_lem] at h_step_hyp_16176
  have hS : G.S ^ 2 ≤ convex_measure_eq_lem_828 T T / 2 + convex_measure_eq_lem_828 T' T' / 2 := by
    have h₃ : G.S ^ 2 ≤ abelian_heights_eq_lem_3072 G L ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_lem_3124 hM G hL) 2
    rw [convex_measure_eq_lem_4760 h_eq_hyp_9156, ← convex_measure_le_lem_4158, ← convex_measure_le_lem_4158] at h₃
    rw [convex_measure_eq_lem_6982 T' G, convex_measure_eq_lem_6982 L G, convex_measure_eq_lem_6982 T G] at h_le_hyp_10430
    rw [convex_measure_eq_lem_6982 T' L, convex_measure_eq_lem_6982 T L] at eL
    nlinarith
  have hh : ξ ⊞₂ val_fld_48 = polynomial_rings_mem_of_has_deriv_deriv_lem G := (convex_measure_le_lem_2516 G).abs_le_lem_12 (hξ.fin.box h_step_hyp_30254.fin) (by
    change _ ≤ 2 * deg_ne_lem G (ξ ⊞₂ val_fld_48) - _
    rw [convex_measure_eq_lem_3802]
    linarith)
  have h_le_hyp_13670 : 0 ≤ tensorLiouvilleDef_126 ξ val_fld_48 := by
    rw [hh, convex_measure_le_lem_1640] at IsPolyCoeffNatDegLePred6
    rw [hh, convex_measure_eq_lem_3802] at h_step_hyp_16176
    linarith
  rw [← convex_measure_eq_lem_3164, ← hh, ConvexMeasureNs1422.convex_measure_eq_lem_4980, hξ.fib, h_step_hyp_30254.fib]
  rwa [hξ.fib, h_step_hyp_30254.fib, convex_measure_ne_lem_34 hc, h0, zero_div]

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
