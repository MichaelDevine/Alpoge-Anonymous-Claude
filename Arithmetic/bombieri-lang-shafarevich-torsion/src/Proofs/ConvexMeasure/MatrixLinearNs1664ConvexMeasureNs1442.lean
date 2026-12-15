module

public import Proofs.ConvexMeasure.MatrixLinearNs1664CardZmodEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {G B L Z : ConvexMeasureNs34 a} {w η : CurveReduction p M}

structure ConvexMeasureNs1442 (L G : ConvexMeasureNs34 a) (η : CurveReduction p M) : Prop where
  fin : η.ConvexMeasureNs310
  finrank_abs_zmod_eq_lem : norm_integral_eq_of_measurable_lem η ^ 2 = convex_measure_eq_lem_828 G G / 2
  full : ∀ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (G.convex_measure_eq_lem_6218 s) η = convex_measure_eq_lem_828 G G / 2
  con : ∀ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (L.convex_measure_eq_lem_6218 s) η = convex_measure_eq_lem_828 L G / 2
  dg : η.matrix_linear_le_lem_12 = convex_measure_eq_lem_828 L G

namespace ConvexMeasureNs1442

theorem matrixDef_10 (h : ConvexMeasureNs1442 L G η) {s t u} (hst : s ≠ t) (artin_galois_eq_lem_9628 : s ≠ u) (htu : t ≠ u) :
    Frame η (linear_recurrence_le_lem p s) (linear_recurrence_le_lem p t) (linear_recurrence_le_lem p u) (L.convex_measure_eq_lem_6218 s) (L.convex_measure_eq_lem_6218 t) (G.convex_measure_eq_lem_6218 u) where
  matrixLinearDef_184 := (linear_recurrence_le_lem p).injective.ne hst
  ac := (linear_recurrence_le_lem p).injective.ne artin_galois_eq_lem_9628
  complexAnalyticDef_134 := (linear_recurrence_le_lem p).injective.ne htu
  matrix_linear_eq_lem_3368 := L.matrix_linear_eq_lem_6532 hst
  fin := h.fin
  dg := by rw [h.con, h.con, h.dg, add_halves]
  full := by rw [convex_measure_eq_lem_1862, h.finrank_abs_zmod_eq_lem, h.full, two_mul]

theorem convex_measure_eq_lem_120 (h : ConvexMeasureNs1442 L G η) (s) : η.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s) = G.convex_measure_eq_lem_6218 s :=
  convex_measure_eq_lem_698 (by rw [convex_measure_eq_lem_1862, h.finrank_abs_zmod_eq_lem, h.full, two_mul])

theorem convex_measure_eq_lem_6368 (h : ConvexMeasureNs1442 L G η) (IsConvexMeasureExistsPred82 : ConvexMeasureNs92 Z L) (s) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (Z.convex_measure_eq_lem_6218 s) η = convex_measure_eq_lem_828 L G / 2 - IsZmodLePred2 Z L G := by
  obtain ⟨t, u, hst, artin_galois_eq_lem_9628, htu⟩ := convex_measure_exists_of_zmod_lem_4 s
  rw [(h.matrixDef_10 hst artin_galois_eq_lem_9628 htu).convex_measure_eq_lem_6368 (convex_measure_eq_lem_4784 IsConvexMeasureExistsPred82 hst), h.con, convex_measure_eq_lem_6432 Z L G hst artin_galois_eq_lem_9628 htu]
  ring

theorem convex_measure_eq_lem_3452 (h : ConvexMeasureNs1442 L G η) (IsConvexMeasureExistsPred82 : ConvexMeasureNs92 Z L) :
    deg_ne_lem Z η = (p - 1) * convex_measure_eq_lem_828 L G / 2 - (p + 1) * IsZmodLePred2 Z L G := by
  simp only [MatrixLinearNs1664.convex_measure_eq_lem_3452, h.convex_measure_eq_lem_6368 IsConvexMeasureExistsPred82, sum_mem_lem_1212, h.dg]
  ring
end ConvexMeasureNs1442

theorem convex_measure_eq_of_sum_zmod_lem {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n) (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have h₁ : ∀ s, x s = n := fun s => by
    obtain ⟨t, u, hst, artin_galois_eq_lem_9628, htu⟩ := convex_measure_exists_of_zmod_lem_4 s
    have h₂ : ∑ v ∈ {s, t, u}, (n - x v) ≤ ∑ v, (n - x v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hst, artin_galois_eq_lem_9628]), Finset.sum_pair htu, Finset.sum_sub_distrib, sum_mem_lem_1212] at h₂
    linarith [hD t u htu, hx s]
  obtain ⟨t, u, hst, -, -⟩ := convex_measure_exists_of_zmod_lem_4 (OnePoint.infty : OnePoint (ZMod p))
  have h₃ := hD _ _ hst
  simp only [h₁, sum_mem_lem_1212] at h h₃
  exact ⟨h₁, by linarith⟩

theorem convex_measure_lt_lem_242 (hL : L.ConvexMeasureNs1760) : ∃ w : CurveReduction p M, ConvexMeasureNs1442 L L w ∧ ((p : ℝ≥0) - 1) • w = polynomial_rings_mem_of_has_deriv_deriv_lem L := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hm : ((p : ℝ≥0) - 1) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hm' : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by rw [NNReal.coe_sub hp.le]; simp
  have hp' : (p : ℝ) - 1 ≠ 0 := by rw [← hm']; exact_mod_cast hm
  set w : CurveReduction p M := ((p : ℝ≥0) - 1)⁻¹ • polynomial_rings_mem_of_has_deriv_deriv_lem L with hw
  have hS : L.S = (p - 1) * norm_integral_eq_of_measurable_lem (L.convex_measure_eq_lem_6218 OnePoint.infty) := hL
  have hfin : w.ConvexMeasureNs310 := (convex_measure_le_lem_2516 L).fin.smul _
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem w ^ 2 = convex_measure_eq_lem_828 L L / 2 := by
    rw [hw, convex_measure_eq_lem_6884, convex_measure_eq_lem_3802, hS, NNReal.coe_inv, hm', inv_mul_cancel_left₀ hp', convex_measure_eq_lem_1862]
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem L w = (p - 1) * (convex_measure_eq_lem_828 L L / 2) := by
    have h₁ : deg_ne_lem L w = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * deg_ne_lem L (polynomial_rings_mem_of_has_deriv_deriv_lem L) := ConvexMeasureNs1422.sum_mem_lem_910 _ _ _ _
    rw [h₁, convex_measure_le_lem_1640, hS, mul_pow, convex_measure_eq_lem_1862, NNReal.coe_inv, hm']
    field_simp
  rw [convex_measure_eq_lem_3452] at IsPolyCoeffNatDegLePred6
  obtain ⟨h₁, h₂⟩ := convex_measure_eq_of_sum_zmod_lem (x := fun s => ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (L.convex_measure_eq_lem_6218 s) w) (n := convex_measure_eq_lem_828 L L / 2) (D := w.matrix_linear_le_lem_12)
    (fun s => by
      have := convex_measure_le_lem_146 (linear_recurrence_le_lem p s) (L.convex_measure_eq_lem_6218 s) w
      rw [convex_measure_eq_lem_1862, h_step_hyp_16176] at this
      linarith)
    (fun s t hst => convex_measure_le_lem_4212 ((linear_recurrence_le_lem p).injective.ne hst) (L.matrix_linear_eq_lem_6532 hst) hfin) IsPolyCoeffNatDegLePred6.ge
  exact ⟨w, ⟨hfin, h_step_hyp_16176, h₁, h₁, by linarith⟩, by rw [hw, ← mul_smul, mul_inv_cancel₀ hm, _root_.one_smul]⟩

section
variable (hw : ConvexMeasureNs1442 L L w) (h : ConvexMeasureNs1172 G B L)
include h

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_lem_688 : convex_measure_eq_lem_828 L G = convex_measure_eq_lem_828 G G + convex_measure_eq_lem_828 B G ∧ convex_measure_eq_lem_828 L B = convex_measure_eq_lem_828 B G + convex_measure_eq_lem_828 B B ∧ convex_measure_eq_lem_828 L L = convex_measure_eq_lem_828 L G + convex_measure_eq_lem_828 L B := by
  have hG := h.convex_measure_eq_lem_828 G.matrix_linear_eq_lem_12230 h.1.symm
  have hB := h.convex_measure_eq_lem_828 h.1 B.matrix_linear_eq_lem_12230
  have hL := h.convex_measure_eq_lem_828 (h.convex_measure_eq_lem_100 G.matrix_linear_eq_lem_12230 h.1.symm).symm (h.convex_measure_eq_lem_100 h.1 B.matrix_linear_eq_lem_12230).symm
  exact ⟨hG, by rw [hB, convex_measure_eq_lem_6982 G], by rw [hL, convex_measure_eq_lem_6982 G, convex_measure_eq_lem_6982 B]⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_lem_2682 {c e} (hce : c ≠ e) : G.convex_measure_eq_lem_6218 c = L.convex_measure_eq_lem_6218 c ⊞₂ B.convex_measure_eq_lem_6218 e := by
  rw [h.convex_measure_eq_lem_6218, ConvexMeasureNs1122.witt_subspace_prop_lem_2 (B.matrix_linear_eq_lem_6532 hce) (convex_measure_eq_lem_4784 h.1 hce)]

include hw

theorem convex_measure_eq_lem_796 (e) : tensorLiouvilleDef_126 w (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) = -convex_measure_eq_lem_828 L B / 2 := by
  have hB : ConvexMeasureNs92 L B := h.convex_measure_eq_lem_100 h.1 B.matrix_linear_eq_lem_12230
  obtain ⟨t, u, het, h_submodule_mem_hyp_8, htu⟩ := convex_measure_exists_of_zmod_lem_4 e
  rw [(hw.matrixDef_10 het h_submodule_mem_hyp_8 htu).convex_measure_eq_lem_4082 (convex_measure_eq_lem_4784 hB.symm het), convex_measure_eq_lem_7516 hB h_submodule_mem_hyp_8.symm]

theorem convex_measure_eq_lem_5994 (e) : norm_integral_eq_of_measurable_lem (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) ^ 2 = convex_measure_eq_lem_828 G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := convex_measure_eq_lem_688 h
  rw [convex_measure_le_lem_3988, hw.finrank_abs_zmod_eq_lem, ← convex_measure_eq_zero_lem_266, ConvexMeasureNs1422.convex_measure_eq_lem_4082, convex_measure_ne_lem_34 B.matrix_linear_eq_lem_12230, convex_measure_eq_lem_796 hw h]
  linarith

theorem convex_measure_prop_lem_924 {s e c} (artin_galois_eq_lem_7136 : s ≠ e) (mvpoly_poly_supp_mem_lem_114 : s ≠ c) (artin_galois_eq_lem_7246 : e ≠ c) :
    Frame (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) (linear_recurrence_le_lem p s) (linear_recurrence_le_lem p e) (linear_recurrence_le_lem p c) (L.convex_measure_eq_lem_6218 s) (L.convex_measure_eq_lem_6218 e) (G.convex_measure_eq_lem_6218 c) := by
  obtain ⟨h₁, h₂, h₃⟩ := convex_measure_eq_lem_688 h
  have hB : ConvexMeasureNs92 L B := h.convex_measure_eq_lem_100 h.1 B.matrix_linear_eq_lem_12230
  have hfin : ConvexMeasureNs1422.ConvexMeasureNs310 (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) := hw.fin.box (convex_measure_ne_lem_100 _)
  have IsPolyCoeffNatDegLePred6 := convex_measure_le_lem_3128 ((linear_recurrence_le_lem p).injective.ne artin_galois_eq_lem_7136) ((linear_recurrence_le_lem p).injective.ne mvpoly_poly_supp_mem_lem_114) ((linear_recurrence_le_lem p).injective.ne artin_galois_eq_lem_7246)
    (L.convex_measure_eq_lem_6218 s) (L.convex_measure_eq_lem_6218 e) (G.convex_measure_eq_lem_6218 c) (B.convex_measure_eq_lem_6218 e) hw.fin
  rw [hw.con, hw.con, hw.dg, convex_measure_eq_lem_7516 hB artin_galois_eq_lem_7136, convex_measure_ne_lem_34 hB, convex_measure_eq_lem_7516 h.1 artin_galois_eq_lem_7246.symm, convex_measure_eq_lem_6982 G B] at IsPolyCoeffNatDegLePred6
  have hcon := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 w (linear_recurrence_le_lem p c) (L.convex_measure_eq_lem_6218 c) (B.convex_measure_eq_lem_6218 e)
  rw [← convex_measure_eq_lem_2682 h artin_galois_eq_lem_7246.symm, hw.con, convex_measure_eq_lem_500, convex_measure_eq_lem_796 hw h] at hcon
  have htwo := convex_measure_le_lem_4212 ((linear_recurrence_le_lem p).injective.ne artin_galois_eq_lem_7136) (L.matrix_linear_eq_lem_6532 artin_galois_eq_lem_7136) hfin
  have hle := convex_measure_le_lem_146 (linear_recurrence_le_lem p c) (G.convex_measure_eq_lem_6218 c) (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e))
  rw [convex_measure_eq_lem_1862, convex_measure_eq_lem_5994 hw h] at hle
  refine ⟨(linear_recurrence_le_lem p).injective.ne artin_galois_eq_lem_7136, (linear_recurrence_le_lem p).injective.ne mvpoly_poly_supp_mem_lem_114, (linear_recurrence_le_lem p).injective.ne artin_galois_eq_lem_7246, L.matrix_linear_eq_lem_6532 artin_galois_eq_lem_7136, hfin, ?_, ?_⟩
  · linarith
  · rw [convex_measure_eq_lem_1862, convex_measure_eq_lem_5994 hw h]
    linarith

theorem convex_measure_le_lem_3914 (e) : convex_measure_eq_lem_828 L G / 2 ≤ tensorLiouvilleDef_126 w (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) := by
  obtain ⟨-, -, h₃⟩ := convex_measure_eq_lem_688 h
  have h₄ := convex_measure_le_lem_3684 w w (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e))
  rw [convex_measure_eq_zero_lem_266, hw.finrank_abs_zmod_eq_lem, convex_measure_eq_lem_796 hw h] at h₄
  linarith

theorem convex_measure_eq_lem_1322 (s e) : w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 s) = w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e) := by
  by_cases artin_galois_eq_lem_7136 : s = e
  · rw [artin_galois_eq_lem_7136]
  obtain ⟨h₁, h₂, h₃⟩ := convex_measure_eq_lem_688 h
  have hB : ConvexMeasureNs92 L B := h.convex_measure_eq_lem_100 h.1 B.matrix_linear_eq_lem_12230
  obtain ⟨c, mvpoly_poly_supp_mem_lem_114, artin_galois_eq_lem_7246⟩ := card_zmod_exists_lem_4 s e
  have h₄ := (convex_measure_prop_lem_924 hw h artin_galois_eq_lem_7136 mvpoly_poly_supp_mem_lem_114 artin_galois_eq_lem_7246).convex_measure_eq_lem_4082 (convex_measure_eq_lem_4784 hB.symm artin_galois_eq_lem_7136)
  rw [convex_measure_eq_lem_7516 h.1 mvpoly_poly_supp_mem_lem_114.symm, convex_measure_eq_lem_6982 G B] at h₄
  have h₅ := convex_measure_le_lem_3684 (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) w (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 s))
  have h₆ := convex_measure_le_lem_3914 hw h e
  rw [convex_measure_eq_lem_500] at h₆
  refine (convex_measure_eq_lem_4748 ?_).symm
  rw [convex_measure_eq_lem_5994 hw h, convex_measure_eq_lem_5994 hw h]
  linarith

theorem convex_measure_eq_lem_2850 (e) : ConvexMeasureNs1442 L G (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) := by
  have hG : ConvexMeasureNs92 L G := h.convex_measure_eq_lem_100 G.matrix_linear_eq_lem_12230 h.1.symm
  have hfin : ConvexMeasureNs1422.ConvexMeasureNs310 (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) := hw.fin.box (convex_measure_ne_lem_100 _)
  have h_step_hyp_31388 : ∀ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (G.convex_measure_eq_lem_6218 s) (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) = convex_measure_eq_lem_828 G G / 2 := fun s => by
    obtain ⟨t, u, hst, artin_galois_eq_lem_9628, htu⟩ := convex_measure_exists_of_zmod_lem_4 s
    have h₁ := (convex_measure_prop_lem_924 hw h htu hst.symm artin_galois_eq_lem_9628.symm).full
    have h₂ := convex_measure_le_lem_146 (linear_recurrence_le_lem p s) (G.convex_measure_eq_lem_6218 s) (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 u))
    rw [convex_measure_eq_lem_1862, convex_measure_eq_lem_5994 hw h, convex_measure_eq_lem_1322 hw h u e] at h₁ h₂
    linarith
  have hcon : ∀ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (L.convex_measure_eq_lem_6218 s) (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) = convex_measure_eq_lem_828 L G / 2 := fun s => by
    have h₁ := ConvexMeasureNs1422.convex_measure_le_lem_3826 (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) (linear_recurrence_le_lem p s) (L.convex_measure_eq_lem_6218 s)
    rw [convex_measure_eq_lem_698 (z := G.convex_measure_eq_lem_6218 s) (by rw [convex_measure_eq_lem_1862, convex_measure_eq_lem_5994 hw h, h_step_hyp_31388, two_mul]), convex_measure_ne_lem_34 hG] at h₁
    have h₂ := ConvexMeasureNs1422.convex_measure_le_lem_2010 w (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) (linear_recurrence_le_lem p s) 0 (L.convex_measure_eq_lem_6218 s)
    have h₃ : dist (0 : M.F) (L.convex_measure_eq_lem_6218 s) ^ 2 = convex_measure_eq_lem_828 L L / 2 := by rw [dist_comm]; exact convex_measure_eq_lem_1862 L s
    rw [h₃, hw.finrank_abs_zmod_eq_lem, hw.con, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968] at h₂
    rw [show convex_measure_eq_lem_828 L L / 2 + convex_measure_eq_lem_828 L L / 2 - 2 * (convex_measure_eq_lem_828 L L / 2 - 0) = 0 by ring, Real.sqrt_zero] at h₂
    linarith [convex_measure_le_lem_3914 hw h e]
  refine ⟨hfin, convex_measure_eq_lem_5994 hw h e, h_step_hyp_31388, hcon, le_antisymm ?_ ?_⟩
  · obtain ⟨t, u, het, h_submodule_mem_hyp_8, htu⟩ := convex_measure_exists_of_zmod_lem_4 e
    have h₁ := (convex_measure_prop_lem_924 hw h het.symm htu h_submodule_mem_hyp_8).dg
    rw [hcon, hcon] at h₁
    linarith
  · obtain ⟨t, het, -⟩ := card_zmod_exists_lem_4 e e
    have h₁ := convex_measure_le_lem_4212 ((linear_recurrence_le_lem p).injective.ne het) (L.matrix_linear_eq_lem_6532 het) hfin
    rw [hcon, hcon] at h₁
    linarith
end

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
