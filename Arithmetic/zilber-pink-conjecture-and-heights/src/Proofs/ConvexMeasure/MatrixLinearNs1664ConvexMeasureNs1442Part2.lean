module

public import Proofs.ConvexMeasure.MatrixLinearNs1664CardZmodEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {G B L Z : ConvexMeasureNs34 a} {w η : CurveReduction p M}
structure ConvexMeasureNs1442 (L G : ConvexMeasureNs34 a) (η : CurveReduction p M) : Prop where
  fin : η.ConvexMeasureNs310
  finrank_abs_zmod_eq_lem : norm_integral_eq_of_measurable_lem η ^ 2 = convex_measure_eq_lem_828 G G / 2
  full : ∀ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (G.convex_measure_eq_lem_6218 s) η = convex_measure_eq_lem_828 G G / 2
  con : ∀ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (L.convex_measure_eq_lem_6218 s) η = convex_measure_eq_lem_828 L G / 2
  dg : η.matrix_linear_le_lem_12 = convex_measure_eq_lem_828 L G
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem convex_measure_ne_of_zmod_lem_20 {s t : OnePoint (ZMod p)} (h : s ≠ t) : linear_recurrence_le_lem (K := K) p s ≠ linear_recurrence_le_lem p t :=
  (linear_recurrence_le_lem p).injective.ne h
namespace ConvexMeasureNs1442
theorem matrixDef_10 (h : ConvexMeasureNs1442 L G η) {s t u} (hst : s ≠ t) (artin_galois_eq_lem_9628 : s ≠ u) (htu : t ≠ u) :
    Frame η (linear_recurrence_le_lem p s) (linear_recurrence_le_lem p t) (linear_recurrence_le_lem p u) (L.convex_measure_eq_lem_6218 s) (L.convex_measure_eq_lem_6218 t) (G.convex_measure_eq_lem_6218 u) :=
  ⟨convex_measure_ne_of_zmod_lem_20 hst, convex_measure_ne_of_zmod_lem_20 artin_galois_eq_lem_9628, convex_measure_ne_of_zmod_lem_20 htu, L.matrix_linear_eq_lem_6532 hst, h.fin, by linarith [h.con s, h.con t, h.dg],
    by linarith [convex_measure_eq_lem_1862 G u, h.finrank_abs_zmod_eq_lem, h.full u]⟩
theorem convex_measure_eq_lem_120 (h : ConvexMeasureNs1442 L G η) (s) : η.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s) = G.convex_measure_eq_lem_6218 s :=
  convex_measure_eq_lem_698 (by linarith [convex_measure_eq_lem_1862 G s, h.finrank_abs_zmod_eq_lem, h.full s])
theorem convex_measure_eq_lem_6368 (h : ConvexMeasureNs1442 L G η) (IsConvexMeasureExistsPred82 : ConvexMeasureNs92 Z L) (s) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (Z.convex_measure_eq_lem_6218 s) η = convex_measure_eq_lem_828 L G / 2 - IsZmodLePred2 Z L G := by
  obtain ⟨t, u, hst, artin_galois_eq_lem_9628, htu⟩ := convex_measure_exists_of_zmod_lem_4 s
  rw [(h.matrixDef_10 hst artin_galois_eq_lem_9628 htu).convex_measure_eq_lem_6368 (convex_measure_eq_lem_4784 IsConvexMeasureExistsPred82 hst), h.con, convex_measure_eq_lem_6432 Z L G hst artin_galois_eq_lem_9628 htu]
  ring
theorem convex_measure_eq_lem_3452 (h : ConvexMeasureNs1442 L G η) (IsConvexMeasureExistsPred82 : ConvexMeasureNs92 Z L) :
    deg_ne_lem Z η = (p - 1) * convex_measure_eq_lem_828 L G / 2 - (p + 1) * IsZmodLePred2 Z L G := by
  rw [MatrixLinearNs1664.convex_measure_eq_lem_3452, Finset.sum_congr rfl fun s _ => h.convex_measure_eq_lem_6368 IsConvexMeasureExistsPred82 s, sum_mem_lem_1212, h.dg]
  ring
end ConvexMeasureNs1442
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_of_sum_zmod_lem {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n)
    (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have core_arithmetic_eq_lem_7230 : ∀ r, x r = n := fun r => by
    obtain ⟨s, t, hrs, log_height_finrank_eq_zero_of_mvpoly_poly_lem, hst⟩ := convex_measure_exists_of_zmod_lem_4 r
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {r, s, t})
      fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hrs, log_height_finrank_eq_zero_of_mvpoly_poly_lem]), Finset.sum_pair hst, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, card_zmod_eq_lem_24, nsmul_eq_mul] at this
    push_cast at this
    linarith [hD s t hst, hx r]
  obtain ⟨s, t, -, -, hst⟩ := convex_measure_exists_of_zmod_lem_4 (OnePoint.infty : OnePoint (ZMod p))
  rw [Finset.sum_congr rfl fun s _ => core_arithmetic_eq_lem_7230 s, sum_mem_lem_1212] at h
  exact ⟨core_arithmetic_eq_lem_7230, by linarith [hD s t hst, core_arithmetic_eq_lem_7230 s, core_arithmetic_eq_lem_7230 t]⟩
theorem convex_measure_lt_lem_242 (hL : L.ConvexMeasureNs1760) :
    ∃ w : CurveReduction p M, ConvexMeasureNs1442 L L w ∧ ((p : ℝ≥0) - 1) • w = polynomial_rings_mem_of_has_deriv_deriv_lem L := by
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le), NNReal.coe_natCast,
      NNReal.coe_one]
  have hc0 : (p : ℝ≥0) - 1 ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hc]
    exact ne_of_gt (by linarith [prime_zmod_exists_lem_2 (p := p)])
  set w := ((p : ℝ≥0) - 1)⁻¹ • polynomial_rings_mem_of_has_deriv_deriv_lem L
  have hU := (zmod_iff_lem_60 L).1 hL
  have hfin : w.ConvexMeasureNs310 := (convex_measure_le_lem_2516 L).fin.smul _
  have h_step_hyp_41738 : norm_integral_eq_of_measurable_lem w ^ 2 = convex_measure_eq_lem_828 L L / 2 := by
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_3802, hU, ← mul_assoc, NNReal.coe_inv, hc,
      inv_mul_cancel₀ (by linarith [prime_zmod_exists_lem_2 (p := p)]), one_mul, convex_measure_eq_lem_1862]
  have hd : w.matrix_linear_le_lem_12 = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * (polynomial_rings_mem_of_has_deriv_deriv_lem L).matrix_linear_le_lem_12 := by
    simp only [w, ConvexMeasureNs1422.matrix_linear_le_lem_12, ConvexMeasureNs1422.sum_eq_lem_966, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have IsPolyCoeffNatDegLePred6 := convex_measure_le_lem_1640 L
  rw [convex_measure_eq_lem_3452, hU, mul_pow, convex_measure_eq_lem_1862] at IsPolyCoeffNatDegLePred6
  have hx : ∀ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (L.convex_measure_eq_lem_6218 s) w ≤ convex_measure_eq_lem_828 L L / 2 := fun s => by
    linarith [convex_measure_le_lem_146 (linear_recurrence_le_lem p s) (L.convex_measure_eq_lem_6218 s) w, convex_measure_eq_lem_1862 L s]
  obtain ⟨core_arithmetic_eq_lem_7230, hD⟩ := convex_measure_eq_of_sum_zmod_lem hx
    (fun s t hst => convex_measure_le_lem_4212 (convex_measure_ne_of_zmod_lem_20 hst) (L.matrix_linear_eq_lem_6532 hst) hfin) (by
    simp only [w, ConvexMeasureNs1422.convex_measure_lt_lem_58, ← Finset.mul_sum, hd, ← mul_sub, IsPolyCoeffNatDegLePred6, NNReal.coe_inv, hc]
    field_simp
    rfl)
  refine ⟨w, ⟨hfin, h_step_hyp_41738, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, by rw [hD]; ring⟩, ?_⟩
  rw [_root_.smul_smul, mul_inv_cancel₀ hc0, _root_.one_smul]
section
variable (hw : ConvexMeasureNs1442 L L w) (h : ConvexMeasureNs1172 G B L)
include h
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_lem_688 :
    convex_measure_eq_lem_828 L G = convex_measure_eq_lem_828 G G + convex_measure_eq_lem_828 B G ∧ convex_measure_eq_lem_828 L B = convex_measure_eq_lem_828 B G + convex_measure_eq_lem_828 B B ∧ convex_measure_eq_lem_828 L L = convex_measure_eq_lem_828 L G + convex_measure_eq_lem_828 L B := by
  have h_eq_hyp_9156 : ConvexMeasureNs92 G L := Le.convex_measure_eq_lem_100 ⟨B, h⟩
  have h_step_hyp_30772 : ConvexMeasureNs92 B L := Le.convex_measure_eq_lem_100 ⟨G, h.symm⟩
  refine ⟨h.convex_measure_eq_lem_828 G.matrix_linear_eq_lem_12230 h.1.symm, ?_, ?_⟩
  · rw [h.convex_measure_eq_lem_828 h.1 B.matrix_linear_eq_lem_12230, convex_measure_eq_lem_6982 G B]
  · rw [h.convex_measure_eq_lem_828 h_eq_hyp_9156 h_step_hyp_30772, convex_measure_eq_lem_6982 G L, convex_measure_eq_lem_6982 B L]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_lem_2682 {c e} (hce : c ≠ e) : G.convex_measure_eq_lem_6218 c = L.convex_measure_eq_lem_6218 c ⊞₂ B.convex_measure_eq_lem_6218 e := by
  obtain ⟨h₁, h₂, h₃⟩ := convex_measure_eq_lem_688 h
  have hsq : norm_integral_eq_of_measurable_lem (L.convex_measure_eq_lem_6218 c ⊞₂ B.convex_measure_eq_lem_6218 e) ^ 2 = convex_measure_eq_lem_828 G G / 2 := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_1862, convex_measure_eq_lem_1862, convex_measure_eq_lem_7516 (Le.convex_measure_eq_lem_100 ⟨G, h.symm⟩).symm hce]
    linarith
  refine convex_measure_eq_lem_7478 (le_of_eq ((sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1
    (by rw [hsq, convex_measure_eq_lem_1862]))) ?_
  rw [hsq, convex_measure_ne_lem_34 (Le.convex_measure_eq_lem_100 ⟨B, h⟩), convex_measure_eq_lem_7516 h.1 hce, convex_measure_eq_lem_6982 G L, convex_measure_eq_lem_6982 G B]
  linarith
include hw
theorem convex_measure_eq_lem_796 (e) : tensorLiouvilleDef_126 w (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) = -convex_measure_eq_lem_828 L B / 2 := by
  obtain ⟨t, u, het, h_submodule_mem_hyp_8, htu⟩ := convex_measure_exists_of_zmod_lem_4 e
  rw [(hw.matrixDef_10 het h_submodule_mem_hyp_8 htu).convex_measure_eq_lem_4082 (convex_measure_eq_lem_4784 (Le.convex_measure_eq_lem_100 ⟨G, h.symm⟩) het),
    convex_measure_eq_lem_7516 (Le.convex_measure_eq_lem_100 ⟨G, h.symm⟩).symm h_submodule_mem_hyp_8.symm]
theorem convex_measure_eq_lem_5994 (e) : norm_integral_eq_of_measurable_lem (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) ^ 2 = convex_measure_eq_lem_828 G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := convex_measure_eq_lem_688 h
  rw [convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ _), ConvexMeasureNs1422.convex_measure_eq_lem_4082, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_796 hw h, hw.finrank_abs_zmod_eq_lem,
    convex_measure_eq_lem_1862]
  linarith
theorem convex_measure_prop_lem_924 {s e c} (artin_galois_eq_lem_7136 : s ≠ e) (mvpoly_poly_supp_mem_lem_114 : s ≠ c) (artin_galois_eq_lem_7246 : e ≠ c) :
    Frame (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) (linear_recurrence_le_lem p s) (linear_recurrence_le_lem p e) (linear_recurrence_le_lem p c) (L.convex_measure_eq_lem_6218 s) (L.convex_measure_eq_lem_6218 e)
      (G.convex_measure_eq_lem_6218 c) := by
  obtain ⟨h₁, h₂, h₃⟩ := convex_measure_eq_lem_688 h
  have h_log_hyp_276 := (Le.convex_measure_eq_lem_100 ⟨G, h.symm⟩).symm
  have h_step_hyp_18880 := convex_measure_eq_lem_6982 G B
  have hfin := hw.fin.box (convex_measure_ne_lem_100 (B.convex_measure_eq_lem_6218 e))
  have key := convex_measure_le_lem_3128 (convex_measure_ne_of_zmod_lem_20 artin_galois_eq_lem_7136) (convex_measure_ne_of_zmod_lem_20 mvpoly_poly_supp_mem_lem_114) (convex_measure_ne_of_zmod_lem_20 artin_galois_eq_lem_7246) (L.convex_measure_eq_lem_6218 s) (L.convex_measure_eq_lem_6218 e) (G.convex_measure_eq_lem_6218 c)
    (B.convex_measure_eq_lem_6218 e) hw.fin
  have hc := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 w (linear_recurrence_le_lem p c) (L.convex_measure_eq_lem_6218 c) (B.convex_measure_eq_lem_6218 e)
  rw [← convex_measure_eq_lem_2682 h artin_galois_eq_lem_7246.symm, hw.con, convex_measure_eq_lem_500, convex_measure_eq_lem_796 hw h] at hc
  rw [hw.con, hw.con, hw.dg, convex_measure_eq_lem_7516 h_log_hyp_276 artin_galois_eq_lem_7136, convex_measure_ne_lem_34 h_log_hyp_276, convex_measure_eq_lem_7516 h.1 artin_galois_eq_lem_7246.symm] at key
  have two := convex_measure_le_lem_4212 (convex_measure_ne_of_zmod_lem_20 artin_galois_eq_lem_7136) (L.matrix_linear_eq_lem_6532 artin_galois_eq_lem_7136) hfin
  have up := convex_measure_le_lem_146 (linear_recurrence_le_lem p c) (G.convex_measure_eq_lem_6218 c) (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e))
  rw [convex_measure_eq_lem_1862, convex_measure_eq_lem_5994 hw h] at up
  refine ⟨convex_measure_ne_of_zmod_lem_20 artin_galois_eq_lem_7136, convex_measure_ne_of_zmod_lem_20 mvpoly_poly_supp_mem_lem_114, convex_measure_ne_of_zmod_lem_20 artin_galois_eq_lem_7246, L.matrix_linear_eq_lem_6532 artin_galois_eq_lem_7136, hfin, by linarith, ?_⟩
  rw [convex_measure_eq_lem_1862, convex_measure_eq_lem_5994 hw h]
  linarith
theorem convex_measure_le_lem_3914 (e) : convex_measure_eq_lem_828 L G / 2 ≤ tensorLiouvilleDef_126 w (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) := by
  obtain ⟨h₁, h₂, h₃⟩ := convex_measure_eq_lem_688 h
  linarith [convex_measure_le_lem_3684 w w (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)), convex_measure_eq_zero_lem_266 w, hw.finrank_abs_zmod_eq_lem, convex_measure_eq_lem_796 hw h e]
theorem convex_measure_eq_lem_1322 (s e) : w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 s) = w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e) := by
  rcases eq_or_ne s e with rfl | artin_galois_eq_lem_7136
  · rfl
  obtain ⟨c, mvpoly_poly_supp_mem_lem_114, artin_galois_eq_lem_7246⟩ := card_zmod_exists_lem_4 s e
  have hcst := (convex_measure_prop_lem_924 hw h artin_galois_eq_lem_7136 mvpoly_poly_supp_mem_lem_114 artin_galois_eq_lem_7246).convex_measure_eq_lem_4082 (convex_measure_eq_lem_4784 (Le.convex_measure_eq_lem_100 ⟨G, h.symm⟩) artin_galois_eq_lem_7136)
  rw [convex_measure_eq_lem_7516 h.1 mvpoly_poly_supp_mem_lem_114.symm] at hcst
  have := convex_measure_le_lem_3684 (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) w (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 s))
  refine convex_measure_eq_lem_4748 ?_
  rw [convex_measure_eq_lem_5994 hw h, convex_measure_eq_lem_5994 hw h, convex_measure_eq_lem_500]
  linarith [convex_measure_le_lem_3914 hw h e, convex_measure_eq_lem_500 w (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)), (convex_measure_eq_lem_688 h).1,
    convex_measure_eq_lem_6982 G B]
theorem convex_measure_eq_lem_2850 (e) : ConvexMeasureNs1442 L G (w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)) := by
  set ξ := w ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.convex_measure_eq_lem_6218 e)
  have fr : ∀ {s t u}, s ≠ t → s ≠ u → t ≠ u →
      Frame ξ (linear_recurrence_le_lem p s) (linear_recurrence_le_lem p t) (linear_recurrence_le_lem p u) (L.convex_measure_eq_lem_6218 s) (L.convex_measure_eq_lem_6218 t) (G.convex_measure_eq_lem_6218 u) :=
    fun hst artin_galois_eq_lem_9628 htu => by have := convex_measure_prop_lem_924 hw h hst artin_galois_eq_lem_9628 htu; rwa [convex_measure_eq_lem_1322 hw h _ e] at this
  have full : ∀ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (G.convex_measure_eq_lem_6218 s) ξ = convex_measure_eq_lem_828 G G / 2 := fun s => by
    obtain ⟨t, u, hst, artin_galois_eq_lem_9628, htu⟩ := convex_measure_exists_of_zmod_lem_4 s
    have := (fr htu hst.symm artin_galois_eq_lem_9628.symm).full
    have up := convex_measure_le_lem_146 (linear_recurrence_le_lem p s) (G.convex_measure_eq_lem_6218 s) ξ
    rw [convex_measure_eq_lem_1862, convex_measure_eq_lem_5994 hw h] at this up
    linarith
  have con : ∀ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (L.convex_measure_eq_lem_6218 s) ξ = convex_measure_eq_lem_828 L G / 2 := fun s => by
    obtain ⟨t, u, hst, artin_galois_eq_lem_9628, htu⟩ := convex_measure_exists_of_zmod_lem_4 s
    have := (fr hst artin_galois_eq_lem_9628 htu).convex_measure_eq_lem_6368 (convex_measure_eq_lem_4784 (Le.convex_measure_eq_lem_100 ⟨B, h⟩) hst)
    rw [full, ← neg_neg (tensorLiouvilleDef_126 _ _), ← convex_measure_eq_lem_6432 G L G hst artin_galois_eq_lem_9628 htu, convex_measure_eq_lem_2722, convex_measure_le_lem_3634 h h.1.symm] at this
    linarith [(convex_measure_eq_lem_688 h).1]
  obtain ⟨t, u, hst, artin_galois_eq_lem_9628, htu⟩ := convex_measure_exists_of_zmod_lem_4 (OnePoint.infty : OnePoint (ZMod p))
  have := (fr hst artin_galois_eq_lem_9628 htu).dg
  have two := convex_measure_le_lem_4212 (convex_measure_ne_of_zmod_lem_20 hst) (L.matrix_linear_eq_lem_6532 hst) (fr hst artin_galois_eq_lem_9628 htu).fin
  exact ⟨(fr hst artin_galois_eq_lem_9628 htu).fin, convex_measure_eq_lem_5994 hw h e, full, con, by linarith [con OnePoint.infty, con t]⟩
end
end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
