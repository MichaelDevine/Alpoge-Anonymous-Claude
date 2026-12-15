module

public import Proofs.ConvexMeasure.MatrixLinearNs1664CardZmodEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {A B C A' B' G L Y : ConvexMeasureNs34 a}

theorem convex_measure_eq_lem_7078 (h : ConvexMeasureNs92 A B) (s : ℝ≥0) : ConvexMeasureNs92 (s • A) B := by
  simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using h.smul s 1

theorem convex_measure_eq_lem_284 (h : ConvexMeasureNs92 A B) (s : ℝ≥0) : ConvexMeasureNs92 A (s • B) := by
  simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using h.smul 1 s

theorem convex_measure_ne_zero_lem_2 {s : ℝ≥0} (hs : s ≠ 0) (A : ConvexMeasureNs34 a) : s⁻¹ • s • A = A := by
  rw [ConvexMeasureNs34.convex_measure_eq_lem_70, inv_mul_cancel₀ hs, ConvexMeasureNs34.convex_measure_eq_lem_98]

theorem convex_measure_ne_zero_lem {s : ℝ≥0} (hs : s ≠ 0) (A : ConvexMeasureNs34 a) : s • s⁻¹ • A = A := by
  rw [ConvexMeasureNs34.convex_measure_eq_lem_70, mul_inv_cancel₀ hs, ConvexMeasureNs34.convex_measure_eq_lem_98]

theorem convex_measure_eq_lem_3960 {s : ℝ≥0} (hs : s ≠ 0) (h : ConvexMeasureNs92 (s • A) B) : ConvexMeasureNs92 A B := by
  simpa only [MatrixLinearNs1664.convex_measure_ne_zero_lem_2 hs] using convex_measure_eq_lem_7078 h s⁻¹

theorem convex_measure_eq_lem_3800 (h : ConvexMeasureNs1172 A B C) : ConvexMeasureNs92 C A := (Le.convex_measure_eq_lem_100 ⟨B, h⟩).symm

theorem convex_measure_eq_lem_1020 (h : ConvexMeasureNs1172 A B C) : ConvexMeasureNs92 C B := (Le.convex_measure_eq_lem_100 ⟨A, h.symm⟩).symm

theorem zmod_eq_lem_178 (h : ConvexMeasureNs1172 A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem convex_measure_eq_zero_lem_752 {c : ℝ≥0} (h : Le G (c • L)) : ConvexMeasureNs92 G L := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨D, hD⟩ := h
    have h_le_hyp_8456 : ConvexMeasureNs92 D G := hD.1.symm
    have hsum := hD.convex_measure_eq_lem_828 G.matrix_linear_eq_lem_12230 h_le_hyp_8456
    rw [convex_measure_eq_lem_2292, NNReal.coe_zero, zero_mul, convex_measure_le_lem_4158] at hsum
    have hf : norm_integral_eq_of_measurable_lem (G.f 0) = 0 := (pow_eq_zero_iff two_ne_zero).1
      (by linarith [sq_nonneg (norm_integral_eq_of_measurable_lem (G.f 0)), h_le_hyp_8456.convex_measure_le_lem_910])
    have hh : norm_integral_eq_of_measurable_lem (G.h 0) = 0 := (G.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 0)).trans hf
    exact (convex_measure_eq_lem_7078 L.matrix_linear_eq_lem_12230 0).congr
      ⟨by simp [CoreArithmeticNs3666.convex_measure_iff_lem_82.1 hf], by simp [CoreArithmeticNs3666.convex_measure_iff_lem_82.1 hh]⟩ ⟨rfl, rfl⟩
  · simpa only [MatrixLinearNs1664.convex_measure_ne_zero_lem_2 hc] using convex_measure_eq_lem_284 h.convex_measure_eq_lem_100 c⁻¹

theorem convex_measure_eq_lem_5312 (h : Le A B) (hA : ConvexMeasureNs92 A Y) (hB : ConvexMeasureNs92 B Y) :
    IsZmodLePred2 B A Y = (convex_measure_eq_lem_828 B Y - convex_measure_eq_lem_828 A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have h_step_hyp_3816 := hD.convex_measure_eq_lem_5748 hA hB
  rw [convex_measure_le_lem_3634 hD h_step_hyp_3816, hD.convex_measure_eq_lem_828 hA h_step_hyp_3816]
  ring

theorem abs_le_lem_418 (h : ConvexMeasureNs92 L Y) (s t : ℝ≥0) :
    IsZmodLePred2 (s • L) (t • L) Y = |(s : ℝ) - t| * convex_measure_eq_lem_828 L Y / 2 := by
  wlog primeSpectrumIdealPrimeDef : t ≤ s generalizing s t
  · rw [convex_measure_eq_lem_2722, this t s (le_of_not_ge primeSpectrumIdealPrimeDef), abs_sub_comm]
  have hsum := convex_measure_eq_lem_674 L t (s - t)
  rw [add_tsub_cancel_of_le primeSpectrumIdealPrimeDef] at hsum
  rw [convex_measure_le_lem_3634 hsum (convex_measure_eq_lem_7078 h _), convex_measure_eq_lem_2292, NNReal.coe_sub primeSpectrumIdealPrimeDef,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 primeSpectrumIdealPrimeDef))]

theorem convex_measure_eq_lem_6386 (s : ℝ≥0) (A B Y : ConvexMeasureNs34 a) : IsZmodLePred2 (s • A) (s • B) Y = s * IsZmodLePred2 A B Y := by
  simpa [ConvexMeasureNs34.convex_measure_eq_lem_98] using convex_measure_eq_lem_4010 s 1 A B Y

theorem convex_measure_le_lem_1342 (t : ℝ≥0) (A B Y : ConvexMeasureNs34 a) : IsZmodLePred2 A B (t • Y) = t * IsZmodLePred2 A B Y := by
  simpa [ConvexMeasureNs34.convex_measure_eq_lem_98] using convex_measure_eq_lem_4010 1 t A B Y

theorem convex_measure_le_lem_1332 (hAB : ConvexMeasureNs92 A B) (hBC : ConvexMeasureNs92 B C) (hAC : ConvexMeasureNs92 A C) (Y : ConvexMeasureNs34 a) :
    IsZmodLePred2 A C Y ≤ IsZmodLePred2 A B Y + IsZmodLePred2 B C Y :=
  (convex_measure_eq_lem_2736 (convex_measure_eq_lem_3594 hAB) (convex_measure_eq_lem_3594 hBC).symm hAC Y).symm.trans_le
    (convex_measure_le_lem_1682 (convex_measure_eq_lem_3594 hAB) (convex_measure_eq_lem_3594 hBC) hAB hAC B.matrix_linear_eq_lem_12230 hBC Y)

theorem core_arithmetic_le_lem_86 (hA : ConvexMeasureNs1172 A C A') (hB : ConvexMeasureNs1172 B C B') (h : Le A B) : Le A' B' := by
  have h_le_hyp_2876 : ConvexMeasureNs92 A A' := (convex_measure_eq_lem_3800 hA).symm; have h_eq_hyp_6434 := (convex_measure_eq_lem_1020 hA).symm
  have h_norm_hyp_136 : ConvexMeasureNs92 B A' := (hA.convex_measure_eq_lem_100 h.convex_measure_eq_lem_100 hB.1.symm).symm
  refine abs_eq_lem_966 (hB.convex_measure_eq_lem_100 h_norm_hyp_136 h_eq_hyp_6434).symm ?_
  rw [convex_measure_eq_lem_2736 hB hA h.convex_measure_eq_lem_100.symm, convex_measure_eq_lem_5312 h h_le_hyp_2876 h_norm_hyp_136, hB.convex_measure_eq_lem_828 h_norm_hyp_136 h_eq_hyp_6434, hA.convex_measure_eq_lem_828 h_le_hyp_2876 h_eq_hyp_6434]
  linarith

theorem abelian_heights_le_of_val_lem_8 (hA : ConvexMeasureNs1172 A C A') (hB : ConvexMeasureNs1172 B C B') (hAB : ConvexMeasureNs92 A B) (h : Le A' B') :
    Le A B := by
  have hCA : ConvexMeasureNs92 C A := hA.1.symm
  refine abs_eq_lem_966 hAB ?_
  rw [← convex_measure_eq_lem_2736 hB hA hAB.symm, convex_measure_eq_lem_5312 h (convex_measure_eq_lem_3800 hA) (hB.convex_measure_eq_lem_100 hAB.symm hCA),
    hB.convex_measure_eq_lem_828 hAB.symm hCA, hA.convex_measure_eq_lem_828 A.matrix_linear_eq_lem_12230 hCA]
  linarith

theorem convex_measure_prop_lem_264 (h_le_hyp_11758 : Le A L) (hAB : ConvexMeasureNs92 A B) (hB : ConvexMeasureNs92 B L)
    (h : IsZmodLePred2 B A L ≤ (convex_measure_eq_lem_828 B L - convex_measure_eq_lem_828 A L) / 2) : Le A B := by
  obtain ⟨D, hD⟩ := h_le_hyp_11758
  have hDL : ConvexMeasureNs92 D L := (convex_measure_eq_lem_1020 hD).symm
  have hB' := convex_measure_eq_lem_3594 (hD.convex_measure_eq_lem_5748 hAB hB.symm).symm
  refine abelian_heights_le_of_val_lem_8 hD hB' hAB (abs_eq_lem_966 (hB'.convex_measure_eq_lem_100 hB hDL).symm ?_)
  rw [convex_measure_eq_lem_2736 hB' hD hAB.symm, hB'.convex_measure_eq_lem_828 hB hDL, hD.convex_measure_eq_lem_828 (convex_measure_eq_lem_3800 hD).symm hDL]
  linarith

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
