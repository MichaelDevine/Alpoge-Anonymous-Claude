module

public import Proofs.ConvexMeasure.MatrixLinearNs1664CardZmodEq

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
  simpa only [convex_measure_ne_zero_lem_2 hs] using convex_measure_eq_lem_7078 h s⁻¹

theorem convex_measure_eq_lem_3800 (h : ConvexMeasureNs1172 A B C) : ConvexMeasureNs92 C A := h.convex_measure_eq_lem_100 A.matrix_linear_eq_lem_12230 h.1.symm

theorem convex_measure_eq_lem_1020 (h : ConvexMeasureNs1172 A B C) : ConvexMeasureNs92 C B := h.convex_measure_eq_lem_100 h.1 B.matrix_linear_eq_lem_12230

theorem zmod_eq_lem_178 (h : ConvexMeasureNs1172 A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem convex_measure_eq_zero_lem_752 {c : ℝ≥0} (h : Le G (c • L)) : ConvexMeasureNs92 G L := by
  by_cases hc : c = 0
  · subst hc
    have h₁ : convex_measure_eq_lem_828 G G ≤ 0 := by
      simpa [convex_measure_eq_lem_2292] using h.convex_measure_le_lem_352 G.matrix_linear_eq_lem_12230 h.convex_measure_eq_lem_100.symm
    have h₂ : norm_integral_eq_of_measurable_lem (G.f 0) = 0 := by
      rw [convex_measure_le_lem_4158] at h₁
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
    have h₃ : norm_integral_eq_of_measurable_lem (G.h 0) = 0 := by rw [G.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 0), h₂]
    refine (L.matrix_linear_eq_lem_12230.smul 0 1).congr ⟨?_, ?_⟩ ⟨by simp, by simp⟩
    · rw [convex_measure_iff_lem_82.1 h₂]; simp
    · rw [convex_measure_iff_lem_82.1 h₃]; simp
  · exact (convex_measure_eq_lem_3960 hc h.convex_measure_eq_lem_100.symm).symm

theorem convex_measure_eq_lem_5312 (h : Le A B) (hA : ConvexMeasureNs92 A Y) (hB : ConvexMeasureNs92 B Y) : IsZmodLePred2 B A Y = (convex_measure_eq_lem_828 B Y - convex_measure_eq_lem_828 A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have h_step_hyp_3816 : ConvexMeasureNs92 D Y := hD.convex_measure_eq_lem_5748 hA hB
  rw [convex_measure_le_lem_3634 hD h_step_hyp_3816, hD.convex_measure_eq_lem_828 hA h_step_hyp_3816]
  ring

theorem abs_le_lem_418 (h : ConvexMeasureNs92 L Y) (s t : ℝ≥0) : IsZmodLePred2 (s • L) (t • L) Y = |(s : ℝ) - t| * convex_measure_eq_lem_828 L Y / 2 := by
  wlog hst : t ≤ s generalizing s t
  · rw [convex_measure_eq_lem_2722, this t s (le_of_not_ge hst), abs_sub_comm]
  rw [convex_measure_eq_lem_5312 (convex_measure_eq_lem_1682 L hst) (convex_measure_eq_lem_7078 h t) (convex_measure_eq_lem_7078 h s), convex_measure_eq_lem_2292, convex_measure_eq_lem_2292,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  ring

theorem convex_measure_eq_lem_6386 (s : ℝ≥0) (A B Y : ConvexMeasureNs34 a) : IsZmodLePred2 (s • A) (s • B) Y = s * IsZmodLePred2 A B Y := by
  simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98, NNReal.coe_one, mul_one] using convex_measure_eq_lem_4010 s 1 A B Y

theorem convex_measure_le_lem_1342 (t : ℝ≥0) (A B Y : ConvexMeasureNs34 a) : IsZmodLePred2 A B (t • Y) = t * IsZmodLePred2 A B Y := by
  simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98, NNReal.coe_one, one_mul] using convex_measure_eq_lem_4010 1 t A B Y

theorem convex_measure_le_lem_1332 (hAB : ConvexMeasureNs92 A B) (hBC : ConvexMeasureNs92 B C) (hAC : ConvexMeasureNs92 A C) (Y : ConvexMeasureNs34 a) :
    IsZmodLePred2 A C Y ≤ IsZmodLePred2 A B Y + IsZmodLePred2 B C Y := by
  rw [← convex_measure_eq_lem_2736 (convex_measure_eq_lem_3594 hAB) (convex_measure_eq_lem_3594 hBC.symm) hAC]
  exact convex_measure_le_lem_1682 (convex_measure_eq_lem_3594 hAB) (convex_measure_eq_lem_3594 hBC.symm).symm hAB hAC B.matrix_linear_eq_lem_12230 hBC Y

theorem core_arithmetic_le_lem_86 (hA : ConvexMeasureNs1172 A C A') (hB : ConvexMeasureNs1172 B C B') (h : Le A B) : Le A' B' := by
  have hAB := h.convex_measure_eq_lem_100
  have hA' : ConvexMeasureNs92 A A' := (convex_measure_eq_lem_3800 hA).symm
  have hB' : ConvexMeasureNs92 B A' := (hA.convex_measure_eq_lem_100 hAB hB.1.symm).symm
  have hC' : ConvexMeasureNs92 C A' := (convex_measure_eq_lem_1020 hA).symm
  refine abs_eq_lem_966 (hB.convex_measure_eq_lem_100 hB' hC').symm ?_
  rw [convex_measure_eq_lem_2736 hB hA hAB.symm, convex_measure_eq_lem_5312 h hA' hB', hB.convex_measure_eq_lem_828 hB' hC', hA.convex_measure_eq_lem_828 hA' hC']
  linarith

theorem abelian_heights_le_of_val_lem_8 (hA : ConvexMeasureNs1172 A C A') (hB : ConvexMeasureNs1172 B C B') (hAB : ConvexMeasureNs92 A B) (h : Le A' B') : Le A B := by
  have hC : ConvexMeasureNs92 C A := hA.1.symm
  refine abs_eq_lem_966 hAB ?_
  rw [← convex_measure_eq_lem_2736 hB hA hAB.symm, convex_measure_eq_lem_5312 h (convex_measure_eq_lem_3800 hA) (hB.convex_measure_eq_lem_100 hAB.symm hC), hB.convex_measure_eq_lem_828 hAB.symm hC,
    hA.convex_measure_eq_lem_828 A.matrix_linear_eq_lem_12230 hC]
  linarith

theorem convex_measure_prop_lem_264 (h_le_hyp_11758 : Le A L) (hAB : ConvexMeasureNs92 A B) (hB : ConvexMeasureNs92 B L)
    (h : IsZmodLePred2 B A L ≤ (convex_measure_eq_lem_828 B L - convex_measure_eq_lem_828 A L) / 2) : Le A B := by
  have hA := h_le_hyp_11758.convex_measure_eq_lem_100
  obtain ⟨D, hD⟩ := h_le_hyp_11758
  have hBD : ConvexMeasureNs92 B D := (hD.convex_measure_eq_lem_5748 hAB hB.symm).symm
  have hDL : ConvexMeasureNs92 D L := (convex_measure_eq_lem_1020 hD).symm
  refine abelian_heights_le_of_val_lem_8 hD (convex_measure_eq_lem_3594 hBD) hAB (abs_eq_lem_966 ((convex_measure_eq_lem_3594 hBD).convex_measure_eq_lem_100 hB hDL).symm ?_)
  rw [convex_measure_eq_lem_2736 (convex_measure_eq_lem_3594 hBD) hD hAB.symm, (convex_measure_eq_lem_3594 hBD).convex_measure_eq_lem_828 hB hDL]
  linarith [hD.convex_measure_eq_lem_828 hA hDL]

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
