module

public import Proofs.Measure.MeasureZmodPrimeEq8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_6479
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {A B C A' B' G L Y : AuxNs112 a}

theorem of_nnreal_lem_451 (h : AuxNs415 A B) (s : ℝ≥0) : AuxNs415 (s • A) B := by
  simpa only [AuxNs112.nnreal_eq_lem] using h.smul s 1

theorem of_nnreal_lem_12 (h : AuxNs415 A B) (s : ℝ≥0) : AuxNs415 A (s • B) := by
  simpa only [AuxNs112.nnreal_eq_lem] using h.smul 1 s

theorem eq_of_nnreal_lem_6 {s : ℝ≥0} (hs : s ≠ 0) (A : AuxNs112 a) : s⁻¹ • s • A = A := by
  rw [AuxNs112.eq_of_nnreal_lem_3, inv_mul_cancel₀ hs, AuxNs112.nnreal_eq_lem]

theorem eq_of_nnreal_lem_4 {s : ℝ≥0} (hs : s ≠ 0) (A : AuxNs112 a) : s • s⁻¹ • A = A := by
  rw [AuxNs112.eq_of_nnreal_lem_3, mul_inv_cancel₀ hs, AuxNs112.nnreal_eq_lem]

theorem of_nnreal_lem_259 {s : ℝ≥0} (hs : s ≠ 0) (h : AuxNs415 (s • A) B) : AuxNs415 A B := by
  simpa only [eq_of_nnreal_lem_6 hs] using of_nnreal_lem_451 h s⁻¹

theorem aux_lem_17036 (h : AuxNs3724 A B C) : AuxNs415 C A := h.aux_sym_258 A.aux_sym_9629 h.1.symm

theorem aux_lem_4233 (h : AuxNs3724 A B C) : AuxNs415 C B := h.aux_sym_258 h.1 B.aux_sym_9629

theorem aux_lem_4979 (h : AuxNs3724 A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem aux_sym_7147 {c : ℝ≥0} (h : Le G (c • L)) : AuxNs415 G L := by
  by_cases hc : c = 0
  · subst hc
    have h₁ : aux_sym_1324 G G ≤ 0 := by
      simpa [eq_of_nnreal_lem_153] using h.aux_le_lem_823 G.aux_sym_9629 h.aux_sym_258.symm
    have h₂ : aux_sym_2804 (G.f 0) = 0 := by
      rw [aux_lem_31733] at h₁
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
    have h₃ : aux_sym_2804 (G.h 0) = 0 := by rw [G.aux_eq_lem_15784 (aux_lem_23404 0), h₂]
    refine (L.aux_sym_9629.smul 0 1).congr ⟨?_, ?_⟩ ⟨by simp, by simp⟩
    · rw [aux_iff_lem_479.1 h₂]; simp
    · rw [aux_iff_lem_479.1 h₃]; simp
  · exact (of_nnreal_lem_259 hc h.aux_sym_258.symm).symm

theorem aux_eq_lem_11770 (h : Le A B) (hA : AuxNs415 A Y) (hB : AuxNs415 B Y) : aux_sym_2739 B A Y = (aux_sym_1324 B Y - aux_sym_1324 A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have h_step_3358 : AuxNs415 D Y := hD.aux_lem_25335 hA hB
  rw [aux_eq_lem_13723 hD h_step_3358, hD.aux_sym_1324 hA h_step_3358]
  ring

theorem eq_of_nnreal_lem_93 (h : AuxNs415 L Y) (s t : ℝ≥0) : aux_sym_2739 (s • L) (t • L) Y = |(s : ℝ) - t| * aux_sym_1324 L Y / 2 := by
  wlog hst : t ≤ s generalizing s t
  · rw [aux_eq_lem_5881, this t s (le_of_not_ge hst), abs_sub_comm]
  rw [aux_eq_lem_11770 (aux_lem_6993 L hst) (of_nnreal_lem_451 h t) (of_nnreal_lem_451 h s), eq_of_nnreal_lem_153, eq_of_nnreal_lem_153,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  ring

theorem eq_of_nnreal_lem_455 (s : ℝ≥0) (A B Y : AuxNs112 a) : aux_sym_2739 (s • A) (s • B) Y = s * aux_sym_2739 A B Y := by
  simpa only [AuxNs112.nnreal_eq_lem, NNReal.coe_one, mul_one] using eq_of_nnreal_lem_287 s 1 A B Y

theorem eq_of_nnreal_lem_169 (t : ℝ≥0) (A B Y : AuxNs112 a) : aux_sym_2739 A B (t • Y) = t * aux_sym_2739 A B Y := by
  simpa only [AuxNs112.nnreal_eq_lem, NNReal.coe_one, one_mul] using eq_of_nnreal_lem_287 1 t A B Y

theorem aux_le_lem_3328 (hAB : AuxNs415 A B) (hBC : AuxNs415 B C) (hAC : AuxNs415 A C) (Y : AuxNs112 a) :
    aux_sym_2739 A C Y ≤ aux_sym_2739 A B Y + aux_sym_2739 B C Y := by
  rw [← aux_eq_lem_5922 (aux_lem_16033 hAB) (aux_lem_16033 hBC.symm) hAC]
  exact aux_le_lem_4097 (aux_lem_16033 hAB) (aux_lem_16033 hBC.symm).symm hAB hAC B.aux_sym_9629 hBC Y

theorem aux_lem_398 (hA : AuxNs3724 A C A') (hB : AuxNs3724 B C B') (h : Le A B) : Le A' B' := by
  have hAB := h.aux_sym_258
  have hA' : AuxNs415 A A' := (aux_lem_17036 hA).symm
  have hB' : AuxNs415 B A' := (hA.aux_sym_258 hAB hB.1.symm).symm
  have hC' : AuxNs415 C A' := (aux_lem_4233 hA).symm
  refine aux_lem_21104 (hB.aux_sym_258 hB' hC').symm ?_
  rw [aux_eq_lem_5922 hB hA hAB.symm, aux_eq_lem_11770 h hA' hB', hB.aux_sym_1324 hB' hC', hA.aux_sym_1324 hA' hC']
  linarith

theorem aux_lem_31067 (hA : AuxNs3724 A C A') (hB : AuxNs3724 B C B') (hAB : AuxNs415 A B) (h : Le A' B') : Le A B := by
  have hC : AuxNs415 C A := hA.1.symm
  refine aux_lem_21104 hAB ?_
  rw [← aux_eq_lem_5922 hB hA hAB.symm, aux_eq_lem_11770 h (aux_lem_17036 hA) (hB.aux_sym_258 hAB.symm hC), hB.aux_sym_1324 hAB.symm hC,
    hA.aux_sym_1324 A.aux_sym_9629 hC]
  linarith

theorem aux_sym_1685 (h_step_42221 : Le A L) (hAB : AuxNs415 A B) (hB : AuxNs415 B L)
    (h : aux_sym_2739 B A L ≤ (aux_sym_1324 B L - aux_sym_1324 A L) / 2) : Le A B := by
  have hA := h_step_42221.aux_sym_258
  obtain ⟨D, hD⟩ := h_step_42221
  have hBD : AuxNs415 B D := (hD.aux_lem_25335 hAB hB.symm).symm
  have hDL : AuxNs415 D L := (aux_lem_4233 hD).symm
  refine aux_lem_31067 hD (aux_lem_16033 hBD) hAB (aux_lem_21104 ((aux_lem_16033 hBD).aux_sym_258 hB hDL).symm ?_)
  rw [aux_eq_lem_5922 (aux_lem_16033 hBD) hD hAB.symm, (aux_lem_16033 hBD).aux_sym_1324 hB hDL]
  linarith [hD.aux_sym_1324 hA hDL]

end aux_sym_4249.aux_sym_1256.aux_sym_6479
