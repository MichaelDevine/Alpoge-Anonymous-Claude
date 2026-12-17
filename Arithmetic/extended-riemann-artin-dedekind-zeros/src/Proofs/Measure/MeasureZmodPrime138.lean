module

public import Proofs.Measure.MeasureZmodPrimeEq33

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
  simpa only [aux_sym_6479.eq_of_nnreal_lem_6 hs] using of_nnreal_lem_451 h s⁻¹

theorem aux_lem_17036 (h : AuxNs3724 A B C) : AuxNs415 C A := (Le.aux_sym_258 ⟨B, h⟩).symm

theorem aux_lem_4233 (h : AuxNs3724 A B C) : AuxNs415 C B := (Le.aux_sym_258 ⟨A, h.symm⟩).symm

theorem aux_lem_4979 (h : AuxNs3724 A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem aux_sym_7147 {c : ℝ≥0} (h : Le G (c • L)) : AuxNs415 G L := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨D, hD⟩ := h
    have h_step_30293 : AuxNs415 D G := hD.1.symm
    have hsum := hD.aux_sym_1324 G.aux_sym_9629 h_step_30293
    rw [eq_of_nnreal_lem_153, NNReal.coe_zero, zero_mul, aux_lem_31733] at hsum
    have hf : aux_sym_2804 (G.f 0) = 0 := (pow_eq_zero_iff two_ne_zero).1
      (by linarith [sq_nonneg (aux_sym_2804 (G.f 0)), h_step_30293.aux_le_lem_2133])
    have hh : aux_sym_2804 (G.h 0) = 0 := (G.aux_eq_lem_15784 (aux_lem_23404 0)).trans hf
    exact (of_nnreal_lem_451 L.aux_sym_9629 0).congr
      ⟨by simp [aux_sym_10020.aux_iff_lem_479.1 hf], by simp [aux_sym_10020.aux_iff_lem_479.1 hh]⟩ ⟨rfl, rfl⟩
  · simpa only [aux_sym_6479.eq_of_nnreal_lem_6 hc] using of_nnreal_lem_12 h.aux_sym_258 c⁻¹

theorem aux_eq_lem_11770 (h : Le A B) (hA : AuxNs415 A Y) (hB : AuxNs415 B Y) :
    aux_sym_2739 B A Y = (aux_sym_1324 B Y - aux_sym_1324 A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have h_step_3358 := hD.aux_lem_25335 hA hB
  rw [aux_eq_lem_13723 hD h_step_3358, hD.aux_sym_1324 hA h_step_3358]
  ring

theorem eq_of_nnreal_lem_93 (h : AuxNs415 L Y) (s t : ℝ≥0) :
    aux_sym_2739 (s • L) (t • L) Y = |(s : ℝ) - t| * aux_sym_1324 L Y / 2 := by
  wlog aux_sym_1270 : t ≤ s generalizing s t
  · rw [aux_eq_lem_5881, this t s (le_of_not_ge aux_sym_1270), abs_sub_comm]
  have hsum := of_nnreal_lem_29 L t (s - t)
  rw [add_tsub_cancel_of_le aux_sym_1270] at hsum
  rw [aux_eq_lem_13723 hsum (of_nnreal_lem_451 h _), eq_of_nnreal_lem_153, NNReal.coe_sub aux_sym_1270,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 aux_sym_1270))]

theorem eq_of_nnreal_lem_455 (s : ℝ≥0) (A B Y : AuxNs112 a) : aux_sym_2739 (s • A) (s • B) Y = s * aux_sym_2739 A B Y := by
  simpa [AuxNs112.nnreal_eq_lem] using eq_of_nnreal_lem_287 s 1 A B Y

theorem eq_of_nnreal_lem_169 (t : ℝ≥0) (A B Y : AuxNs112 a) : aux_sym_2739 A B (t • Y) = t * aux_sym_2739 A B Y := by
  simpa [AuxNs112.nnreal_eq_lem] using eq_of_nnreal_lem_287 1 t A B Y

theorem aux_le_lem_3328 (hAB : AuxNs415 A B) (hBC : AuxNs415 B C) (hAC : AuxNs415 A C) (Y : AuxNs112 a) :
    aux_sym_2739 A C Y ≤ aux_sym_2739 A B Y + aux_sym_2739 B C Y :=
  (aux_eq_lem_5922 (aux_lem_16033 hAB) (aux_lem_16033 hBC).symm hAC Y).symm.trans_le
    (aux_le_lem_4097 (aux_lem_16033 hAB) (aux_lem_16033 hBC) hAB hAC B.aux_sym_9629 hBC Y)

theorem aux_lem_398 (hA : AuxNs3724 A C A') (hB : AuxNs3724 B C B') (h : Le A B) : Le A' B' := by
  have h_step_10589 : AuxNs415 A A' := (aux_lem_17036 hA).symm; have h_step_37107 := (aux_lem_4233 hA).symm
  have h_step_46603 : AuxNs415 B A' := (hA.aux_sym_258 h.aux_sym_258 hB.1.symm).symm
  refine aux_lem_21104 (hB.aux_sym_258 h_step_46603 h_step_37107).symm ?_
  rw [aux_eq_lem_5922 hB hA h.aux_sym_258.symm, aux_eq_lem_11770 h h_step_10589 h_step_46603, hB.aux_sym_1324 h_step_46603 h_step_37107, hA.aux_sym_1324 h_step_10589 h_step_37107]
  linarith

theorem aux_lem_31067 (hA : AuxNs3724 A C A') (hB : AuxNs3724 B C B') (hAB : AuxNs415 A B) (h : Le A' B') :
    Le A B := by
  have hCA : AuxNs415 C A := hA.1.symm
  refine aux_lem_21104 hAB ?_
  rw [← aux_eq_lem_5922 hB hA hAB.symm, aux_eq_lem_11770 h (aux_lem_17036 hA) (hB.aux_sym_258 hAB.symm hCA),
    hB.aux_sym_1324 hAB.symm hCA, hA.aux_sym_1324 A.aux_sym_9629 hCA]
  linarith

theorem aux_sym_1685 (h_step_42221 : Le A L) (hAB : AuxNs415 A B) (hB : AuxNs415 B L)
    (h : aux_sym_2739 B A L ≤ (aux_sym_1324 B L - aux_sym_1324 A L) / 2) : Le A B := by
  obtain ⟨D, hD⟩ := h_step_42221
  have hDL : AuxNs415 D L := (aux_lem_4233 hD).symm
  have hB' := aux_lem_16033 (hD.aux_lem_25335 hAB hB.symm).symm
  refine aux_lem_31067 hD hB' hAB (aux_lem_21104 (hB'.aux_sym_258 hB hDL).symm ?_)
  rw [aux_eq_lem_5922 hB' hD hAB.symm, hB'.aux_sym_1324 hB hDL, hD.aux_sym_1324 (aux_lem_17036 hD).symm hDL]
  linarith

end aux_sym_4249.aux_sym_1256.aux_sym_6479
