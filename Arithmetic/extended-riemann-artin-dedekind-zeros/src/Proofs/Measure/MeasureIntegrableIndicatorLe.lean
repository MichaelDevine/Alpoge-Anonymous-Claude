module

public import Proofs.Polynomial.PolyMatrixFinset11
public import Proofs.Measure.MeasureMatrixTendsto14

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs6776.MeasureIntegrableNs38

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 aux_sym_10020

theorem aux_le_lem_2178 {A : aux_sym_279} {z : A.M.F} {R : ℕ} (hz : AuxNs2652 z R) :
    aux_sym_3844.aux_sym_6360 (z.step 1) + 1 - aux_sym_3844.aux_sym_6360 (z.step 0) ≤ aux_sym_2804 z ^ 2 := by
  classical
  obtain ⟨hc, -, -⟩ := hz
  have aux_sym_1515 : ∀ S : A.M.Sub Unit, aux_sym_4249.val S = aux_sym_3844.aux_sym_6360 S := fun S => aux_sym_3844.aux_eq_lem_4150 S
  have h_step_42243 : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := by
    rw [aux_sym_4249.aux_sym_127, aux_sym_1515, AuxNs1252.aux_eq_lem_930 A Unit]
    simp
  have h1 : aux_sym_3844.aux_sym_6360 (z.step 1) = z.aux_decl_3.real (Set.Ici 1) := by
    rw [aux_sym_6440.aux_eq_lem_3850, aux_sym_1515]
  have h0 : ∀ ε : ℝ, 0 < ε → ε < 1 → 1 - aux_sym_3844.aux_sym_6360 (z.step 0) = z.aux_decl_3.real (Set.Iio (-1 + ε)) := by
    intro ε hε hε'
    have hce : ⌈(-1 + ε : ℝ)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [aux_sym_6440.aux_eq_lem_10225, h_step_42243, hc (-1 + ε), hce, Int.cast_zero, aux_sym_1515]
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.aux_decl_3 := (aux_sym_6440.aux_lem_10232 z).integrable_sq
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      z.aux_decl_3.real (Set.Ici 1) + (1 - ε) ^ 2 * z.aux_decl_3.real (Set.Iio (-1 + ε)) ≤ aux_sym_2804 z ^ 2 := by
    intro ε hε hε'
    rw [aux_sym_6440.integral_eq_lem_94]
    have hI1 : MeasureTheory.Integrable ((Set.Ici (1 : ℝ)).indicator (1 : ℝ → ℝ)) z.aux_decl_3 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (-1 + ε)).indicator (1 : ℝ → ℝ)) z.aux_decl_3 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [← MeasureTheory.integral_indicator_one measurableSet_Ici,
      ← MeasureTheory.integral_indicator_one measurableSet_Iio, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add hI1 (hI2.const_mul _)]
    refine MeasureTheory.integral_mono (hI1.add (hI2.const_mul _)) hsq fun a => ?_
    simp only [Set.indicator, Pi.one_apply, Set.mem_Ici, Set.mem_Iio]
    split_ifs with ha hb hb
    · linarith
    · nlinarith
    · nlinarith
    · nlinarith [sq_nonneg a]
  have hB : 0 ≤ 1 - aux_sym_3844.aux_sym_6360 (z.step 0) := by
    rw [h0 (1 / 2) (by norm_num) (by norm_num)]
    exact MeasureTheory.measureReal_nonneg
  rw [h1]
  set B := 1 - aux_sym_3844.aux_sym_6360 (z.step 0) with h_step_18648
  by_contra hlt
  push Not at hlt
  set δ := z.aux_decl_3.real (Set.Ici 1) + B - aux_sym_2804 z ^ 2 with hδ
  have aux_sym_6035 : 0 < δ := by
    rw [hδ]
    linarith
  set ε := min (1 / 2 : ℝ) (δ / (4 * (B + 1))) with h_step_14735
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos aux_sym_6035 (by linarith))
  have aux_sym_3785 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h_step_47461 : ε * (B + 1) ≤ δ / 4 := by
    have := min_le_right (1 / 2 : ℝ) (δ / (4 * (B + 1)))
    rw [← h_step_14735] at this
    calc ε * (B + 1) ≤ δ / (4 * (B + 1)) * (B + 1) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = δ / 4 := by field_simp
  have hk := key ε hε0 aux_sym_3785
  rw [← h0 ε hε0 aux_sym_3785] at hk
  have h_step_32431 : (1 - 2 * ε) * B ≤ (1 - ε) ^ 2 * B := by nlinarith [mul_nonneg (sq_nonneg ε) hB]
  nlinarith

end aux_sym_10207.aux_sym_4778.AuxNs6776.MeasureIntegrableNs38
