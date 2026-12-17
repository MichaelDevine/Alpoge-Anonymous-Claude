module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureFilterDistExists3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace aux_sym_10207.MeasureGaloisNs121
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_lem_6 (w : AuxNs305.AuxNs1686 L) {Γ : Type} {Y : aux_sym_1797 → Γ} (hY : Loc Y) {T : ℝ} (hT : 10 ^ 8 ≤ T)
    (hH : aux_sym_4249.aux_sym_1256.H Y ≤ T ^ (1 / 4 : ℝ)) : aux_sym_7723 w.toExt (Real.sqrt T) (T ^ 3)⁻¹ (aux_sym_9505 w.W Y) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  let a : ℝ≥0 := ⟨Real.sqrt T, Real.sqrt_nonneg T⟩
  have ha0 : 0 < a := by
    change (0 : ℝ) < Real.sqrt T
    exact Real.sqrt_pos.mpr aux_sym_4786
  have h_step_22780 : (a : ℝ) ^ 2 = T := Real.sq_sqrt aux_sym_4786.le
  refine ⟨(aux_sym_9505 w.W Y).aux_decl_133 a, of_nnreal_lem_88 a _, ?_⟩
  have hd := AuxNs3858.dist_of_nnreal_lem_2 (aux_lem_14879 (W := w.W) hY) (le_refl (aux_sym_2804 (aux_sym_9505 w.W Y))) ha0 (k := 20) (by norm_num)
  have hn : aux_sym_2804 (aux_sym_9505 w.W Y) ^ 2 = aux_sym_4249.aux_sym_1256.H Y := aux_eq_lem_12804 hY
  rw [h_step_22780, hn] at hd
  set u := T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_14865 : u ^ 4 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_47965 : (100 : ℝ) ≤ u := by
    have h4 : (100 : ℝ) ^ 4 ≤ u ^ 4 := by rw [h_step_14865]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0.le (by norm_num)).mp h4
  set v := u⁻¹ with aux_sym_6589
  have aux_sym_10642 : 0 < v := inv_pos.mpr hu0
  have huv : u * v = 1 := mul_inv_cancel₀ hu0.ne'
  have h_step_40952 : v ≤ 1 / 100 := by
    rw [aux_sym_6589, one_div]
    exact inv_anti₀ (by norm_num) h_step_47965
  have h_step_8519 : 0 ≤ aux_sym_4249.aux_sym_1256.H Y := by rw [← hn]; positivity
  set q := 2 * ((20 : ℕ) : ℝ) * aux_sym_4249.aux_sym_1256.H Y / T with hq
  have aux_sym_2439 : 0 ≤ q := by rw [hq]; positivity
  have hqv : q ≤ 40 * v ^ 3 := by
    rw [hq, ← h_step_14865, div_le_iff₀ (by positivity)]
    have : 40 * v ^ 3 * u ^ 4 = 40 * u * (u * v) ^ 3 := by ring
    rw [this, huv]
    push_cast
    nlinarith
  have h_step_6767 : q ^ 20 ≤ (40 * v ^ 3) ^ 20 := pow_le_pow_left₀ aux_sym_2439 hqv 20
  have hsq : dist (aux_sym_9505 w.W Y) ((aux_sym_9505 w.W Y).aux_decl_133 a) ^ 2 ≤ ((T ^ 3)⁻¹) ^ 2 := by
    have h_step_52567 : (T ^ 3)⁻¹ = v ^ 12 := by
      rw [← h_step_14865, aux_sym_6589]
      ring
    have h_step_7688 : T * q ^ 20 ≤ v ^ 24 := by
      calc T * q ^ 20 ≤ u ^ 4 * (40 * v ^ 3) ^ 20 := by
              rw [← h_step_14865]; exact mul_le_mul_of_nonneg_left h_step_6767 (by positivity)
        _ = (u * v) ^ 4 * (40 ^ 20 * v ^ 32) * v ^ 24 := by ring
        _ ≤ 1 * 1 * v ^ 24 := by
              rw [huv, one_pow]
              gcongr
              calc (40 : ℝ) ^ 20 * v ^ 32 ≤ 40 ^ 20 * (1 / 100) ^ 32 := by gcongr
                _ ≤ 1 := by norm_num
        _ = v ^ 24 := by ring
    rw [h_step_52567]
    calc dist (aux_sym_9505 w.W Y) ((aux_sym_9505 w.W Y).aux_decl_133 a) ^ 2 ≤ T * q ^ 20 := hd
      _ ≤ v ^ 24 := h_step_7688
      _ = (v ^ 12) ^ 2 := by ring
  have hpos : 0 ≤ (T ^ 3)⁻¹ := by positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hpos (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

end aux_sym_10207.MeasureGaloisNs121

end
