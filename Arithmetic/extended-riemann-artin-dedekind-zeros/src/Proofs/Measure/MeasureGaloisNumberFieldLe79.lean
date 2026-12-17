module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureIntegrableGalois
public import Proofs.Measure.MeasureIntegrableGaloisEq
public import Proofs.Galois.GaloisNumberFieldDist16
public import Proofs.Measure.MeasureIntegralFilterMem
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3919

theorem dist_log_le_lem_17 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {y z h_step_33912 h_step_44783 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : AuxNs3846 (h_step_33912 ⊞₂ h_step_44783))
    (hd₁ : dist y h_step_33912 ≤ ε₁) (hd₂ : dist z h_step_44783 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.aux_sym_9065 * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.aux_sym_9065 * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      aux_sym_2804 (aux_sym_10645 u) ≤ δ ∧ dist u (h_step_33912 ⊞₂ h_step_44783) ≤ 4 * (w.aux_sym_9065 + 1) * (ε₁ + ε₂ + 5 * δ) := by
  classical
  have hm := aux_sym_9833.Field.MeasureIntegrableNs25.aux_sym_1852 w.toExt
  have h_step_12408 : 0 ≤ R₁ + R₂ := by linarith
  set R : ℝ := R₁ + R₂ with h_step_40938
  have h_step_8789 : 0 < R := by linarith
  have hq : 0 ≤ 4 * δ / R := by positivity
  have hc0 : 0 ≤ 1 - 4 * δ / R := by
    rw [sub_nonneg, div_le_one h_step_8789]; linarith
  set c : ℝ≥0 := ⟨1 - 4 * δ / R, hc0⟩ with h_step_47321
  have h_step_8070 : (c : ℝ) = 1 - 4 * δ / R := rfl
  have hc1 : (c : ℝ) ≤ 1 := by rw [h_step_8070]; linarith
  have hcR : (c : ℝ) * R₁ + c * R₂ = R - 4 * δ := by
    rw [← mul_add, h_step_8070, ← h_step_40938]; field_simp
  have hB₁ : 0 ≤ B₁ := (aux_sym_9833.Field.Ext.aux_sym_5700 w.toExt hy.fin).trans hy.ht
  have hB₂ : 0 ≤ B₂ := (aux_sym_9833.Field.Ext.aux_sym_5700 w.toExt hz.fin).trans hz.ht
  have habs : |(c : ℝ) - ((1 : ℝ≥0) : ℝ)| = 4 * δ / R := by
    rw [h_step_8070, NNReal.coe_one, show 1 - 4 * δ / R - 1 = -(4 * δ / R) by ring, abs_neg, abs_of_nonneg hq]
  have hdy : dist (c • y) y ≤ 4 * δ / R * R₁ := by
    have e := aux_sym_10020.dist_nnreal_fld c 1 y
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist y 0 ≤ R₁ := (hy.range.aux_sym_9458 hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have h_step_24935 : dist (c • z) z ≤ 4 * δ / R * R₂ := by
    have e := aux_sym_10020.dist_nnreal_fld c 1 z
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist z 0 ≤ R₂ := (hz.range.aux_sym_9458 hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have hsum : 4 * δ / R * R₁ + 4 * δ / R * R₂ = 4 * δ := by
    rw [← mul_add, ← h_step_40938]; field_simp
  have hy₁ := hy.smul c
  have hz₁ := hz.smul c
  have h_step_48793 : (c : ℝ) * R₁ ≤ R₁ := mul_le_of_le_one_left (by linarith) hc1
  have h_step_44181 : (c : ℝ) * R₂ ≤ R₂ := mul_le_of_le_one_left (by linarith) hc1
  have hS1 : (c : ℝ) * R₁ + 2 * δ ≤ R + 1 := by linarith
  have hS2 : (c : ℝ) * R₂ + 2 * δ ≤ R + 1 := by linarith
  obtain ⟨y', z', f, h1, h2, h3, h4, h5, -⟩ :=
    aux_sym_9833.Field.AuxStruct6.dist_log_le_lem_22 w.toAuxStruct6 w.fld_2853.box hy₁ hz₁ hδ hS1 hS2
  set x : w.W.M.F := y' ⊞₂ z' with h_step_5469
  have h_step_28654 : |y'.aux_sym_181| ≤ 2 * δ := by
    have e := aux_sym_4249.aux_sym_6440.dist_le_lem_339 hm y' (c • y)
    rw [aux_sym_4249.aux_sym_6440.aux_sym_1080, hy.mean, mul_zero, sub_zero] at e
    exact e.trans h1
  have h_step_51707 : |z'.aux_sym_181| ≤ 2 * δ := by
    have e := aux_sym_4249.aux_sym_6440.dist_le_lem_339 hm z' (c • z)
    rw [aux_sym_4249.aux_sym_6440.aux_sym_1080, hz.mean, mul_zero, sub_zero] at e
    exact e.trans h2
  have h_step_54988 : |x.aux_sym_181| ≤ 4 * δ := by
    rw [h_step_5469, aux_sym_4249.aux_sym_6440.aux_eq_lem_2289]
    exact (abs_add_le _ _).trans (by linarith)
  have hu := aux_sym_9833.Field.Ext.IsRat.aux_sym_2728 h3 h4
  have h_step_30259 : (c : ℝ) * B₁ + c * B₂ ≤ B₁ + B₂ := by
    have := mul_le_of_le_one_left hB₁ hc1
    have := mul_le_of_le_one_left hB₂ hc1
    linarith
  have hu' : w.IsRat x.aux_sym_2728 (R + 1) (B₁ + B₂ + w.aux_sym_9065 * (R + 1) * Real.log (2 * (R + 1) / δ)) :=
    hu.mono (by linarith) (h5.trans (by linarith))
  have h_step_3558 : dist x.aux_sym_2728 x ≤ 4 * δ := by
    have e := aux_sym_4249.aux_sym_6440.dist_eq_lem_100 hm x.aux_sym_2728 x
    rw [aux_sym_4249.aux_sym_6440.aux_eq_lem_9342 hm, dist_self, aux_sym_4249.aux_sym_6440.aux_eq_zero_lem_991 hm] at e
    have hsq : dist x.aux_sym_2728 x ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [e]
      have := abs_le.mp h_step_54988
      nlinarith
    nlinarith [dist_nonneg (x := x.aux_sym_2728) (y := x)]
  have hdx : dist x (h_step_33912 ⊞₂ h_step_44783) ≤ ε₁ + ε₂ + 8 * δ := by
    have hb := aux_sym_4249.aux_sym_10020.AuxNs3948.dist_lem_19 y' z' h_step_33912 h_step_44783
    have t1 := dist_triangle y' (c • y) h_step_33912
    have t2 := dist_triangle (c • y) y h_step_33912
    have aux_sym_9222 := dist_triangle z' (c • z) h_step_44783
    have aux_sym_8421 := dist_triangle (c • z) z h_step_44783
    linarith
  have hε' : dist x.aux_sym_2728 (h_step_33912 ⊞₂ h_step_44783) ≤ ε₁ + ε₂ + 12 * δ :=
    (dist_triangle _ x _).trans (by linarith)
  obtain ⟨u, h_step_1129, hud, aux_sym_10764⟩ :=
    aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs7.dist_log_le_lem_28 w hN ⟨x.aux_sym_2728, hu', hε'⟩ (by linarith) hδ (by linarith)
  refine ⟨u, h_step_1129.mono le_rfl (le_of_eq (by ring)), aux_sym_10764, hud.trans ?_⟩
  have aux_sym_10160 : (1 : ℝ) ≤ w.aux_sym_9065 + 1 := by linarith [w.fld_2853.hundred]
  have hε₁ : 0 ≤ ε₁ := (dist_nonneg).trans hd₁
  have hε₂ : 0 ≤ ε₂ := (dist_nonneg).trans hd₂
  have k := mul_le_mul_of_nonneg_right aux_sym_10160 (show 0 ≤ 3 * ε₁ + 3 * ε₂ + 8 * δ by linarith)
  nlinarith

end AuxNs3919

end aux_sym_10207
