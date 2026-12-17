module

public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureMatrixDetEqZero5
public import Proofs.Measure.MeasureMatrixDet24
public import Proofs.General.AuxEqLemmas43
public import Proofs.Matrix.MatrixLogNnreal
public import Proofs.Measure.MeasureIntegralPolyEq3
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasurePolyDet3
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.Measure.MeasureMatrixDet33
public import Proofs.Metric.DistNnrealEq8
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureIntegralFilterMem
public import Proofs.Measure.MeasureIntegrableIntegralLe42
public import Proofs.Measure.MeasurableMeasureIntegrableLe61
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasureFilterEnnrealLe7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs6590

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem nnreal_eq_lem_15 {A : aux_sym_279} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : aux_sym_740 u (R / t)) : (t • u).aux_decl_133 (R : ℝ≥0) = t • u := by
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ aux_sym_9449, neg_mul, div_mul_cancel₀ _ aux_sym_9449.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) aux_sym_9449

theorem dist_nnreal_le_lem_13 {A : aux_sym_279} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : aux_sym_740 u (R / t)) (hud : dist u x ≤ o) : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [nnreal_eq_lem_15 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle ((t • x).aux_decl_133 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (t • u) (t • x)]

theorem dist_le_lem_372 {A : aux_sym_279} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : aux_sym_740 u (R / t)) (hud : dist u x ≤ o) :
    dist (aux_sym_10033.aux_decl_664 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := aux_eq_lem_4943 A
  have aux_sym_3783 : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R (t • x)) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • x).aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 := dist_nnreal_le_lem_13 ht hu hud
  have h3 := dist_triangle (aux_sym_10033.aux_decl_664 R (t • x)) ((t • x).aux_decl_133 (R : ℝ≥0)) (t • x)
  linarith [dist_comm (aux_sym_10033.aux_decl_664 R (t • x)) ((t • x).aux_decl_133 (R : ℝ≥0))]

theorem dist_le_of_nnreal_lem_73 (w : aux_sym_9833.AuxNs1686) {x u : w.A.M.F} (hx0 : x.aux_sym_181 = 0) {t : ℝ≥0} (ht : 0 < t)
    {R : ℕ} {o e G D : ℝ} (hu : aux_sym_740 u (R / t)) (hud : dist u x ≤ o) (ha : w.aux_sym_49 x G D e) :
    ∃ aux_sym_5312 : w.A.M.F, w.A.AuxNs1526 aux_sym_5312 ∧ aux_sym_10033.AuxNs2652 aux_sym_5312 (2 * R + 2) ∧ w.d.D aux_sym_5312 ≤ t * D ∧
      dist aux_sym_5312 (t • x) ≤ 2 + 2 * (t * e) + 4 * (t * o) := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  obtain ⟨a, h_step_19706, hae⟩ := ha
  have aux_sym_7163 := IsRat.smul w.aux_sym_8186 h_step_19706 t
  have hc := IsRat.aux_decl_133 w.aux_sym_8186 aux_sym_7163 (R : ℝ≥0)
  set y := (t • a).aux_decl_133 (R : ℝ≥0) with hy
  have h_step_18626 : |y.aux_sym_181| ≤ R := by
    have h1 := aux_sym_6440.aux_le_lem_4862 hm y
    have h2 := aux_sym_6440.AuxNs381.aux_sym_9458 (aux_sym_6440.of_nnreal_lem_371 (t • a) (R : ℝ≥0)) (by positivity) hm.le
    simp only [NNReal.coe_natCast] at h2
    linarith
  have hc' : IsRat w.d y.aux_sym_2728 (2 * R) (t * D) := hc.mono (by simp only [NNReal.coe_natCast]; linarith)
    (by simp)
  obtain ⟨aux_sym_5312, h_step_44836, h_step_25219, h_step_37703, h_step_246, -⟩ :=
    IsRat.aux_decl_82 w.aux_sym_8186 hc' (δ := 1) (R' := ((2 * R + 2 : ℕ) : ℝ)) one_pos (by push_cast; linarith)
  have hint : aux_sym_10033.AuxNs2652 aux_sym_5312 (2 * R + 2) := by
    obtain ⟨hs, hr⟩ := h_step_25219
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 (((2 * R + 2 : ℕ) : ℝ) + 1) (by linarith)
  refine ⟨aux_sym_5312, h_step_44836, hint, h_step_37703, ?_⟩
  have hyx : dist y (t • x) ≤ t * e + 2 * (t * o) := by
    have h1 : dist y ((t • x).aux_decl_133 (R : ℝ≥0)) ≤ dist (t • a) (t • x) :=
      by simpa using (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • a) (t • x)
    have h2 : dist (t • a) (t • x) ≤ t * e := by
      rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
      exact mul_le_mul_of_nonneg_left hae t.2
    have h3 := dist_nnreal_le_lem_13 ht hu hud
    linarith [dist_triangle y ((t • x).aux_decl_133 (R : ℝ≥0)) (t • x)]
  have h_step_43312 : (t • x).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hx0, mul_zero]
  have hyc : dist y y.aux_sym_2728 ≤ |y.aux_sym_181| := by
    have h1 := aux_sym_6440.dist_eq_lem_100 hm y y.aux_sym_2728
    rw [aux_sym_6440.aux_eq_lem_9342 hm, aux_sym_6440.aux_eq_zero_lem_991 hm, dist_self, sub_zero] at h1
    have h2 : dist y y.aux_sym_2728 ^ 2 ≤ |y.aux_sym_181| ^ 2 := by rw [h1, sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 h2
  have h_step_50446 : |y.aux_sym_181| ≤ dist y (t • x) := by
    have := aux_sym_6440.dist_le_lem_339 hm y (t • x)
    rwa [h_step_43312, sub_zero] at this
  have := dist_triangle aux_sym_5312 y.aux_sym_2728 (t • x)
  have := dist_triangle y.aux_sym_2728 y (t • x)
  linarith [dist_comm y y.aux_sym_2728]

end aux_sym_10207.AuxNs6590
