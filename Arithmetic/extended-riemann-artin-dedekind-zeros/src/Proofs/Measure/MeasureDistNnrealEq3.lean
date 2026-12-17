module
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureDistLogLe14
import Proofs.Measure.MeasureMatrixDet24
import Proofs.Metric.DistSqrtNnrealLe
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs6573

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

private theorem nnreal_eq_lem_48 {w : aux_sym_9833.AuxNs1686} {u : w.A.M.F} {R : ℕ} (hu : aux_sym_740 u (R : ℝ)) :
    u.aux_decl_133 (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_6440.aux_sym_7525]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

private theorem dist_le_lem_22 {w : aux_sym_9833.AuxNs1686} {u x : w.A.M.F} {R : ℕ} (hu : aux_sym_10033.AuxNs2652 u R) {e : ℝ}
    (h_step_54074 : dist u x ≤ e) : dist u (aux_sym_10033.aux_decl_664 R x) ≤ e + 1 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_3783 : dist (x.aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R x) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos (x.aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist u (x.aux_decl_133 (R : ℝ≥0)) ≤ e := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul u x
    rw [nnreal_eq_lem_48 (aux_sym_9833.aux_lem_5951 hu)] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans h_step_54074
  linarith [dist_triangle u (x.aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R x)]

theorem aux_lem_24895 {w : aux_sym_9833.AuxNs1686} {x : w.A.M.F} {ρ B o : ℝ} (h : w.aux_sym_49 x ρ B o) {t : ℝ≥0} (ht : 1 ≤ t)
    {R : ℕ} (hR : t * (ρ + o) + 4 ≤ R) :
    ∃ z : w.A.M.F, aux_sym_10033.AuxNs2652 z R ∧ w.A.AuxNs1526 z ∧ w.d.D z ≤ t * B ∧ dist z (t • x) ≤ t * o + 4 ∧
      dist z (aux_sym_10033.aux_decl_664 R (t • x)) ≤ 3 * (t * o) + 10 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  obtain ⟨y, hy, hyx⟩ := h
  have aux_sym_799 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have aux_sym_9449 : (0 : ℝ) < t := by linarith
  have ho : 0 ≤ o := dist_nonneg.trans hyx
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg aux_sym_9449.le ho
  have h_step_55195 : (t : ℝ) * ρ + 2 * 1 ≤ R := by
    have := mul_add (t : ℝ) ρ o
    linarith
  obtain ⟨u, hfin, h_step_6298, hD, hdist, -⟩ := IsRat.aux_decl_82 w.aux_sym_8186 (hy.smul w.aux_sym_8186 t) (δ := 1)
    (R' := (R : ℝ)) one_pos h_step_55195
  have hz : aux_sym_10033.AuxNs2652 u R := by
    obtain ⟨hs, hr⟩ := h_step_6298
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R : ℝ) + 1) (by linarith)
  have h_step_42453 : dist u (t • x) ≤ t * o + 2 := by
    have h1 : dist (t • y) (t • x) ≤ t * o := by
      rw [aux_sym_10020.dist_eq_of_nnreal_lem]
      exact mul_le_mul_of_nonneg_left hyx t.2
    linarith [dist_triangle u (t • y) (t • x)]
  have hint := dist_le_lem_22 hz h_step_42453
  exact ⟨u, hz, hfin, hD, by linarith, by linarith⟩

end aux_sym_10207.AuxNs124.AuxNs6573
