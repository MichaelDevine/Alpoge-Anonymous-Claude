module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Metric.DistLogNnrealLe13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3800

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem log_sum_le_of_finset_lem_11 (w : AuxNs1686) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (p : ι → w.A.M.F)
    (hp0 : ∀ i ∈ s, (p i).aux_sym_181 = 0) {R δ : ℝ} (B e : ι → ℝ) (hp : ∀ i ∈ s, w.aux_sym_49 (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (ν : aux_sym_279.AuxNs3 w.A) :
    ∑ i ∈ s, aux_sym_2836 ν (p i) - ∑ i ∈ s, B i - N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) -
        2 * (∑ i ∈ s, e i + 4 * N * δ) * distSumDef ν ≤ aux_sym_2836 ν (aux_sym_4518 s p) := by
  classical
  obtain ⟨v, aux_sym_6589, hdist, h_step_52804⟩ := dist_log_le_of_finset_lem_2 w s hs p hp0 B e hp hδ hδ1 hR rfl rfl
  have hD : 0 ≤ w.d.D v := w.d.aux_sym_3481 aux_sym_6589.fin
  have h1 := h_step_52804 ν
  rw [aux_eq_lem_11219, Finset.sum_sub_distrib] at h1
  have aux_sym_1270 := aux_le_lem_9430 ν
  have h2 := (abs_le.mp (dist_le_lem_314 ν v (aux_sym_4518 s p))).2
  have h3 := mul_le_mul_of_nonneg_right hdist aux_sym_1270
  have h_step_4308 : 0 ≤ ∑ i ∈ s, e i + 4 * N * δ := le_trans dist_nonneg hdist
  have h4 := mul_nonneg h_step_4308 aux_sym_1270
  nlinarith

end aux_sym_10207.AuxNs3800

end
