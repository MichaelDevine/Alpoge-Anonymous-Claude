import Proofs.Measure.MeasurableMeasureIntegralEq19
import Proofs.Measure.MeasureIntegralComplexEq7

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem aux_lem_27494 : auxDef_1478 := by
  intro sh _ X _ C k β e σ r hC h g hg
  have hρ : 0 < r / 2 := half_pos h.1
  have hρr : r / 2 ≤ r := half_le_self h.1.le
  have key := fun i => AuxNs3595.integral_deriv_eq_of_complex_lem (f := complexOptionDef_17 (β i) (e i))
    (h := fun s => (g (σ i s) : ℝ≥0∞)) (AuxNs329.aux_lem_8349 (e i) (r / 2))
    (fun s hs => (AuxNs329.complex_deriv_of_option_lem_3 _ _ hs.1).differentiableWithinAt)
    (fun s hs => AuxNs329.deriv_ne_zero_of_complex_option_lem _ (h.2.2.1 i).1 hs.1)
    (ENNReal.continuous_coe.comp_continuousOn (hg.comp ((h.2.2.1 i).2.2.1.mono (AuxNs329.aux_subset_lem_27 _ hρr))
      fun s hs => ((h.2.2.1 i).2.2.2 s (AuxNs329.aux_subset_lem_27 _ hρr hs)).1))
  have hm := (AuxNs329.of_mvpoly_complex_lem_9 C.Δ (r / 2)).measurableSet
  rw [AuxNs3595.integral_complex_eq_of_ennreal_lem_3, ← lintegral_add_compl _ hm, ← lintegral_indicator hm, ENNReal.add_lt_top,
    and_iff_left (AuxNs3595.integral_ennreal_lt_of_continuous_lem sh hC hρ hg),
    lintegral_congr (AuxNs3595.indicator_sum_of_complex_lem h hρ hρr fun x => g x),
    lintegral_finsetSum _ fun i _ => (key i).1, ENNReal.sum_lt_top]
  simp only [Finset.mem_univ, forall_const, fun i => (key i).2]

end aux_sym_5167.aux_sym_7962.AuxNs362
