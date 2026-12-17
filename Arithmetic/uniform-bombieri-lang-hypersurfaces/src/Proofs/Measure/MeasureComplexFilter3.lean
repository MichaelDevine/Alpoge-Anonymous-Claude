import Proofs.Measure.MeasureComplexEventuallyNeZero
import Proofs.Measure.MeasureMvpolyPolyLe4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

open AuxNs5491 AuxNs329 in
theorem aux_lem_14100 : auxDef_11654 := by
  intro sh X _ C k β e σ r hC h
  refine ⟨fun φ a hφ ha => ?_, fun b hb => sum_eq_of_mvpoly_complex_lem sh hC h hb⟩
  have aux_sym_5944 := mvpoly_eval_eq_zero_of_complex_lem hC.1
  have hβ : ∀ i b, β i = some b → b ∈ aux_sym_5944.toFinset := fun i b hb => aux_sym_5944.mem_toFinset.2 ((h.2.2.1 i).2.1 b hb)
  let A : ℂ →₀ ℝ := Finsupp.onFinset aux_sym_5944.toFinset (fun b => ∑ i with β i = some b, a i) fun b hb =>
    let ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    hβ i b (Finset.mem_filter.1 hi).2
  have hs : -∑ i, a i + (A.sum fun _ r => r) = -∑ i with β i = none, a i := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.insertNone aux_sym_5944.toFinset) (g := β)
      (fun i _ => Finset.mem_insertNone.2 (hβ i)) a
    rw [Finset.sum_insertNone] at h1
    rw [Finsupp.onFinset_sum _ fun _ => rfl, ← h1]
    ring
  obtain ⟨c, hc⟩ := norm_log_le_of_complex_lem_7 A (-∑ i, a i) aux_sym_5944
    (fun b hb => aux_sym_5944.mem_toFinset.1 (Finsupp.support_onFinset_subset hb))
    (F := fun z => ∑ᶠ x ∈ C.aux_sym_124 (fun _ => z), φ x)
    (fun K hK hd => sum_le_of_mvpoly_complex_lem sh hC hK (fun z hz h0 => disjoint_left.1 hd hz h0) hφ)
    (fun b hb => by
      simpa only [complexOptionDef_17, pow_one, Option.elim_some, A, Finsupp.onFinset_apply] using
        complex_eventually_le_of_mvpoly_lem h ha (b := some b) fun c hc => Option.some.inj hc ▸ hb)
    (by
      simpa only [complexOptionDef_17, pow_one, Option.elim_none, hs, neg_mul, ← sub_eq_add_neg] using
        complex_eventually_le_of_mvpoly_lem h ha (b := none) fun c hc => nomatch hc)
  refine ⟨A, c, fun s hs _ => ?_⟩
  have h1 := hc (s 0) fun h0 => hs (aux_eq_lem_10858 s ▸ h0)
  rwa [aux_eq_lem_10858, ← norm_eq_lem_50] at h1

end aux_sym_5167.aux_sym_7962.AuxNs362
