module

public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Metric.DistNnrealFinsetMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3096.AuxNs6714

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem dist_finset_eq_lem_7 {σ : Type} [Fintype σ] {J : σ → Finset aux_sym_247}
    (aux_sym_5952 : Pairwise fun i j => Disjoint (J i) (J j)) {x x' : σ → w.A.M.F}
    (hx : ∀ i, AuxNs6681 (J i) (x i) ∧ (x i).aux_sym_181 = 0) (hx' : ∀ i, AuxNs6681 (J i) (x' i) ∧ (x' i).aux_sym_181 = 0) :
    dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ^ 2 = ∑ i, dist (x i) (x' i) ^ 2 := by
  classical
  have h := aux_sym_9833.dist_list_of_finset_lem J x x' (fun i => (hx i).1) (fun i => (hx' i).1) (fun i => (hx i).2)
    (fun i => (hx' i).2) Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => aux_sym_5952 hac)
  rw [← Finset.sum_map_toList]
  exact h

end aux_sym_10207.AuxNs3096.AuxNs6714
