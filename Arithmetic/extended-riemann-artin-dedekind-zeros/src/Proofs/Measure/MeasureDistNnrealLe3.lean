module
public import Proofs.Measure.MeasureZmodFilter11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1915

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

theorem dist_le_lem_2 {w : aux_sym_9833.AuxNs1686} (P : Nat.Primes) (c : ℝ≥0) (x y : (w.core P).W'.M.F) :
    dist (c • x) (c • y) ≤ c * dist x y := by
  exact (aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem c x y).le

end aux_sym_10207.AuxNs200.AuxNs1915
