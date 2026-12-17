import Proofs.Measure.MeasureZmodEventually
import Proofs.Measure.MeasureZmodEventuallyEq2
import Proofs.Measure.MeasureEventuallyFilterLe10
import Proofs.Measure.MeasurePrimeEventuallyDefs4
import Proofs.Measure.MeasureEventuallyFilter23
import Proofs.Measure.MeasureEventuallyFilter11

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
set_option linter.unusedSectionVars false in
theorem _root_.aux_sym_5167.aux_sym_2357.aux_lem_15166 (C₁ : ℝ) (a : ℕ) :
    aux_sym_5167.aux_sym_2357.AuxNs606 d n C₀ C₁ 0 a 0 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aux_sym_256 hA).mono (by linarith) (by simp),
      AuxNs6603.aux_lem_362 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.aux_sym_478 E hE.1, AuxNs2966.aux_eq_zero_lem_633]
  exact ((aux_eq_lem_3563 p.1 0).2.trans aux_eq_zero_lem_2150).trans_le (pos a).le
end aux_sym_4249.aux_sym_1256
