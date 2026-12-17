module
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureIntegrableIntegralLe53
public import Proofs.Measure.MeasureRingHomEventually
public import Proofs.Measure.MeasureFilterEnnrealEq7
public import Proofs.Measure.MeasureTendstoEventually16
import Proofs.Measure.MeasureEventuallyFilterLe50
import Proofs.Measure.MeasureEventuallyFilter25
import Proofs.Measure.MeasureMatrixEventually3
import Proofs.Measure.MeasureEventuallyFilter28
import Proofs.Measure.MeasureEventuallyFilterLe44

@[expose] public section

open Filter
namespace aux_sym_4249.AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A)

theorem aux_exists_lem_584 : ∃ C, d.aux_decl_646 C := by
  have h : ∀ᶠ C in atTop, d.aux_decl_646 C := by
    filter_upwards [eventually_ge_atTop 0, d.eventually_filter_lem_36, d.aux_decl_805, d.eventually_filter_lem_21,
      d.eventually_filter_lem_12, d.eventually_filter_lem_27, d.eventually_filter_lem_20, d.eventually_filter_lem_34, d.eventually_filter_lem_42,
      d.eventually_filter_lem_2] with C h0 hp hb aux_sym_1552 hfh htf hgr hn hc ha
    exact ⟨h0, hp, hb, aux_sym_1552, hfh, htf, hgr, hn, hc, ha⟩
  exact h.exists

end aux_sym_4249.AuxNs273
