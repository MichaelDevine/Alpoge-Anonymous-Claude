module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureIntegrableIntegral25
public import Proofs.Measure.MeasureEventuallyFilter10
public import Proofs.Measure.MeasureFilterEnnrealEq
public import Proofs.Measure.MeasureTendstoEventually2
import Proofs.Measure.MeasureEventuallyFilterLe13
import Proofs.Measure.MeasureEventuallyFilter
import Proofs.Measure.MeasureMatrixEventually
import Proofs.Measure.MeasureEventuallyFilter12
import Proofs.Measure.MeasureEventuallyFilter2

@[expose] public section

open Filter
namespace aux_sym_4249.AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A)

theorem aux_exists_lem_584 : ∃ C, d.aux_decl_646 C := by
  have h : ∀ᶠ C in atTop, d.aux_decl_646 C := by
    filter_upwards [eventually_ge_atTop 0, d.eventually_filter_lem_36, d.aux_decl_805, d.eventually_filter_lem_21, d.eventually_filter_lem_12, d.eventually_filter_lem_27, d.eventually_filter_lem_20, d.eventually_filter_lem_34,
      d.eventually_filter_lem_42, d.eventually_filter_lem_2] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists

end aux_sym_4249.AuxNs273
