module
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly6
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420

namespace AuxNs6158

theorem aux_lem_33265 {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}
    (hx : ∀ O : ValuationSubring K, algHomDef_96 k K O → x ∈ O) : IsIntegral k x := by
  by_contra hxR
  have hx' : x ∉ (integralClosure k K).toSubring := hxR
  obtain ⟨V, h_step_23143, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  exact hxV (hx V fun c => h_step_23143 (isIntegral_algebraMap (x := c)))

end AuxNs6158

theorem aux_lem_3414 : AuxNs6158 := by
  intro k K _ _ _ hK x hx
  exact hK.closed x (AuxNs6158.aux_lem_33265 hx).isAlgebraic

end aux_sym_5167.aux_sym_9420
