module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart7
import Proofs.AbelianHeights.ConvexMeasureNs62PrimeStruct10
import Proofs.AbelianHeights.ConvexMeasureNs62ZmodEqPrime

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem linear_recurrence_eq_lem_1004 : IsLinearRecurrenceLtPred6 := by
  intro F _ _ W p _ _ h
  obtain ⟨hΔ, h_step_hyp_39844, -, hN⟩ := h
  obtain ⟨L, _, _, ⟨f⟩⟩ := PrimeStruct10 W p hΔ
  exact ⟨L, inferInstance, inferInstance,
    f.matrix_linear_eq_lem_7950 ⟨abelian_heights_ne_zero_lem_318 hΔ h_step_hyp_39844, abelian_heights_ne_lem_38 hΔ h_step_hyp_39844⟩ hN⟩

end Corollaries.ConvexMeasureNs62
