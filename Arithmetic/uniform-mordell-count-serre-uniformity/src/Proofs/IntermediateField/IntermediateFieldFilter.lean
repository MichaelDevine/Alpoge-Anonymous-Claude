import Proofs.IntermediateField.IntermediateFieldPolyLaurent2
import Proofs.IntermediateField.IntermediateFieldPolyLaurentIff

noncomputable section

open Module Filter IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace aux_sym_5167.aux_sym_7962.Field

theorem aux_lem_10539 : AuxNs101 := by
  intro k K _ _ _ _ φ hφ hfin
  have := aux_lem_19072 hφ
  have hR := aux_lem_12590 hφ
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k {φ}) K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := k⟮φ⟯)).2 inferInstance
  refine ⟨hR, ?_, fun f => ?_, aux_iff_lem_690 φ, fun f hf => eventually_filter_mem_lem_14 ?_ hf⟩
  · have := IsNoetherianRing.of_finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)
    have := Ring.DimensionLEOne.integralClosure (Algebra.adjoin k {φ}) K
    have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := Algebra.adjoin k {φ}) k⟮φ⟯ (L := K)
    exact {}
  · obtain ⟨c, hc, h⟩ := (halg.isAlgebraic f).exists_integral_multiple
    exact ⟨c, c.2, by simpa using hc, h⟩
  · rintro rfl
    exact hφ isAlgebraic_zero

end aux_sym_5167.aux_sym_7962.Field
