import Proofs.ArtinGalois.FieldIdeal62
import Proofs.ArtinGalois.FieldArtinGaloisIff

noncomputable section

open Module Filter IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace Arithmetic2.MilnorWood.Field

theorem core_arithmetic_eq_lem_8154 : ArtinGaloisNs8 := by
  intro k K _ _ _ _ φ hφ hfin
  have := ideal_prop_lem_62 hφ
  have hR := artin_galois_finite_lem_40 hφ
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k {φ}) K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := k⟮φ⟯)).2 inferInstance
  refine ⟨hR, ?_, fun f => ?_, artin_galois_iff_lem_248 φ, fun f hf => artin_galois_eventually_lem_148 ?_ hf⟩
  · have := IsNoetherianRing.of_finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)
    have := Ring.DimensionLEOne.integralClosure (Algebra.adjoin k {φ}) K
    have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := Algebra.adjoin k {φ}) k⟮φ⟯ (L := K)
    exact {}
  · obtain ⟨c, hc, h⟩ := (halg.isAlgebraic f).exists_integral_multiple
    exact ⟨c, c.2, by simpa using hc, h⟩
  · rintro rfl
    exact hφ isAlgebraic_zero

end Arithmetic2.MilnorWood.Field
