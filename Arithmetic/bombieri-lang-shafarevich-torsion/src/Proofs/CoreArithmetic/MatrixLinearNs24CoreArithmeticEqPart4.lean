module
public import Proofs.MatrixLinear.MatrixLinearNs24LinIndepStruct12

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

variable {g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem core_arithmetic_eq_lem_12658 (p : ℕ) [CharP K p] (C : Subalgebra R K) : CharP C p :=
  ⟨fun x ↦ by rw [← CharP.cast_eq_zero_iff K p x, ← Subtype.val_inj]; rfl⟩

private theorem core_arithmetic_prop_lem_1664 (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (c : ι) :
    IsLocalization ((IsUnit.submonoid S).comap (algebraMap (𝒟.matrixLinearDef_612 c) S)) S where
  map_units τ := τ.2
  surj z := by
    obtain ⟨τ, hτ, hu, hz⟩ := 𝒟.exists_unit c z
    exact ⟨(⟨τ * z, hz⟩, ⟨⟨τ, hτ⟩, hu⟩), mul_comm z τ⟩
  exists_of_eq h := ⟨1, by rw [Subtype.val_injective h]⟩

theorem core_arithmetic_eq_lem_6566 : IsPolynomialRingsEqPred814 := by
  intro matrix_eq_zero_lem_168 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ c
  let L := 𝒟.matrixLinearDef_612 c
  let C := 𝒟.artin_galois_eq_lem_7100 c
  have := core_arithmetic_eq_lem_12658 p C
  have := 𝒟.smooth c
  let π : L →+* C := (𝒟.red.comp L.val.toRingHom).codRestrict C fun v ↦ 𝒟.prop_fld_2044 c v v.2
  have hπ : π.comp (algebraMap B L) = (algebraMap R C).comp 𝒟.base :=
    RingHom.ext fun b ↦ Subtype.ext (𝒟.artin_galois_eq_lem_5758 b)
  obtain ⟨δ₁, hδ₁, e₁⟩ := matrix_eq_zero_lem_168 p B L C π (algebraMap R C ε) (fun b ↦ algebraMap R C (δ b))
    (hπ ▸ hδ.map (algebraMap R C))
  have := core_arithmetic_prop_lem_1664 𝒟 c
  have := Algebra.FormallySmooth.of_isLocalization
    (Rₘ := S) ((IsUnit.submonoid S).comap (algebraMap L S))
  obtain ⟨δ', prop_fld_1140, e'⟩ := matrix_eq_zero_lem_168 p L S K 𝒟.red (algebraMap R K ε) (fun v ↦ δ₁ v) (hδ₁.map (algebraMap C K))
  refine ⟨δ', prop_fld_1140, fun b ↦ ?_, fun v core_arithmetic_eq_lem_15176 ↦ ?_⟩
  · exact (e' (algebraMap B L b)).trans (congrArg Subtype.val (e₁ b))
  · exact (e' ⟨v, core_arithmetic_eq_lem_15176⟩) ▸ (δ₁ ⟨v, core_arithmetic_eq_lem_15176⟩).2

end Arithmetic2.AbelianHeights.MatrixLinearNs24
