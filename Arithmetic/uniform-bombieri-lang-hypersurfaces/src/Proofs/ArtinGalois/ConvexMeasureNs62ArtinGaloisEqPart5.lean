module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.AbelianHeights.CorollariesAbelianHeightsExistsPart3

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem artin_galois_eq_lem_6566 {F : Type} [Field F]
    (F' : IntermediateField F (AlgebraicClosure F)) (W : WeierstrassCurve F)
    (φ : AlgebraicClosure F ≃ₐ[F'] AlgebraicClosure F') :
    (W.baseChange (AlgebraicClosure F)).map (φ : AlgebraicClosure F →+* AlgebraicClosure F') =
      (W.baseChange F').baseChange (AlgebraicClosure F') := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  ext x
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
  rw [IsScalarTower.algebraMap_apply F F' (AlgebraicClosure F) x]
  exact φ.commutes _

theorem artin_galois_le_of_finrank_lem_8 {B : ℕ → ℕ} (hB : FinrankStruct136 B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : IsAbelianHeightsExistsPred52 W)
    (F' : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F F'] (T : SchemesCurvesStruct92 W)
    (hT : ∀ σ ∈ F'.fixingSubgroup, schemesCurvesDef_452 W σ T ∈ AddSubgroup.zmultiples T) {m : ℕ}
    (hm : finrank ℚ F * finrank F F' ≤ m) : addOrderOf T ≤ B m := by
  let : NumberField F' := NumberField.of_module_finite F F'
  have : IsAlgClosure F' (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosure F ≃ₐ[F'] AlgebraicClosure F' :=
    IsAlgClosure.equiv F' (AlgebraicClosure F) (AlgebraicClosure F')
  let W' : WeierstrassCurve F' := W.baseChange F'
  let P : SchemesCurvesStruct92 W →+ SchemesCurvesStruct92 W' :=
    IsAbelianHeightsExistsPred162 (φ : AlgebraicClosure F →+* AlgebraicClosure F') (artin_galois_eq_lem_6566 F' W φ)
  have h_step_hyp_55418 : W'.Δ ≠ 0 := by
    simp only [W', WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hW' : IsAbelianHeightsExistsPred52 W' := by
    change IsAbelianHeightsExistsPred52 (W.map (algebraMap F F'))
    intro τ L hL α hα
    rw [WeierstrassCurve.map_map] at hL
    exact hW (τ.comp (algebraMap F F')) L hL α hα
  have IsPolyCoeffNatDegLePred6 : finrank ℚ F' ≤ m := by
    rwa [Module.finrank_mul_finrank ℚ F F'] at hm
  have hact : ∀ τ, schemesCurvesDef_452 W' τ (P T) ∈ AddSubgroup.zmultiples (P T) := by
    intro τ
    let σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
      (φ.trans (τ.trans φ.symm)).restrictScalars F
    have hσ : σ ∈ F'.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      change φ.symm (τ (φ (algebraMap F' (AlgebraicClosure F) ⟨x, hx⟩))) =
        algebraMap F' (AlgebraicClosure F) ⟨x, hx⟩
      rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
    have hcomm : ∀ Q, schemesCurvesDef_452 W' τ (P Q) = P (schemesCurvesDef_452 W σ Q) := by
      rintro (_ | ⟨x, y, h⟩)
      · change schemesCurvesDef_452 W' τ (P 0) = P (schemesCurvesDef_452 W σ 0)
        simp only [map_zero]
      · obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_148 (φ : AlgebraicClosure F →+* AlgebraicClosure F')
          (artin_galois_eq_lem_6566 F' W φ) h
        simp only [P, schemesCurvesDef_452, WeierstrassCurve.Affine.Point.map_some, e₁]
        generalize_proofs _ _ _ _ _ h₂
        obtain ⟨_, e₂⟩ := abelian_heights_eq_lem_148 (φ : AlgebraicClosure F →+* AlgebraicClosure F')
          (artin_galois_eq_lem_6566 F' W φ) h₂
        rw [e₂, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨(φ.apply_symm_apply _).symm, (φ.apply_symm_apply _).symm⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hT σ hσ)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [hcomm, ← hk, map_zsmul]⟩
  have hP := hB F' W' (P T) m h_step_hyp_55418 hW' IsPolyCoeffNatDegLePred6 hact
  rwa [addOrderOf_injective P (inj_eq_lem_336 _ _) T] at hP

end Corollaries.ConvexMeasureNs62
