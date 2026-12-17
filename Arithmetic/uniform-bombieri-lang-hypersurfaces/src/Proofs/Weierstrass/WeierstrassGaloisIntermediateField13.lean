module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Weierstrass.WeierstrassRingHom

@[expose] public section

namespace AuxNs3019.AuxNs273

open AuxNs3019 aux_sym_4157 NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem ring_hom_of_weierstrass_intermediate_field_lem {F : Type} [Field F]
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

theorem le_of_weierstrass_galois_lem_5 {B : ℕ → ℕ} (hB : weierstrassNumberFieldFinrankDef_71 B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : weierstrassRingHomComplexDef_3 W)
    (F' : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F F'] (T : auxDef_4766 W)
    (hT : ∀ σ ∈ F'.fixingSubgroup, aux_sym_5431 W σ T ∈ AddSubgroup.zmultiples T) {m : ℕ}
    (hm : finrank ℚ F * finrank F F' ≤ m) : addOrderOf T ≤ B m := by
  let : NumberField F' := NumberField.of_module_finite F F'
  have : IsAlgClosure F' (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosure F ≃ₐ[F'] AlgebraicClosure F' :=
    IsAlgClosure.equiv F' (AlgebraicClosure F) (AlgebraicClosure F')
  let W' : WeierstrassCurve F' := W.baseChange F'
  let P : auxDef_4766 W →+ auxDef_4766 W' :=
    auxDef_8265 (φ : AlgebraicClosure F →+* AlgebraicClosure F') (ring_hom_of_weierstrass_intermediate_field_lem F' W φ)
  have h_step_49070 : W'.Δ ≠ 0 := by
    simp only [W', WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hW' : weierstrassRingHomComplexDef_3 W' := by
    change weierstrassRingHomComplexDef_3 (W.map (algebraMap F F'))
    intro τ L hL α hα
    rw [WeierstrassCurve.map_map] at hL
    exact hW (τ.comp (algebraMap F F')) L hL α hα
  have aux_sym_8921 : finrank ℚ F' ≤ m := by
    rwa [Module.finrank_mul_finrank ℚ F F'] at hm
  have hact : ∀ τ, aux_sym_5431 W' τ (P T) ∈ AddSubgroup.zmultiples (P T) := by
    intro τ
    let σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
      (φ.trans (τ.trans φ.symm)).restrictScalars F
    have hσ : σ ∈ F'.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      change φ.symm (τ (φ (algebraMap F' (AlgebraicClosure F) ⟨x, hx⟩))) =
        algebraMap F' (AlgebraicClosure F) ⟨x, hx⟩
      rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
    have hcomm : ∀ Q, aux_sym_5431 W' τ (P Q) = P (aux_sym_5431 W σ Q) := by
      rintro (_ | ⟨x, y, h⟩)
      · change aux_sym_5431 W' τ (P 0) = P (aux_sym_5431 W σ 0)
        simp only [map_zero]
      · obtain ⟨h₁, e₁⟩ := aux_eq_lem_948 (φ : AlgebraicClosure F →+* AlgebraicClosure F')
          (ring_hom_of_weierstrass_intermediate_field_lem F' W φ) h
        simp only [P, aux_sym_5431, WeierstrassCurve.Affine.Point.map_some, e₁]
        generalize_proofs _ _ _ _ _ h₂
        obtain ⟨_, e₂⟩ := aux_eq_lem_948 (φ : AlgebraicClosure F →+* AlgebraicClosure F')
          (ring_hom_of_weierstrass_intermediate_field_lem F' W φ) h₂
        rw [e₂, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨(φ.apply_symm_apply _).symm, (φ.apply_symm_apply _).symm⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hT σ hσ)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [hcomm, ← hk, map_zsmul]⟩
  have hP := hB F' W' (P T) m h_step_49070 hW' aux_sym_8921 hact
  rwa [addOrderOf_injective P (aux_injective_lem_246 _ _) T] at hP

end AuxNs3019.AuxNs273
