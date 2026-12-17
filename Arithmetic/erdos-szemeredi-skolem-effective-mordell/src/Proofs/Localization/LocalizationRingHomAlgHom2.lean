module
public import Proofs.Submodule.SubmoduleLinearMapIdealNeZero
public import Proofs.MvPolynomial.MvpolyPolyIdeal18
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero7
public import Proofs.Localization.LocalizationAlgHomSubmonoid
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Localization.InvSubmonoid

@[expose] public section

open TensorProduct

namespace AuxNs5190

universe w

private theorem aux_lem_901 (A Ω : Type*) [CommRing A] [IsDomain A] [Field Ω]
    [Algebra A Ω] [FaithfulSMul A Ω] : Module.Flat A Ω := by
  let _ := FractionRing.liftAlgebra A Ω
  exact Module.Flat.trans A (FractionRing A) Ω

private theorem alg_hom_ne_zero_lem_34 (A R Ω : Type*) [CommRing A]
    [CharZero A] [CommRing R] [IsDomain R] [Algebra A R] [FaithfulSMul A R]
    [Algebra.FiniteType A R] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω]
    [IsDomain (Ω ⊗[A] R)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      IsDomain (k ⊗[A] R) := by
  have h_step_32257 := FaithfulSMul.algebraMap_injective A Ω
  have : IsDomain A := IsDomain.of_faithfulSMul A Ω
  have := aux_lem_901 A Ω
  obtain ⟨n, F, ψ, g, hF, hg, hψ, h_step_55898⟩ := mvpoly_poly_ne_zero_lem_9 A R
  have : IsDomain (Ω ⊗[A] AdjoinRoot F) :=
    (Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) ψ.toLinearMap hψ).isDomain
      (Algebra.TensorProduct.map (AlgHom.id Ω Ω) ψ)
  have hg' : ψ (AdjoinRoot.of F g) ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    rw [map_eq_zero_iff ψ hψ] at h0
    obtain ⟨b, hb, h_step_5446⟩ := alg_hom_ne_zero_of_mvpoly_poly_lem_3 Ω F hF hg
    refine (h_step_5446 Ω ((map_ne_zero_iff _ h_step_32257).2 hb)).2 ?_
    rw [h0, TensorProduct.tmul_zero]
  obtain ⟨a₂, ha₂, h₂⟩ := alg_hom_ne_zero_of_mvpoly_poly_lem_3 Ω F hF hg
  obtain ⟨a₃, ha₃, h₃⟩ := alg_hom_ne_zero_lem_27 (A := A) hg'
  refine ⟨a₂ * a₃, mul_ne_zero ha₂ ha₃, fun k _ _ hk ↦ ?_⟩
  rw [map_mul] at hk
  obtain ⟨hD, h0⟩ := h₂ k (left_ne_zero_of_mul hk)
  exact of_alg_hom_lem_15 ψ hψ _ h_step_55898 h0 (h₃ k (right_ne_zero_of_mul hk).isUnit)

theorem alg_hom_ne_zero_lem_26 (A R Ω : Type*) [CommRing A] [CharZero A] [CommRing R]
    [Algebra A R] [Algebra.FiniteType A R] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]
    [FaithfulSMul A Ω] [IsDomain (Ω ⊗[A] R)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      IsDomain (k ⊗[A] R) := by
  have h_step_32257 := FaithfulSMul.algebraMap_injective A Ω
  have : IsDomain A := IsDomain.of_faithfulSMul A Ω
  obtain ⟨a₁, ha₁, aux_sym_10493⟩ := localization_alg_hom_ne_zero_lem_2 A R
  let R' := Localization.Away (algebraMap A R a₁)
  have : Algebra.FiniteType A R' :=
    .trans (S := R) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (algebraMap A R a₁)) R')
  have h_step_54887 := alg_hom_bijective_of_localization_lem (k := Ω) (R := R) (R' := R') a₁
    ((map_ne_zero_iff _ h_step_32257).2 ha₁).isUnit
  have : IsDomain (Ω ⊗[A] R') :=
    (AlgEquiv.ofBijective _ h_step_54887).symm.injective.isDomain (AlgEquiv.ofBijective _ h_step_54887).symm
  have hR' : Function.Injective
      (Algebra.TensorProduct.includeRight : R' →ₐ[A] Ω ⊗[A] R') :=
    Algebra.TensorProduct.includeRight_injective h_step_32257
  have : IsDomain R' := hR'.isDomain _
  have : FaithfulSMul A R' := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have h : Function.Injective (algebraMap A (Ω ⊗[A] R')) := by
      rw [IsScalarTower.algebraMap_eq A Ω (Ω ⊗[A] R'), RingHom.coe_comp]
      exact (algebraMap Ω (Ω ⊗[A] R')).injective.comp h_step_32257
    rw [← (Algebra.TensorProduct.includeRight : R' →ₐ[A] Ω ⊗[A] R').comp_algebraMap,
      RingHom.coe_comp] at h
    exact h.of_comp
  obtain ⟨a', ha', h'⟩ := alg_hom_ne_zero_lem_34 A R' Ω
  refine ⟨a₁ * a', mul_ne_zero ha₁ ha', fun k _ _ hk ↦ ?_⟩
  rw [map_mul] at hk
  have := h' k (right_ne_zero_of_mul hk)
  exact (alg_hom_bijective_of_localization_lem (k := k) (R := R) (R' := R') a₁
    (left_ne_zero_of_mul hk).isUnit).injective.isDomain _

end AuxNs5190
