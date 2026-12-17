import Proofs.NumberField.NumberFieldMvpolyIdeal3
import Proofs.MvPolynomial.MvpolySubmoduleIdealEqZero3

set_option autoImplicit false

theorem aux_sym_7646.F.aux_lem_6293 : aux_sym_7646.F.AuxStruct136 → aux_sym_7646.F.idealRingHomDef_14 := by
  intro o N k k₀ k₁ _ _ _ _ φ₀ φ₁ I h
  obtain ⟨L, _, h_step_36782, ψ₁, e⟩ := aux_sym_10289.aux_decl_428 φ₀ φ₁
  have p := aux_sym_10289.up h_step_36782 h
  rw [aux_sym_10289.aux_decl_370, e, ← aux_sym_10289.aux_decl_370] at p
  let _ := ψ₁.toAlgebra
  rw [← (o.field N k₁ L (I.map (MvPolynomial.map φ₁))).1]
  exact @Ideal.comap_isPrime _ _ _ _ _ _ _ _ _ p
