module
public import Proofs.IntermediateField.IntermediateFieldPolyTrace8

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable {x : F} (hx : auxDef_12956 k x)
include hx

theorem poly_aeval_mem_of_intermediate_field_lem_3 {y : F} (hy : ∀ P : aux_sym_360 k F, 0 ≤ P.aux_sym_61 x → 0 ≤ P.aux_sym_61 y)
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) (f : F)
    (hf : ∀ P : aux_sym_360 k F, 0 ≤ P.aux_sym_61 x → 0 ≤ P.aux_sym_61 f) :
    Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) * f ∈ Algebra.adjoin k {x, y} := by
  classical
  have : FiniteDimensional k⟮x⟯ F := aux_lem_9664 hx.1
  have : Algebra.IsSeparable k⟮x⟯ F := hx.2
  have : UniqueFactorizationMonoid (Algebra.adjoin k {x}) :=
    Transcendental.uniqueFactorizationMonoid_adjoin (h := hx.1)
  have h_step_43492 : IsIntegral (Algebra.adjoin k {x}) y := (aux_iff_lem_56 hx y).mpr hy
  have h_step_275 : IsIntegral (Algebra.adjoin k {x}) f := (aux_iff_lem_56 hx f).mpr hf
  have h_step_9499 : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have h_step_16375 : k⟮x⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen
  have htop : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_9499.isAlgebraic, h_step_16375]
    rfl
  have key := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {x}) k⟮x⟯ htop h_step_43492
  have hmem : f ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {x}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have ha' : IsIntegral (Algebra.adjoin k {x}) a :=
      adjoin_le_integralClosure h_step_43492 ha
    have ht := Algebra.isIntegral_trace (L := k⟮x⟯) (h_step_275.mul ha')
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨r, hr⟩
  rw [key, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨s, hs, rfl⟩ := hmem
  have aux_sym_8036 : Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ aux_sym_8036, one_mul, Set.insert_eq,
    Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hs

end AuxNs4718
