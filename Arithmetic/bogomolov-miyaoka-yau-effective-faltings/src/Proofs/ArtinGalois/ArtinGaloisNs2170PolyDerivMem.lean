module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGalois2234

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

variable {x : F} (hx : IsDerivCoeffExistsPred2 k x)
include hx

theorem poly_deriv_mem_lem_4 {y : F} (hy : ∀ P : CoreArithmeticNs226 k F, 0 ≤ P.nat_deg_exists_lem x → 0 ≤ P.nat_deg_exists_lem y)
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) (f : F)
    (hf : ∀ P : CoreArithmeticNs226 k F, 0 ≤ P.nat_deg_exists_lem x → 0 ≤ P.nat_deg_exists_lem f) :
    Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) * f ∈ Algebra.adjoin k {x, y} := by
  classical
  have : FiniteDimensional k⟮x⟯ F := separable_exists_lem_6 hx.1
  have : Algebra.IsSeparable k⟮x⟯ F := hx.2
  have : UniqueFactorizationMonoid (Algebra.adjoin k {x}) :=
    Transcendental.uniqueFactorizationMonoid_adjoin (h := hx.1)
  have h_step_hyp_49166 : IsIntegral (Algebra.adjoin k {x}) y := (witt_subspace_iff_lem hx y).mpr hy
  have h_step_hyp_352 : IsIntegral (Algebra.adjoin k {x}) f := (witt_subspace_iff_lem hx f).mpr hf
  have h_step_hyp_10820 : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have h_step_hyp_18522 : k⟮x⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen
  have htop : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_hyp_10820.isAlgebraic, h_step_hyp_18522]
    rfl
  have key := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {x}) k⟮x⟯ htop h_step_hyp_49166
  have hmem : f ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {x}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have ha' : IsIntegral (Algebra.adjoin k {x}) a :=
      adjoin_le_integralClosure h_step_hyp_49166 ha
    have ht := Algebra.isIntegral_trace (L := k⟮x⟯) (h_step_hyp_352.mul ha')
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨r, hr⟩
  rw [key, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨s, hs, rfl⟩ := hmem
  have coeff_ne_zero_of_val_lem : Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ coeff_ne_zero_of_val_lem, one_mul, Set.insert_eq,
    Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hs

end ArtinGaloisNs2170
