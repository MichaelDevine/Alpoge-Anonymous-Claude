module

public import Proofs.PolynomialRings.CoreArithmeticNs758MvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (T : Type) [CommRing T] [Algebra B T]

private theorem core_arithmetic_eq_lem_11604 (y : ι → K) (o : ι) :
    Algebra.adjoin B (Set.range fun a => (⟨y a / y o, submodule_abs_mem_lem_46 y a o⟩ : artin_galois_eq_lem_7100 B y o)) = ⊤ := by
  apply Subalgebra.map_injective (f := (artin_galois_eq_lem_7100 B y o).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
  rfl

private theorem core_arithmetic_eq_lem_17610 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    polynomialRingsDef_374 B T hy o o = 1 := by
  have h : polynomialRingsDef_612 B hy o o = 1 := Units.ext (Subtype.ext (div_self (hy o)))
  simp [polynomialRingsDef_374, h]

private theorem core_arithmetic_eq_lem_10990 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    (Algebra.TensorProduct.map (AlgHom.id T T) (polynomialRingsDef_1202 B y o)).range =
      mvpolyPolyIdealDef_158 T (polynomialRingsDef_374 B T hy o) o := by
  rw [← Algebra.map_top,
    ← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := T) _ (core_arithmetic_eq_lem_11604 y o),
    AlgHom.map_adjoin, Set.image_image, ← Set.range_comp, mvpolyPolyIdealDef_158, core_arithmetic_eq_lem_17610, inv_one]
  congr 2
  funext a
  simp only [mul_one]
  rfl

theorem core_arithmetic_eq_lem_6882 : IsPolynomialRingsExistsPred88 := by
  intro B K ι T A _ _ _ _ _ _ y hy o x e hc he
  let _ := x.toAlgebra
  let _ : Algebra B A := (x.comp (algebraMap B T)).toAlgebra
  have : IsScalarTower B T A := IsScalarTower.of_algebraMap_eq' rfl
  let g : artin_galois_eq_lem_7100 B y o →ₐ[B] A := { e with commutes' := he }
  let f := (AlgHom.liftEquiv B T (artin_galois_eq_lem_7100 B y o) A g).comp
    ((AlgEquiv.ofInjective _ (hc o)).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (core_arithmetic_eq_lem_10990 T hy o).symm).toAlgHom)
  exact ⟨f.toRingHom, f.commutes⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
