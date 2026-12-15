module
public import Proofs.SchemesCurves.CoreArithmeticNs758InjSumEq

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 MatrixLinearNs24

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] {y : ι → K}

private theorem schemes_curves_eq_lem_1476 (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    (((polynomialRingsDef_612 B hy o a * (polynomialRingsDef_612 B hy o c)⁻¹ : (convexMeasureDef_208 B y)ˣ) : convexMeasureDef_208 B y) : K) =
      y a / y c :=
  div_mul_div_cancel₀ (hy o)

private theorem core_arithmetic_eq_lem_22654 (hy : ∀ a, y a ≠ 0) (o c : ι) :
    (mvpolyPolyIdealDef_158 B (polynomialRingsDef_612 B hy o) c).map (convexMeasureDef_208 B y).val = artin_galois_eq_lem_7100 B y c := by
  rw [mvpolyPolyIdealDef_158, AlgHom.map_adjoin, ← Set.range_comp, artin_galois_eq_lem_7100]
  congr 1
  exact congrArg Set.range (funext fun a => schemes_curves_eq_lem_1476 hy o a c)

theorem inj_eq_lem_550 : IsSchemesCurvesIffPred48 := by
  intro B K ι _ _ _ y hy o
  have hinj : Function.Injective (convexMeasureDef_208 B y).val := Subtype.val_injective
  refine ⟨fun c v => ?_, ?_, fun c hc => ?_⟩
  · rw [← core_arithmetic_eq_lem_22654 hy o c, Subalgebra.mem_map]
    exact ⟨fun core_arithmetic_eq_lem_15176 => ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, fun ⟨w, hw, hwv⟩ => hinj hwv ▸ hw⟩
  · refine Subalgebra.map_injective hinj ?_
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
    refine le_antisymm (Algebra.adjoin_le fun _ ⟨v, _, core_arithmetic_eq_lem_15176⟩ => core_arithmetic_eq_lem_15176 ▸ v.2) (Algebra.adjoin_le ?_)
    rintro _ ⟨⟨a, c⟩, rfl⟩
    simp only [SetLike.mem_coe]
    rw [← schemes_curves_eq_lem_1476 (B := B) hy o a c]
    exact mul_mem (Algebra.subset_adjoin ⟨_, .inl ⟨a, rfl⟩, rfl⟩)
      (Algebra.subset_adjoin ⟨_, .inr ⟨c, rfl⟩, rfl⟩)
  · exact Algebra.FormallySmooth.of_equiv
      ((Subalgebra.equivMapOfInjective _ _ hinj).trans
        (Subalgebra.equivOfEq _ _ (core_arithmetic_eq_lem_22654 hy o c))).symm

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
