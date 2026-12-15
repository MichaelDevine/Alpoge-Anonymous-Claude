module
public import Proofs.PolynomialRings.CoreArithmeticNs758MvpolyPolyIdeal
public import Mathlib.RingTheory.Localization.BaseChange

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private def IsCoreArithmeticExistsPred376 (y : ι → K) (c : ι) : Submonoid (artin_galois_eq_lem_7100 B y c) :=
  Submonoid.closure (Set.range fun a => (⟨y a / y c, submodule_abs_mem_lem_46 y a c⟩ : artin_galois_eq_lem_7100 B y c))

private theorem core_arithmetic_exists_lem_1342 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) {z : K}
    (hz : z ∈ convexMeasureDef_208 B y) : ∃ s ∈ IsCoreArithmeticExistsPred376 (B := B) y c, (s : K) * z ∈ artin_galois_eq_lem_7100 B y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    refine ⟨⟨y b / y c, submodule_abs_mem_lem_46 y b c⟩, Submonoid.subset_closure ⟨b, rfl⟩, ?_⟩
    convert submodule_abs_mem_lem_46 (B := B) y a c using 1
    field_simp [hy b, hy c]
  | algebraMap b =>
    exact ⟨1, one_mem _, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', mul_mem hs hs', ?_⟩
    convert add_mem (mul_mem s'.2 h) (mul_mem s.2 h') using 1
    push_cast
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', mul_mem hs hs', ?_⟩
    convert mul_mem h h' using 1
    push_cast
    ring

private theorem core_arithmetic_prop_lem_2980 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) :
    let := (polynomialRingsDef_1202 B y c).toAlgebra
    IsLocalization (IsCoreArithmeticExistsPred376 (B := B) y c) (convexMeasureDef_208 B y) := by
  let := (polynomialRingsDef_1202 B y c).toAlgebra
  refine ⟨⟨fun s => ?_, fun z => ?_, fun {u v} h => ?_⟩⟩
  · have hle : IsCoreArithmeticExistsPred376 (B := B) y c ≤
        (IsUnit.submonoid (convexMeasureDef_208 B y)).comap (algebraMap (artin_galois_eq_lem_7100 B y c) (convexMeasureDef_208 B y)) := by
      refine Submonoid.closure_le.2 ?_
      rintro _ ⟨a, rfl⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨y c / y a, polynomial_rings_le_lem_258 B y c a⟩, Subtype.ext ?_⟩
      change y a / y c * (y c / y a) = 1
      field_simp [hy a, hy c]
    exact hle s.2
  · obtain ⟨s, hs, h⟩ := core_arithmetic_exists_lem_1342 hy c z.2
    refine ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
    change (z : K) * s = s * z
    ring
  · exact ⟨1, by rw [Subalgebra.inclusion_injective _ h]⟩

theorem core_arithmetic_eq_lem_19916 : IsPolynomialRingsNeZeroPred54 := by
  intro B K ι T _ _ _ _ _ y hy hr c
  let := (polynomialRingsDef_1202 B y c).toAlgebra
  have : IsScalarTower B (artin_galois_eq_lem_7100 B y c) (convexMeasureDef_208 B y) :=
    .of_algebraMap_eq fun b => ((polynomialRingsDef_1202 B y c).commutes b).symm
  have := core_arithmetic_prop_lem_2980 (B := B) hy c
  let : Algebra (T ⊗[B] artin_galois_eq_lem_7100 B y c) (T ⊗[B] convexMeasureDef_208 B y) :=
    (Algebra.TensorProduct.map (AlgHom.id T T) (polynomialRingsDef_1202 B y c)).toAlgebra
  have : IsScalarTower T (T ⊗[B] artin_galois_eq_lem_7100 B y c) (T ⊗[B] convexMeasureDef_208 B y) :=
    .of_algebraMap_eq fun t => by simp [RingHom.algebraMap_toAlgebra]
  have := IsLocalization.tensorProduct_tensorProduct_right B T (IsCoreArithmeticExistsPred376 (B := B) y c)
    (convexMeasureDef_208 B y) (by ext; simp [RingHom.algebraMap_toAlgebra])
  refine IsLocalization.injective (T ⊗[B] convexMeasureDef_208 B y) (M := (IsCoreArithmeticExistsPred376 y c).map
    (Algebra.TensorProduct.includeRight (R := B) (A := T))) ?_
  refine Submonoid.map_le_iff_le_comap.2 (Submonoid.closure_le.2 ?_)
  rintro _ ⟨a, rfl⟩
  exact hr a c

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
