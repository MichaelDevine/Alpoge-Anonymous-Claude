module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear4
public import Proofs.SchemesCurves.MatrixLinearNs24MvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

variable (B : Type) {K ι : Type} [CommRing B] [Field K] [Algebra B K]

def convexMeasureDef_208 (y : ι → K) : Subalgebra B K :=
  Algebra.adjoin B (Set.range fun p : ι × ι => y p.1 / y p.2)

theorem polynomial_rings_le_lem_258 (y : ι → K) (a c : ι) : y a / y c ∈ convexMeasureDef_208 B y :=
  Algebra.subset_adjoin ⟨(a, c), rfl⟩

theorem polynomial_rings_ne_zero_lem_258 (y : ι → K) (c : ι) : artin_galois_eq_lem_7100 B y c ≤ convexMeasureDef_208 B y :=
  Algebra.adjoin_mono (by rintro _ ⟨a, rfl⟩; exact ⟨(a, c), rfl⟩)

def polynomialRingsDef_612 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (convexMeasureDef_208 B y)ˣ where
  val := ⟨y a / y o, polynomial_rings_le_lem_258 B y a o⟩
  inv := ⟨y o / y a, polynomial_rings_le_lem_258 B y o a⟩
  val_inv := Subtype.ext (by simp [div_mul_div_cancel₀ (hy o), hy a])
  inv_val := Subtype.ext (by simp [div_mul_div_cancel₀ (hy a), hy o])

def polynomialRingsDef_1202 (y : ι → K) (c : ι) : artin_galois_eq_lem_7100 B y c →ₐ[B] convexMeasureDef_208 B y :=
  Subalgebra.inclusion (polynomial_rings_ne_zero_lem_258 B y c)

def polynomialRingsDef_474 (y : ι → K) (o : ι) (m : ℕ) : abs_exists_lem_108 B y m →ₗ[B] convexMeasureDef_208 B y where
  toFun s := ⟨s / y o ^ m, polynomial_rings_ne_zero_lem_258 B y o (matrix_linear_mem_lem_1736 s.2 o)⟩
  map_add' _ _ := Subtype.ext (add_div _ _ _)
  map_smul' _ _ := Subtype.ext (smul_div_assoc _ _ _)

abbrev primePrimeDef (y : ι → K) : Ideal (MvPolynomial ι B) := RingHom.ker (aeval (R := B) y)

variable (T : Type) [CommRing T] [Algebra B T]

def polynomialRingsDef_374 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (T ⊗[B] convexMeasureDef_208 B y)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight (R := B) (A := T) (B := convexMeasureDef_208 B y)).toMonoidHom
    (polynomialRingsDef_612 B hy o a)

abbrev mvpolyPolyIdealDef_150 (y : ι → K) : Ideal (MvPolynomial ι T) :=
  (primePrimeDef B y).map (MvPolynomial.map (algebraMap B T))

def polynomialRingsDef_1042 {M : Type} [AddCommGroup M] [Module B M] (l : M →ₗ[B] B) : T ⊗[B] M →ₗ[T] T :=
  (AlgebraTensorModule.rid B T T).toLinearMap ∘ₗ l.baseChange T

def IsPolynomialRingsMemPred32 (y : ι → K) : Prop :=
  ∀ a c, (1 : T) ⊗ₜ[B] (⟨_, submodule_abs_mem_lem_46 y a c⟩ : artin_galois_eq_lem_7100 B y c) ∈
    nonZeroDivisors (T ⊗[B] artin_galois_eq_lem_7100 B y c)

def IsInjNeZeroPred2 (y : ι → K) : Prop :=
  ∀ c, Function.Injective (Algebra.TensorProduct.map (AlgHom.id T T) (polynomialRingsDef_1202 B y c))

def IsInjIffPred2 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  ∀ m, n ≤ m → Function.Injective ((polynomialRingsDef_474 B y o m).baseChange T) ∧
    ∀ z : T ⊗[B] convexMeasureDef_208 B y, (∀ c, (((polynomialRingsDef_374 B T hy o c)⁻¹ : (T ⊗[B] convexMeasureDef_208 B y)ˣ) :
      T ⊗[B] convexMeasureDef_208 B y) ^ m * z ∈ mvpolyPolyIdealDef_158 T (polynomialRingsDef_374 B T hy o) c) ↔
        z ∈ LinearMap.range ((polynomialRingsDef_474 B y o m).baseChange T)

def ArtinGaloisNs20 [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  Function.Injective (algebraMap T (T ⊗[B] convexMeasureDef_208 B y)) ∧ IsInjNeZeroPred2 B T y ∧
    MvpolyPolyIdealStruct80 (mvpolyPolyIdealDef_150 B T y) (polynomialRingsDef_374 B T hy o) ∧
    (∀ q m, n ≤ m → IsMvpolyPolyPropPred98 (mvpolyPolyIdealDef_150 B T y) q m) ∧ IsInjIffPred2 B T hy o n

def polynomialRingsDef_886 {A : Type} [CommRing A] {g : ℕ} (u : A) (i : Fin g) : A :=
  if (i : ℕ) = 0 then 1 else u

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
