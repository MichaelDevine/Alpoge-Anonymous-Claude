module
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph252
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1310
public import Proofs.CoreArithmetic.PolynomialRingsNs260CoreArithmeticEq
public import Proofs.CoreArithmetic.PolynomialRingsNs260CoreArithmeticNs1350
public import Proofs.SchemesCurves.MatrixLinearNs88ArtinGaloisEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

abbrev CoreArithmeticStruct348 (g : ℕ) : Type := CoreArithmeticNs1350 (combinatoricsGraphDef_514 g)

instance : Algebra ℂ (CoreArithmeticStruct348 g) := CoreArithmeticNs1350.coreArithmeticDef_92 ℂ (combinatoricsGraphDef_514 g)

instance : IsScalarTower ℂ (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : CharZero (CoreArithmeticStruct348 g) := charZero_of_injective_algebraMap (algebraMap ℂ (CoreArithmeticStruct348 g)).injective

def injDef_124 (g : ℕ) : combinatoricsGraphDef_64 g →ₐ[ℂ] CoreArithmeticStruct348 g :=
  (IsScalarTower.toAlgHom ℂ (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)).comp (combinatoricsGraphDef_602 g)

theorem inj_eq_lem_94 : Function.Injective (injDef_124 g) :=
  (IsFractionRing.injective (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)).comp inj_eq_zero_lem_2

def coreArithmeticDef_1292 (g : ℕ) : FractionRing (combinatoricsGraphDef_64 g) →+* CoreArithmeticStruct348 g :=
  IsFractionRing.lift (g := (injDef_124 g).toRingHom) inj_eq_lem_94

def coreArithmeticDef_2682 (M : ℕ) (c : CoreArithmeticNs3768 g M) : CoreArithmeticStruct348 g :=
  algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_348 M c)

theorem core_arithmetic_ne_zero_lem_476 (M : ℕ) (c : CoreArithmeticNs3768 g M) : coreArithmeticDef_2682 M c ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (combinatorics_graph_ne_zero_lem_462 M c)

def coreArithmeticDef_2636 (j : Fin g) : Derivation ℂ (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g) :=
  (core_arithmetic_eq_lem_16294 (nonZeroDivisors (combinatoricsGraphDef_514 g)) (combinatoricsGraphDef_480 j)).choose

@[simp]
theorem matrix_linear_eq_zero_lem_1430 (j : Fin g) (F : combinatoricsGraphDef_514 g) :
    coreArithmeticDef_2636 j (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) F) =
      algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_480 j F) :=
  (core_arithmetic_eq_lem_16294 (nonZeroDivisors (combinatoricsGraphDef_514 g)) (combinatoricsGraphDef_480 j)).choose_spec F

def coreArithmeticDef_194 (M : ℕ) (e : CoreArithmeticNs3768 g M) (j : Fin g) : CoreArithmeticStruct348 g :=
  injDef_124 g (combinatoricsGraphDef_670 g * combinatoricsGraphDef_456 {j} M e)

def coreArithmeticDef_1162 (g c : ℕ) : CoreArithmeticStruct348 g := c * injDef_124 g (combinatoricsGraphDef_670 g ^ 2)

structure MatrixLinearNs1776 (g M c : ℕ) (B : Type) [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] where
  injective : Function.Injective (algebraMap B (CoreArithmeticStruct348 g))
  mem_range : ∀ b : B, algebraMap B (CoreArithmeticStruct348 g) b ∈ (coreArithmeticDef_1292 g).range
  core_arithmetic_prop_of_prime_lem_32 : IsUnit (2 : B)
  root : B
  prop_fld_46 : algebraMap B (CoreArithmeticStruct348 g) root = algebraMap ℂ (CoreArithmeticStruct348 g) (matrixLinearDef_1310 M)
  null : CoreArithmeticNs3768 g M → B
  prop_fld_788 : ∀ a, algebraMap B (CoreArithmeticStruct348 g) (null a) = injDef_124 g (matrixSumMatrixDef_10 M a)
  minor : (Fin g → CoreArithmeticNs3768 g M) → B
  matrix_det_eq_fld : ∀ E, algebraMap B (CoreArithmeticStruct348 g) (minor E) = c * injDef_124 g (matrixDetDef_70 M E)
  ideal_eq_fld : Ideal.span (Set.range minor) = ⊤
  ideal_abs_eq_fld : ∀ s, Ideal.span (null '' {a | IsMatrixLinearEqPred618 a s}) = ⊤

end Arithmetic2.AbelianHeights
