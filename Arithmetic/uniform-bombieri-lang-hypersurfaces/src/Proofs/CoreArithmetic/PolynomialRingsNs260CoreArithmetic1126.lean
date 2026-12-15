module
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs260

variable {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

open TrivSqZeroExt

def Derivation.coreArithmeticDef_1126 (D : Derivation R A A) : A →+* TrivSqZeroExt K K where
  toFun a := inl (algebraMap A K a) + inr (algebraMap A K (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [D.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

omit [Algebra R K] [IsScalarTower R A K] in
theorem Derivation.core_arithmetic_prop_lem_2554 (D : Derivation R A A) (y : nonZeroDivisors A) :
    IsUnit (Derivation.coreArithmeticDef_1126 (K := K) D y) := by
  rw [isUnit_iff_isUnit_fst]
  simp [Derivation.coreArithmeticDef_1126, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) y.2]

def Derivation.coreArithmeticDef_2864 (D : Derivation R A A) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors A) (Derivation.core_arithmetic_prop_lem_2554 (K := K) D)

omit [Algebra R K] [IsScalarTower R A K] in
private theorem core_arithmetic_prop_lem_620 (D : Derivation R A A) (a : A) :
    Derivation.coreArithmeticDef_2864 (K := K) D (algebraMap A K a) =
      inl (algebraMap A K a) + inr (algebraMap A K (D a)) :=
  IsLocalization.lift_eq _ _

omit [Algebra R K] [IsScalarTower R A K] in
private theorem core_arithmetic_prop_lem_3858 (D : Derivation R A A) (x : K) :
    (Derivation.coreArithmeticDef_2864 (K := K) D x).fst = x := by
  have h : (fstHom K K K).toRingHom.comp (Derivation.coreArithmeticDef_2864 (K := K) D) = RingHom.id K :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => by
      simp [core_arithmetic_prop_lem_620])
  exact RingHom.congr_fun h x

def Derivation.coreArithmeticDef_2034 (D : Derivation R A A) : Derivation R K K where
  toFun x := (Derivation.coreArithmeticDef_2864 (K := K) D x).snd
  map_add' x y := by simp
  map_smul' r x := by
    rw [Algebra.smul_def, map_mul, snd_mul, core_arithmetic_prop_lem_3858, IsScalarTower.algebraMap_apply R A K,
      core_arithmetic_prop_lem_620]
    simp [D.map_algebraMap, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp [snd_mul, core_arithmetic_prop_lem_3858]
    ring

theorem Derivation.core_arithmetic_prop_lem_1504 (D : Derivation R A A) (a : A) :
    Derivation.coreArithmeticDef_2034 (K := K) D (algebraMap A K a) = algebraMap A K (D a) := by
  change (Derivation.coreArithmeticDef_2864 (K := K) D (algebraMap A K a)).snd = _
  simp [core_arithmetic_prop_lem_620]

end Arithmetic2.PolynomialRingsNs260
