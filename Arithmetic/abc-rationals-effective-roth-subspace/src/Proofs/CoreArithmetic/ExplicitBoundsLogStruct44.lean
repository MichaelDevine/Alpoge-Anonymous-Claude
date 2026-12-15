import Proofs.CoreArithmetic.CoreArithmeticWindowsNsWindowsCoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIff
import Proofs.ConvexMeasure.HeightsSumMem720

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786

structure LogStruct44 (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  log_le_lem_222 : Real.log J ≤ t
  prop_fld_718 : 20 ≤ J
  prop_fld_910 : 20 ≤ b
  prop_fld_2310 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  prop_fld_2342 : t ^ C ≤ J
  prop_fld_2026 : t ^ (10 * (b + 30)) ≤ J

structure CoreArithmeticNs2022 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n : ℕ) where
  val_fld_1092 : ℕ
  val_fld_732 : ℕ
  schemesCurvesDef_788 : ℝ
  scale : ℝ
  finrank_lt_lem_104 : d.IsLogLePred30 schemesCurvesDef_788
  abs_le_lem_2164 : LogStruct44 n val_fld_1092 val_fld_732 schemesCurvesDef_788 scale (Real.log scale)
  IsAbsExistsPred204 : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n
  prime_eq_fld : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n
  val_fld_4452 : ConvexMeasureNs1294 d val_fld_1092 val_fld_732 scale
    (core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred scale) (Real.log scale ^ val_fld_1092)) IsAbsExistsPred204
  coreArithmeticDef_1396 : ∀ P : Nat.Primes, scale ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * scale ^ 10 →
    MatrixLinearNs1650.CoreArithmeticWindowsNs.ConvexMeasureNs1612 (IsConvexMeasureLePred scale)
      (core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred scale) (Real.log scale ^ val_fld_1092))
      (IsConvexMeasureLePred94 val_fld_1092 scale) (prime_eq_fld P) (IsAbsExistsPred204 P)

namespace CoreArithmeticNs2022
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ}

def logDef_78 (W : CoreArithmeticNs2022 d n) : ℝ := Real.log W.scale

def logDef_68 (W : CoreArithmeticNs2022 d n) : Finset ℝ :=
  core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred W.scale) (Real.log W.scale ^ W.val_fld_1092)

end CoreArithmeticNs2022

def coreArithmeticDef_1984 : ℝ := 10 ^ 30

def IsAbsLePred58 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n : ℕ) : Filter (CoreArithmeticNs2022 d n) :=
  Filter.principal {W | coreArithmeticDef_1984 ≤ W.logDef_78}

class CoreArithmeticNs3042 (Q x : ℝ) (w : outParam ℤ) : Prop where
  abs_le : |x| ≤ Q ^ w

def primeDef_146 (J : ℝ) : Finset Nat.Primes :=
  ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

namespace CoreArithmeticNs2022
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CoreArithmeticNs2022 d n)

def zmodDef_356 : ℕ := ⌊W.logDef_78 ^ (W.val_fld_1092 + 5)⌋₊

def coreArithmeticDef_1112 : ℝ := 3 / √W.logDef_78

def coreArithmeticDef_672 : ℝ :=
  2 * W.logDef_78 ^ 2 * (W.logDef_78 ^ (W.val_fld_1092 + W.val_fld_732) +
    2 * W.schemesCurvesDef_788 * W.logDef_78 ^ (2 * W.val_fld_1092 + 10))

def coreArithmeticDef_864 : ℝ := 2 * W.logDef_78 ^ 2 * (3 + 2 * W.logDef_78 ^ (W.val_fld_1092 - 5))

def coreArithmeticDef_684 : ℝ := √(2 * n) * IsConvexMeasureLePred W.scale * (IsConvexMeasureLePred94 W.val_fld_1092 W.scale : ℝ)

def cardDef_28 (k : ℕ) (s : ℝ) : ℝ := IsConvexMeasureLePred W.scale * (n * ackermannBound W.scale W.logDef_68) +
  2 * n * k * (2 + 2 * n + n * s) * (W.logDef_68.card + 1) ^ 2 *
    (IsConvexMeasureLePred94 W.val_fld_1092 W.scale : ℝ) ^ 2 / ⌈W.scale ^ 10⌉₊

end CoreArithmeticNs2022

end ExplicitBounds
