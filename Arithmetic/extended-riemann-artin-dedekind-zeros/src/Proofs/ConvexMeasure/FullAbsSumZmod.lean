module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.IsSaturatedCoreArithmeticNs2290
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

open Classical in
def absSumZmodDef (g : CoreArithmeticNs2422) (f : ℕ → ℕ) : ℝ → ℕ := fun μ =>
  ∑ i ∈ Finset.range g.K, if μ ∈ g.absDef_114 i then f i else 0

def zmodAbsDef (k : ℕ) : Node2 → ℝ≥0
  | none => k
  | some _ => 0

def zmodDef_10 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} [NeZero q] (m k : ℕ)
    (J : w.ConvexMeasureNs1206 sc q a) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0) (R : ℕ) : ConvexMeasureNs1988 w (Unit × Fin (m + 1) → ZMod q') :=
  convexMeasureDef_876 ϖ R fun v => CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (m + 1) => q') v (zmodAbsDef k v)
    (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (m + 1) => q) (zmodAbsDef k v) fun _ => J)

def primeZmodDef_58 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (P : Nat.Primes)
    (E : towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then IsSaturated.core_arithmetic_eq_lem_134 (w.sys P h) n ϖ m k (absSumZmodDef g f) fun o i => E o ((), i) else 0

def matrixLinearDef_962 (r m k n : ℕ) (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) : AbsAbsStruct m := fun i j μ =>
  (if j < n then ((5 * r - k : ℕ) : ℝ≥0) else 0) + (5 * m : ℝ≥0) * MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), i) j μ

def primeZmodDef_16 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (r m k n : ℕ) (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) (P : Nat.Primes)
    (E : towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h) n (matrixLinearDef_962 r m k n g i₀ kl val_fld_1420) fun o i => E o ((), i) else 0

def IsConvexMeasureLtPred32 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (r k : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if (α.2 : ℕ) < k then 0 else IsSumLtPred18 g f

def IsZmodLtPred12 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (r m : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if m < (α.2 : ℕ) then 0 else IsSumLtPred18 g f

def zmodDef_282 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {f : ℕ → ℕ} {Q : ℕ} [NeZero Q] (r k m : ℕ)
    (J₁ : ∀ α, w.ConvexMeasureNs1206 sc Q (IsConvexMeasureLtPred32 g f r k α)) (MatrixLinearNs476 : ∀ α, w.ConvexMeasureNs1206 sc Q (IsZmodLtPred12 g f r m α)) (q' : ℕ) [NeZero q']
    (ϖ : ℝ≥0) (R : ℕ) : ConvexMeasureNs1988 w (Unit × Fin (r + 1) → ZMod q') :=
  convexMeasureDef_876 ϖ R fun v => match v with
    | none => CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') none 0 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 MatrixLinearNs476)
    | some u => CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') (some u) 0 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 J₁)

def primeZmodDef_14 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {r : ℕ} (n : ℕ) (a : AbsAbsStruct r) (P : Nat.Primes)
    (E : towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h) n a fun o i => E o ((), i) else 0

def zmodPrimeZmodDef_6 {P : Nat.Primes} {n r : ℕ} (k m : ℕ) (E : towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) :=
  fun o α => IsSaturated.core_arithmetic_prop_lem_12 r k m (fun l => E o ((), l)) α.2

end ArtinDedekindLSeries.Full
