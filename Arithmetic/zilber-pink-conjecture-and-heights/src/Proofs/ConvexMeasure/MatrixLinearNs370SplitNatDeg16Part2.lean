module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370

section IsPrimeZmodLtPred8
variable {k : Type} [Field k] {ι : Type}
def natDegDef_16 (f g : k[X]) : ℕ := max f.natDegree g.natDegree
def convexMeasureDef_430 (l : OnePoint k) (f g : k[X]) : k[X] := l.elim f fun v => g - C v * f
def valPrimeSpectrumDef_6 (b : OnePoint k) (D : ℕ) (q : k[X]) : ℕ :=
  b.elim (D - q.natDegree) fun v => rootMultiplicity v q
open Classical in
def convex_measure_eq_lem_1400 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℤ :=
  if convexMeasureDef_430 l f g = 0 then a else min (a : ℤ) (2 * valPrimeSpectrumDef_6 b (natDegDef_16 f g) (convexMeasureDef_430 l f g) - a)
def sumDef_72 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℤ :=
  ∑ v ∈ N, convex_measure_eq_lem_1400 (a v) (b v) (l v) f g - 2 * natDegDef_16 f g
def convexMeasureDef_200 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : ℤ := sumDef_72 a N id id f g
open Classical in
def artin_galois_eq_lem_56 (x y : k) : OnePoint k := if x = 0 then OnePoint.infty else ((y / x : k) : OnePoint k)
def coeffDef_78 (f g : k[X]) (s : OnePoint k) : OnePoint k :=
  s.elim (artin_galois_eq_lem_56 (f.coeff (natDegDef_16 f g)) (g.coeff (natDegDef_16 f g))) fun v => artin_galois_eq_lem_56 (f.eval v) (g.eval v)
def IsCoprimeLePred18 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → convexMeasureDef_200 a N f' g' ≤ convexMeasureDef_200 a N f g
end IsPrimeZmodLtPred8

section Split
variable {k : Type} [Field k] {ι : Type}
def IsNatDegEqZeroPred (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧
    ∀ v ∈ N, convexMeasureDef_430 (l v) x y = 0 ∨ 2 * n v ≤ valPrimeSpectrumDef_6 (b v) D (convexMeasureDef_430 (l v) x y)
def prodZmodDef_2 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] :=
  ∏ v ∈ N, (b v).elim 1 fun c => (X - C c) ^ (2 * n v)
end Split
def wt (p : ℕ) (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) : ℕ :=
  2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊
def zmodDef_28 (p : ℕ) : Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩
end PlacedTensorLiouville.MatrixLinearNs370
