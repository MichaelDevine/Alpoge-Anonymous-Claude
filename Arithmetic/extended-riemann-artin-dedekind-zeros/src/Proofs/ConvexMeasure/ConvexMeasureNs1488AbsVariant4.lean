module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart2
public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmeticZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

inductive AbsVariant4 (G : Set W.M.F) : W.M.F → Prop
  | pt {x : W.M.F} : x ∈ G → AbsVariant4 G x
  | box {x y : W.M.F} : AbsVariant4 G x → AbsVariant4 G y → AbsVariant4 G (x ⊞₂ y)

def IsZmodEqZeroPred {r : ℕ} (I : Set ℝ) (t : AbsAbsStruct r) : Prop := ∀ i j μ, μ ∉ I → t i j μ = 0

def IsAbsZmodExistsPred2 {r : ℕ} (S : WittSubspaceNs1120 D) (n : ℕ) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (I : Set ℝ) : Set W.M.F :=
  {x | ∃ (t : AbsAbsStruct r) (u : Node2), IsConvexMeasureEqPred56 n t ∧ IsZmodEqZeroPred I t ∧ x = IsAbsZmodPropPred8 S n t Z u}

structure ConvexMeasureStruct52 (p n : ℕ) where
  a : ℝ≥0
  lo : ℝ
  PolynomialRingsNs1632 : ℕ
  b : ℕ → ℝ → ℝ≥0
  c : ℕ → ℝ → ℝ≥0
  a_pos : 0 < a
  prop_fld_752 : 2 ≤ lo
  prop_fld_1202 : 3 * (a : ℝ) ≤ p * lo
  prop_fld_1900 : PolynomialRingsNs1632 ≤ n
  val_fld_794 : AnalyticZeroFree.ConvexMeasureNs1910 PolynomialRingsNs1632 b
  val_fld_3512 : AnalyticZeroFree.ConvexMeasureNs1910 PolynomialRingsNs1632 c
  prop_fld_1162 : ∀ j μ, b j μ ≤ 1
  prop_fld_168 : ∀ j μ, b j μ ≠ 0 → lo < μ ∧ μ ∈ matrix_linear_eq_lem_80 p
  prop_fld_2332 : ∀ j μ, c j μ ≠ 0 → lo < μ ∧ μ ∈ matrix_linear_eq_lem_80 p
  prop_fld_2168 : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ

def IsAbsLePred30 (a : ℝ) : Set ℝ := {μ | 0.76 * a ≤ μ}

def matrixLinearDef_1192 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ :=
  max 0 (6 * min (a * b j μ) μ - 3 * a * b j μ - 2 * μ)

def convexMeasureDef_196 (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : AbsAbsStruct r := fun i j =>
  (IsAbsLePred30 a).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2) + matrixLinearDef_1192 a b j μ * rho r i).toNNReal

def IsPrimePrimeLtPred6 (a : ℝ) (B : Set ℝ) (e : ℕ) : Set ℝ := (B \ IsAbsLePred30 a) ∩ {μ | |a - e * μ| < μ / 3}

def contDef_50 (a : ℝ) (e : ℕ) (μ : ℝ) : ℝ := max 0 (μ - 3 * |a - e * μ|)

def IsConvexMeasureLtPred14 (r : ℕ) (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (PolynomialRingsNs1632 : ℕ) (B : Set ℝ) (e : ℕ) : AbsAbsStruct r := fun i j =>
  (IsPrimePrimeLtPred6 a B e).indicator fun μ =>
    if j < PolynomialRingsNs1632 then (3 * a * ((c j μ : ℝ) + r / 2) + contDef_50 a e μ * rho r i).toNNReal else 0

def convexMeasureDef_804 (a lo : ℝ) : Finset ℕ := (Finset.range (⌊3 * a / lo⌋₊ + 1)).filter Odd

def convexMeasureDef_88 (a lo : ℝ) (B : Set ℝ) : Set ℝ := (IsAbsLePred30 a ∪ ⋃ e ∈ convexMeasureDef_804 a lo, IsPrimePrimeLtPred6 a B e)ᶜ

def convexMeasureDef_502 (r : ℕ) (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : AbsAbsStruct r := fun _ j =>
  (convexMeasureDef_88 a lo B).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2)).toNNReal

open Classical in
def IsMeasurableZmodLtPred {n : ℕ} (L : ConvexMeasureStruct52 p n) (B : Set ℝ) : Prop :=
  MeasurableSet B ∧ ∀ j μ, μ ∉ IsAbsLePred30 L.a → L.b j μ = if j < L.PolynomialRingsNs1632 ∧ μ ∈ B then 1 else 0

def zmodDef_202 (S : WittSubspaceNs1120 D) {n : ℕ} (L : ConvexMeasureStruct52 p n) (r : ℕ) (N : Finset (OnePoint (ZMod p)))
    (ℓ : OnePoint (ZMod p) → Node2) (y : OnePoint (ZMod p) → W.M.F) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n))
    (s : Node2) : W.M.F :=
  zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S n (L.a • coreArithmeticDef_1914 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.IsSubmoduleIffPred p)

def core_arithmetic_le_lem_5138 (p r n : ℕ) : ℝ := (r + 1) * r ^ 2 * n * Real.log p

end ArtinDedekindLSeries.ConvexMeasureNs1488
