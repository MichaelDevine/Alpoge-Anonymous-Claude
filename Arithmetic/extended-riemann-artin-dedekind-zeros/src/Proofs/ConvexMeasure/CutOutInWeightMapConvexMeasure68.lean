module
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

open Classical

section CoreArithmeticNs2644

def convexMeasureDef_68 (β : ℝ) (r : ℕ) : ℕ := ⌈60 * (r : ℝ) / β⌉₊

def convexMeasureDef_276 (β : ℝ) (r : ℕ) : ℕ := convexMeasureDef_68 β r + 2 * r

def IsNormLtPred4 (β : ℝ) (r : ℕ) : ℝ := (2 - β / 2) * convexMeasureDef_68 β r / (3 * convexMeasureDef_276 β r)

def convexMeasureDef_756 (h : ℝ) : ℝ := 7 / 5 * h

def polynomial_rings_eq_lem_5404 (h η : ℝ) (k : ℤ) : ℝ := h * Real.exp ((k + 1) * η)

def IsExpLePred8 (h η β : ℝ) (k : ℤ) : Prop :=
  convexMeasureDef_756 h * (1 - β) ≤ h * Real.exp (k * η) ∧ polynomial_rings_eq_lem_5404 h η k ≤ convexMeasureDef_756 h * (1 + β)

def logDef_50 (η : ℝ) : ℤ := ⌈Real.log 2 / η⌉

def IsSumLePred60 (η : ℝ) (k₀ k : ℤ) : Prop := k₀ ≤ k ∧ k < logDef_50 η

def IsExpAbsLePred6 (h η : ℝ) (k₀ : ℤ) : Set ℝ :=
  {μ | h * Real.exp (k₀ * η) < μ ∧ μ ≤ h * Real.exp (logDef_50 η * η)}

end CoreArithmeticNs2644

section CoreArithmeticNs3194

variable (h η β : ℝ) (r : ℕ)

def convexMeasureDef_574 (b c : ℝ) (l : ℕ) (μ : ℝ) : ℝ :=
  (3 * convexMeasureDef_756 h * (c + convexMeasureDef_68 β r * b / 2) +
      max 0 (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ) * ((convexMeasureDef_68 β r : ℝ) / 2 - l)) /
    (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r)

def convexMeasureDef_896 (b c : AbelianHeightsNs136) (l : ℕ) : AbelianHeightsNs136 := fun j k =>
  Real.toNNReal (convexMeasureDef_574 h β r (b j k) (c j k) l (polynomial_rings_eq_lem_5404 h η k))

def convexMeasureDef_726 (ω : AbelianHeightsNs136) (l : ℕ) : AbelianHeightsNs136 := convexMeasureDef_896 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l

variable (k₀ : ℤ)

def IsConvexMeasureLtPred50 (ω : AbelianHeightsNs136) : AbelianHeightsNs136 := fun j k =>
  if IsExpLePred8 h η β k then ω j k else if IsSumLePred60 η k₀ k then (if j < r then 1 else 0) else 0

def mvpoly_poly_eq_lem_1628 (ω : AbelianHeightsNs136) : AbelianHeightsNs136 := fun j k =>
  if IsExpLePred8 h η β k then (r : ℝ≥0) * ω j k
  else if IsSumLePred60 η k₀ k then (if j < r then ((2 * r - j : ℕ) : ℝ≥0) else 0) else 0

def ConvexMeasureNs398 (ω : AbelianHeightsNs136) (l : ℕ) : AbelianHeightsNs136 := fun j k =>
  (((convexMeasureDef_68 β r - l : ℕ) : ℝ≥0) * IsConvexMeasureLtPred50 h η β r k₀ ω j k + mvpoly_poly_eq_lem_1628 h η β r k₀ ω j k) / (convexMeasureDef_276 β r : ℝ≥0)

def MatrixLinearNs2128 (ω : AbelianHeightsNs136) (l : ℕ) : AbelianHeightsNs136 := fun j k =>
  if IsExpLePred8 h η β k then convexMeasureDef_896 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k
  else if IsSumLePred60 η k₀ k then
    (if j < r then Real.toNNReal ((2 - 4 / 5 * β) * convexMeasureDef_68 β r / (3 * convexMeasureDef_276 β r)) else 0)
  else 0

def CoreArithmeticNs3006 (l : ℕ) : AbelianHeightsNs136 := fun ν k =>
  if IsExpLePred8 h η β k then
    Real.toNNReal (convexMeasureDef_574 h β r (max 0 (1 - (ν : ℝ) / r)) (r * max 0 (1 - (ν : ℝ) / r)) l (polynomial_rings_eq_lem_5404 h η k) -
      IsNormLtPred4 β r)
  else 0

end CoreArithmeticNs3194

section WittSubspaceNs1054

variable (Φ : Type) (β : ℝ) (r : ℕ)

abbrev ArtinGaloisNs1314 : Type := (Φ × Fin (r + 1)) × Fin (convexMeasureDef_68 β r + 1)

variable {Φ β r} (h η : ℝ) (k₀ : ℤ)

def convexMeasureDef_426 (h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136) : ArtinGaloisNs1314 Φ β r → AbelianHeightsNs136 := fun x =>
  convexMeasureDef_726 h η β r (h_step_hyp_58240 x.1) x.2

def convexMeasureDef_86 : ArtinGaloisNs1314 Φ β r → AbelianHeightsNs136 := fun x => MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) x.2

def convexMeasureDef_690 : ArtinGaloisNs1314 Φ β r → AbelianHeightsNs136 := fun x => ConvexMeasureNs398 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2) x.2

def convexMeasureDef_854 : ArtinGaloisNs1314 Φ β r → AbelianHeightsNs136 := fun x j k => CoreArithmeticNs3006 h η β r x.2 (x.1.2 + j) k

end WittSubspaceNs1054

section Map

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

def convexMeasureDef_380 (β : ℝ) (r : ℕ) (l : Fin (convexMeasureDef_68 β r + 1)) : ℝ≥0 :=
  ((convexMeasureDef_68 β r - l + r : ℕ) : ℝ≥0) / (convexMeasureDef_276 β r : ℝ≥0)

def convexMeasureDef_354 (q : ℕ) :
    CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => q) ≃ (Fin (convexMeasureDef_68 β r + 1) → CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q) where
  toFun X l α := X (α, l)
  invFun Y x := Y x.2 x.1
  left_inv X := rfl
  right_inv Y := rfl

def artinGaloisDef_42 {q : ℕ} [NeZero q] (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)) :
    ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q) :=
  PolynomialRingsNs52.tensorLiouvilleDef_10 (convexMeasureDef_354 q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) (ConvexMeasureNs1988.coreArithmeticDef_34 fun l => ConvexMeasureNs1988.smul (convexMeasureDef_380 β r l) y)

def convex_measure_eq_lem_6218 {q : ℕ} [NeZero q] (v : Node2) (q' : ℕ) [NeZero q'] (Y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q)) :
    ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q') :=
  ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
    (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => q') v (2 * r : ℝ≥0) (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) Y))

def primeDef_168 : Fin 3 → ℤ := ![1, 2, -1]

theorem inj_eq_lem_68 : Function.Injective primeDef_168 := by
  unfold Function.Injective primeDef_168
  decide

def convexMeasureDef_618 (h : ℝ) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q'] (R₀ : ℕ)
    (Y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q)) : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q') :=
  PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_68 (0, 1) (Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r)) R₀ fun i =>
    convex_measure_eq_lem_6218 (some (primeDef_168 i)) q' Y

end Map

section Hyp

structure CombinatoricsGraphNs (h η β : ℝ) (r : ℕ) (k₀ : ℤ) : Prop where
  h_pos : 0 < h
  val_fld_5168 : 0 < β
  prop_fld_1198 : β ≤ 1 / 20
  val_fld_6058 : 0 < η
  prop_fld_1322 : η ≤ β / 100
  prop_fld_2116 : 1 ≤ r
  prop_fld_1722 : k₀ ≤ 0

end Hyp

end ArtinDedekindLSeries.CutOutInWeight
