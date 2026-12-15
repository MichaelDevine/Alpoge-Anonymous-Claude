module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def IsSumLePred24 (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 k row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420),
    if (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k) then (g.absDef_114 i).indicator 1 μ else 0

theorem convex_measure_eq_lem_3630 (g : CoreArithmeticNs2422) {κ k : ℕ} (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 κ k) :
    IsSumZmodLePred g i₀ kl val_fld_1420 α = IsSumLePred24 g i₀ kl val_fld_1420 k α.2 := rfl

def convexMeasureDef_508 (m k : ℕ) : ℝ≥0 := ((m - k : ℕ) : ℝ≥0) / (5 * m)

def core_arithmetic_le_lem_968 (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) : ℕ → ℕ → ℝ → ℝ≥0 := fun row j μ =>
  if row ≤ k ∧ t row j μ = 1 then convexMeasureDef_508 m k + (1 - convexMeasureDef_508 m k) * IsSumLePred24 g i₀ kl val_fld_1420 k row j μ else t row j μ

def absDef_558 (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 m : ℕ) : ℕ → ℕ → ℕ → ℝ → ℝ≥0
  | 0 => IsSumLePred24 g i₀ kl val_fld_1420 m
  | d + 1 => core_arithmetic_le_lem_968 g i₀ kl val_fld_1420 m (m - (d + 1)) (absDef_558 g i₀ kl val_fld_1420 m d)

def combinatorics_graph_le_lem_2652 (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if t row j μ = 1 then 1 else 0

def zmodDef_234 (m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if t row j μ = 1 then convexMeasureDef_508 m k else t row j μ

def zmodDef_276 {κ m k : ℕ} (Q q' : ℕ) :
    ((MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ k → ZMod q')) ≃ ((MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ k → ZMod q')) where
  toFun V := (fun α => V.1 α - ((IsConvexMeasureLePred46 (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  invFun V := (fun α => V.1 α + ((IsConvexMeasureLePred46 (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def zmodZmodDef_256 {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ m → ZMod Q)) (y₂ : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ k → ZMod q')) :
    ConvexMeasureNs1988 w ((MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ k → ZMod q')) :=
  PolynomialRingsNs52.add (PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.fst PolynomialRingsNs52.matrix_linear_eq_lem_9628 y₁) (PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.snd PolynomialRingsNs52.matrix_linear_eq_lem_9380 y₂)

def zmodZmodDef_92 {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ m → ZMod Q))
    (y₂ : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ k → ZMod q')) : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ m → ZMod Q) :=
  PolynomialRingsNs52.push (PolynomialRingsNs52.tensorLiouvilleDef_10 (zmodDef_276 (κ := κ) (m := m) (k := k) Q q') (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) (zmodZmodDef_256 y₁ y₂))

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212
