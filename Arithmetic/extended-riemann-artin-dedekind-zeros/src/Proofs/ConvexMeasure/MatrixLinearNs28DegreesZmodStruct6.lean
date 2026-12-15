module
public import Proofs.ConvexMeasure.FilterLogExistsPred34
public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

abbrev ZmodStruct6 (G : Type) (κ m : ℕ) : Type := (G × Fin κ) × Fin (m + 1)

def IsZmodZmodPropPred30 {G : Type} {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) {q : ZmodStruct6 G κ m → ℕ}
    (Z : ∀ α, ZMod (q α)) (γ : G → MatrixLinearNs2330 𝓔 N) : ∀ α, ZMod (q α) :=
  CoreArithmeticNs32.IsZmodZmodEqPred2 Z fun α => convexMeasureDef_790 𝓔 N (γ α.1.1) (α.1.2, α.2)

def IsSumLePred86 (g : CoreArithmeticNs2422) {κ m : ℕ} (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420),
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) *
      (g.absDef_114 i).indicator 1 μ

def matrixLinearDef_392 (ρ : Node2 → ℝ≥0) : ℝ≥0 := ∑ i : Fin 3, mvpolyPolyDef_574 (injAbsDef_2 i) * ρ (injAbsDef_2 i)


section CoreArithmeticNs1798

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def IsZmodPropPred14 (q q' : σ → ℕ) : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  toFun V := (fun α => V.1 α - ((V.2 α).val : ZMod (q α)), V.2)
  invFun V := (fun α => V.1 α + ((V.2 α).val : ZMod (q α)), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def IsZmodZmodPropPred48 (lam c : ℝ≥0) (y₁ : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (y₂ : ConvexMeasureNs1988 w (∀ α, ZMod (q' α))) :
    ConvexMeasureNs1988 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  PolynomialRingsNs52.convex_measure_prop_lem_130 lam Prod.snd
    (PolynomialRingsNs52.add (PolynomialRingsNs52.tensorLiouvilleDef_10 (IsZmodPropPred14 q q') (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) (PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.fst PolynomialRingsNs52.matrix_linear_eq_lem_9628 y₁))
      (PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.snd PolynomialRingsNs52.matrix_linear_eq_lem_9380 (ConvexMeasureNs1988.smul c y₂)))

end CoreArithmeticNs1798

section Degrees

variable {κ m k : ℕ}

def IsConvexMeasureLePred46 (k : ℕ) (D : MatrixLinearNs1586 κ k → ℤ) : MatrixLinearNs1586 κ m → ℤ :=
  fun α => if h : (α.2 : ℕ) ≤ k then D (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩) else 0

def convexMeasureDef_814 (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) (h_step_hyp_36032 : Finset (MatrixLinearNs1586 κ k → ℤ)) (CoreArithmeticNs3984 : ℕ) (x : MatrixLinearNs2330 𝓔 N)
    (γ : MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984) : MatrixLinearNs2330 𝓔 N :=
  (x.1, fun α => x.2 α + (IsConvexMeasureLePred46 k (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 γ) α : ZMod N))

def matrixZmodMatrixDef_6 (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) {N₁ : ℕ} (x : MatrixLinearNs2330 𝓔 N) (D : MatrixLinearNs1586 κ k → ZMod N₁) : MatrixLinearNs2330 𝓔 N :=
  (x.1, fun α => x.2 α + (IsConvexMeasureLePred46 k (fun β => ((D β).val : ℤ)) α : ZMod N))

def absDef_550 (m k : ℕ) : Node2 → ℝ≥0
  | none => 0
  | some _ => ((m - k : ℕ) : ℝ≥0)

end Degrees

end ArtinDedekindLSeries.MatrixLinearNs28
