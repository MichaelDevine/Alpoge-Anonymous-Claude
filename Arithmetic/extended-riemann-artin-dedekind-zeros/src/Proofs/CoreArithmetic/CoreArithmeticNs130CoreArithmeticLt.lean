module

public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.CoreArithmeticNs32

open Classical

def IsCoreArithmeticLtPred40 (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : AbelianHeightsNs136 := fun j k =>
  if j < g k then ((5 * r + (r - (l + j)) - (l + j + 1 - g k) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0) else 0

def IsLogLePred52 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : AbelianHeightsNs136 := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then ((r - (i + j) : ℕ) : ℝ≥0) / (5 * r : ℝ≥0)
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

variable (w : AnalyticZeroFree.CombinatoricsGraphNs232)

def IsExpNeZeroPred {σ₀ : Type} (η : ℝ) (m : ℕ) (g : σ₀ → ℤ → ℕ) : Prop :=
  (∀ α k, g α k ≤ m) ∧ ∀ α k, g α k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

structure CoreArithmeticStruct474 (sc : CoreArithmeticNs3364) (h η : ℝ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (g : σ₀ → ℤ → ℕ)
    (q : ℕ) [NeZero q] (D R o ε lo U δ : ℝ) where
  st : AbelianHeightsNs16 w sc h η (fun α => AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)) (fun _ : σ₀ => q) D R o ε
  abv : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α => (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)).convex_measure_eq_lem_2594 h η) st.y lo U δ

variable {w}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def IsZmodPropPred2 (σ : Type) (r q : ℕ) :
    (∀ _ : σ × Fin (r + 1), ZMod q) ≃ (∀ _ : Fin (r + 1), ∀ _ : σ, ZMod q) where
  toFun X l a := X (a, l)
  invFun Y α := Y α.2 α.1
  left_inv _ := rfl
  right_inv _ := rfl

def coreArithmeticDef_846 (r : ℕ) {q : ℕ} [NeZero q] (y : ConvexMeasureNs1988 w (Box fun _ : σ => q)) :
    ConvexMeasureNs1988 w (Box fun _ : σ × Fin (r + 1) => q) :=
  tensorLiouvilleDef_10 (IsZmodPropPred2 σ r q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun l : Fin (r + 1) => ConvexMeasureNs1988.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) y)

def coreArithmeticDef_2248 (r : ℕ) {q : ℕ} [NeZero q] (y : ConvexMeasureNs1988 w (Box fun _ : σ => q)) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0)
    (R : ℕ) : ConvexMeasureNs1988 w (Box fun _ : σ × Fin (r + 1) => q') :=
  ConvexMeasureNs1988.smul (10 * r : ℝ≥0)⁻¹ (convexMeasureDef_876 ϖ R fun v => wittSubspaceDef_20 (fun _ : σ × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r y))

def coreArithmeticDef_1882 (a : AbelianHeightsNs136) (θ : ℝ≥0) : AbelianHeightsNs136 := fun j k => a j k - θ

def coreArithmeticDef_464 (a : AbelianHeightsNs136) (θ : ℝ≥0) : AbelianHeightsNs136 := fun j k => min (a j k) θ

def coreArithmeticDef_1558 (c : ℝ≥0) (a : AbelianHeightsNs136) : AbelianHeightsNs136 := fun j k => c * a j k

variable (w)

structure CoreArithmeticStruct356 (sc : CoreArithmeticNs3364) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (a b : σ → AbelianHeightsNs136) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ) where
  y : ConvexMeasureNs1988 w (Box fun _ : σ => q)
  rat : WittSubspaceNs42 y R D o
  abs_le_lem_2132 : coreArithmeticDef_414 y ≤ ν
  sum_ne_zero_of_abs_lem : ∃ ζ : ∀ α, ZmodLogZmodStruct w sc q ((a α).convex_measure_eq_lem_2594 h η), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) ∧
    MatrixLinearExpansionNs y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (e * Real.sqrt (Fintype.card σ))
  abv : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α => (a α).convex_measure_eq_lem_2594 h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α, ZmodLogZmodStruct w sc q₁ ((b α).convex_measure_eq_lem_2594 h η), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₁ α)) →
    Le IsZmodZmodEqPred20 y (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ₁ α).toConvexMeasureNs1988)))
      (δ₁ * Real.sqrt (Fintype.card σ))
  mod : TensorLiouvilleNs16 y CoreArithmeticNs3798 h_step_hyp_51048 em

structure LogStruct (c : ℕ) (Θ : ℝ) (sc : CoreArithmeticNs3364) (h η : ℝ) (M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ sc.T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  coreArithmeticDef_1150 : sc.n * Real.log sc.Y ≤ Θ
  hT : Real.log (h * sc.T) ≤ Θ
  coeff_eq_lem_930 : 0 < η
  convex_measure_le_lem_2342 : η ≤ 1 / 10000
  prop_fld_2204 : 2 ≤ sc.n

def coreArithmeticDef_1552 {σ : Type} {q q₂ q₃ : ℕ} (p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) (d : Box fun _ : σ => q₃) :
    (Box fun _ : σ => q) × (Box fun _ : σ => q₂) :=
  (p.1, IsZmodZmodEqPred20 p.2 d)

structure CoreArithmeticStruct398 (sc : CoreArithmeticNs3364) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₂ q₃ : ℕ) [NeZero q]
    [NeZero q₂] [NeZero q₃] (a b : σ → AbelianHeightsNs136) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ) where
  y : ConvexMeasureNs1988 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))
  rat : WittSubspaceNs42 y R D o
  abs_le_lem_2132 : coreArithmeticDef_414 y ≤ ν
  sum_ne_zero_of_abs_lem : ∃ (h_step_hyp_55514 : ∀ α, ZmodLogZmodStruct w sc q ((coreArithmeticDef_464 (a α) θ).convex_measure_eq_lem_2594 h η))
      (h_step_hyp_50368 : ∀ α, ZmodLogZmodStruct w sc q₂ ((coreArithmeticDef_1882 (a α) θ).convex_measure_eq_lem_2594 h η)),
    (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_55514 α)) ∧ (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_50368 α)) ∧
    MatrixLinearExpansionNs y (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988))
      (e * Real.sqrt (Fintype.card σ))
  abv : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (Sum.elim (fun α => (coreArithmeticDef_464 (a α) θ).convex_measure_eq_lem_2594 h η) fun α => (coreArithmeticDef_1882 (a α) θ).convex_measure_eq_lem_2594 h η)
    (tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
      (MatrixLinearNs370.convex_measure_eq_lem_4216 _) y) lo U δ
  upper : ∀ ζ : ∀ α, ZmodLogZmodStruct w sc q₃ ((b α).convex_measure_eq_lem_2594 h η), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
    Le coreArithmeticDef_1552 y (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) (δ₁ * Real.sqrt (Fintype.card σ))
  mod : TensorLiouvilleNs16 y CoreArithmeticNs3798 h_step_hyp_51048 em

end ArtinDedekindLSeries.CoreArithmeticNs130
