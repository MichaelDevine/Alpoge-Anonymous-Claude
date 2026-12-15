module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

open Classical

def artinGaloisDef_26 (r i : ℕ) : AbelianHeightsNs136 := fun j _ => Real.toNNReal (1 - ((i : ℝ) + j) / r)

def primePrimeDef_36 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : AbelianHeightsNs136 := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then artinGaloisDef_26 r i j k
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

def IsExpLtPred6 (η β : ℝ) (k : ℤ) : Prop :=
  7 / 5 * (1 - β) < Real.exp ((k + 1) * η) ∧ Real.exp (k * η) < 7 / 5 * (1 + β)

def IsExpLePred24 (η : ℝ) (k : ℤ) : Prop :=
  6 / 5 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 8 / 5

abbrev ArtinGaloisNs2458 (n r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (n + 1) // n ≤ (α.2 : ℕ) + r}

def coreArithmeticDef_914 {n r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) (α : ArtinGaloisNs2458 n r Λ) : ℤ → ℕ :=
  fun k => f α.1.1 k + α.1.2 - n

def IsCoreArithmeticLtPred46 (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : AbelianHeightsNs136 := fun j k =>
  if j < g k then
    Real.toNNReal (((r : ℝ) - ((l : ℝ) + j) - max 0 ((l : ℝ) + j + 1 - g k)) / r)
  else 0

abbrev CoreArithmeticStruct28 (m r : ℕ) (Λ : Type) (N₁ : ℕ) : Type := (ArtinGaloisNs2458 m r Λ × Fin N₁) × Fin (r + 1)

def coreArithmeticDef_340 {m r : ℕ} {Λ : Type} {N₁ : ℕ} (f : Λ → ℤ → ℕ) (α : CoreArithmeticStruct28 m r Λ N₁) : AbelianHeightsNs136 :=
  IsCoreArithmeticLtPred46 r (coreArithmeticDef_914 f α.1.1) α.2

def logSumDef_2 (η : ℝ) (m r : ℕ) {Λ : Type} [Fintype Λ] (N₁ : ℕ) (f : Λ → ℤ → ℕ) : ℝ :=
  ∑ α : CoreArithmeticStruct28 m r Λ N₁, AbelianHeightsNs136.wt (coreArithmeticDef_340 f α) η r 0 ⌈Real.log 1.9 / η⌉

variable (w : AnalyticZeroFree.CombinatoricsGraphNs232)

structure CoreArithmeticNs3078 (sc : CoreArithmeticNs3364) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (q q₁ : ℕ) [NeZero q] [NeZero q₁] (h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136) (k₀ : ℤ)
    (D R o ν lo U δ δ₁ S Λ e : ℝ) where
  prop_fld_1368 : ∀ α j k, (h_step_hyp_58240 α j k : ℝ) ≤ r * ((h_step_hyp_58240 α j k : ℝ) - h_step_hyp_58240 α (j + 1) k)
  prop_fld_376 : ∀ α j k, h_step_hyp_58240 α j k ≤ primePrimeDef_36 r η k₀ α.2 j k
  prop_fld_1660 : ∀ α j k, ¬ IsExpLePred24 η k → h_step_hyp_58240 α j k = 0
  prop_fld_1416 : ∀ α j k, IsExpLtPred6 η β k → h_step_hyp_58240 α j k = artinGaloisDef_26 r α.2 j k
  y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)
  rat : WittSubspaceNs42 y R D o
  abs_le_lem_2132 : coreArithmeticDef_414 y ≤ ν
  abv : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α => (h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α : Φ × Fin (r + 1), ZmodLogZmodStruct w sc q₁ ((primePrimeDef_36 r η k₀ α.2).convex_measure_eq_lem_2594 h η),
    (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₁ α)) →
      Le IsZmodZmodEqPred20 y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ₁ α).toConvexMeasureNs1988)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))
  mod : TensorLiouvilleNs16 y S Λ e
  val_fld_4388 : (q₁ : ℝ) * sc.T ^ 10 ≤ q

end ArtinDedekindLSeries.CoreArithmeticNs130
