module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureDefsNsDefsConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1772ConvexMeasureInj

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1746

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

omit [Fintype Φ] [DecidableEq Φ] in
theorem convex_measure_eq_lem_6210 (v : Node2) (x y : Φ × Fin (r + 1) → ℤ) :
    polynomial_rings_eq_lem_6924 v (x + y) = polynomial_rings_eq_lem_6924 v x + polynomial_rings_eq_lem_6924 v y := by
  funext p
  cases v with
  | none => rfl
  | some s =>
    change (matrixDef_820 r s).mulVec ((fun l => x (p.1, l)) + fun l => y (p.1, l)) p.2 = _
    rw [Matrix.mulVec_add]
    rfl

def IsZmodZmodPropPred28 (v : Node2) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
    (γ : Γ) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (IsZmodZmodEqPred2 p.1 (T γ), IsZmodZmodEqPred2 p.2 (polynomial_rings_eq_lem_6924 v (lift p.1) - polynomial_rings_eq_lem_6924 v (lift (IsZmodZmodEqPred2 p.1 (T γ)))))

omit [DecidableEq Φ] [Fintype Γ] in
theorem zmod_eq_of_bij_lem_24 (v : Node2) (T : Γ → Φ × Fin (r + 1) → ℤ) (γ : Γ) :
    Function.Bijective fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodPropPred28 v T p γ := by
  rw [← Finite.injective_iff_bijective]
  rintro ⟨Z₁, A₁⟩ ⟨Z₂, A₂⟩ h
  simp only [IsZmodZmodPropPred28, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have IsConvexMeasureExistsPred82 : Z₁ = Z₂ := by
    funext α
    have := congrFun h1 α
    simpa [IsZmodZmodEqPred2] using this
  subst IsConvexMeasureExistsPred82
  refine Prod.ext rfl ?_
  funext α
  have := congrFun h2 α
  simpa [IsZmodZmodEqPred2] using this

def ArtinGaloisStruct12 (v : Node2) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : ∀ α, ZMod (q α) :=
  IsZmodZmodEqPred2 p.2 (polynomial_rings_eq_lem_6924 v (lift p.1))

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [Fintype Γ] in
theorem convex_measure_eq_of_zmod_lem_12 (v : Node2) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) : ArtinGaloisStruct12 v (IsZmodZmodPropPred28 v T p γ) = ArtinGaloisStruct12 v p := by
  funext α
  simp only [ArtinGaloisStruct12, IsZmodZmodPropPred28, IsZmodZmodEqPred2, Pi.sub_apply]
  push_cast
  ring

def IsZmodPropPred22 (v : Node2) :
    ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ≃ ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  toFun p := (p.1, IsZmodZmodEqPred2 p.2 (polynomial_rings_eq_lem_6924 v (lift p.1)))
  invFun p := (p.1, IsZmodZmodEqPred2 p.2 (-polynomial_rings_eq_lem_6924 v (lift p.1)))
  left_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [IsZmodZmodEqPred2]
  right_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [IsZmodZmodEqPred2]

theorem convex_measure_eq_of_zmod_lem_640 (v : Node2) (X : towerBound → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : MatrixLinearNs1134 X) :
    MatrixLinearNs1134 fun o => ArtinGaloisStruct12 v (X o) :=
  convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9380 _ (convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodPropPred22 v)) X hX)

def IsZmodZmodEqPred10 (v : Node2) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) : ConvexMeasureNs1988 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :=
  Y.tensorLiouvilleDef_10 (ArtinGaloisStruct12 v) (convex_measure_eq_of_zmod_lem_640 v)

theorem convex_measure_prop_of_zmod_lem_234 (v : Node2) (T : Γ → Φ × Fin (r + 1) → ℤ) (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    Le (IsZmodZmodPropPred28 v T) (IsZmodZmodEqPred10 (q' := q') v Y) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ) 0 := by
  refine ⟨zmod_eq_of_bij_lem_24 v T, fun A X _ => ?_⟩
  have e : (fun o => ArtinGaloisStruct12 v (IsZmodZmodPropPred28 v T (A o) (X o))) = fun o => ArtinGaloisStruct12 v (A o) :=
    funext fun o => convex_measure_eq_of_zmod_lem_12 v T (A o) (X o)
  change dist (Y.Y (fun o => ArtinGaloisStruct12 v (A o)) ⊞₂ _) (Y.Y (fun o => ArtinGaloisStruct12 v (IsZmodZmodPropPred28 v T (A o) (X o))) ⊞₂ _) ≤ 0
  rw [e, dist_self]

def IsWittProdEqZeroPred (v : Node2) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) :
    Φ × Fin (r + 1) → ℤ :=
  polynomial_rings_eq_lem_6924 v (lift p.1) - polynomial_rings_eq_lem_6924 v (lift (IsZmodZmodEqPred2 p.1 (T γ))) + polynomial_rings_eq_lem_6924 v (T γ)

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1746
