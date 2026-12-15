module

public import Proofs.CoreArithmetic.CoreArithmeticNs810SumLeFin
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

section Gen
variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Δ Θ witt_fld : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype witt_fld]

theorem core_arithmetic_prop_lem_936 {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0)
    (φ : Δ → Θ) : Le act ξ (convex_measure_prop_lem_130 ρ φ y) δ := by
  have h1 := convex_measure_prop_lem_6 h (convex_measure_prop_lem_130 ρ φ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ))
  have hn : MatrixLinearExpansionNs (add y (convex_measure_prop_lem_130 ρ φ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ))) (convex_measure_prop_lem_130 ρ φ y) 0 := by
    intro X _
    simp [add, convex_measure_prop_lem_130, mvpoly_poly_eq_lem_20, ConvexMeasureNs1988.convexMeasureDef_800, convex_measure_eq_lem_2438]
  simpa using convex_measure_prop_lem_1752 h1 hn

theorem core_arithmetic_prop_of_inj_bij_lem {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → witt_fld)
    (b : witt_fld → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (convex_measure_prop_lem_130 ρ φ ξ) (convex_measure_prop_lem_130 ρ ψ y) δ := by
  have h1 := core_arithmetic_le_lem_86 h (convex_measure_prop_of_inj_bij_lem (w := w) hact ρ φ ψ b hb hφ)
  have hn : MatrixLinearExpansionNs (add ξ (convex_measure_prop_lem_130 ρ φ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ))) (convex_measure_prop_lem_130 ρ φ ξ) 0 := by
    intro X _
    simp [add, convex_measure_prop_lem_130, mvpoly_poly_eq_lem_20, ConvexMeasureNs1988.convexMeasureDef_800, convex_measure_eq_lem_2438]
  have hn' : MatrixLinearExpansionNs (add y (convex_measure_prop_lem_130 ρ ψ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ))) (convex_measure_prop_lem_130 ρ ψ y) 0 := by
    intro X _
    simp [add, convex_measure_prop_lem_130, mvpoly_poly_eq_lem_20, ConvexMeasureNs1988.convexMeasureDef_800, convex_measure_eq_lem_2438]
  simpa using convex_measure_prop_lem_1752 (convex_measure_prop_lem_472 h1 hn) hn'

end Gen

section IsCoreArithmeticPropPred12
variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

def mvpolyPolyDef_248 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') : Box Q' := fun α =>
  match e.symm α with
  | Sum.inl (π, j) => if j = i then b α + ((c π : ℤ) : ZMod (Q' α)) else b α
  | Sum.inr _ => b α

def coreArithmeticDef_598 {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  (((b (e.up π)).val % a + (d (e.up π)).val % a) / a : ℕ)

def coreArithmeticDef_1734 {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  ((((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ) + (((d (e.up π)).val % a : ℕ) : ℤ)) / (a : ℤ)

end IsCoreArithmeticPropPred12

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632
