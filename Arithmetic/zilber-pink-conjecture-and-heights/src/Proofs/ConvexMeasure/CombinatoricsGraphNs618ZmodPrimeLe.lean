module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.GeneralPosition
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

open Classical in
def IsZmodPrimeLePred {p : ℕ} (N' : Finset (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  N'.image fun c : ZMod p => (c : OnePoint (ZMod p))

def IsAbsZmodPrimeExistsPred (p : ℕ) [Fact p.Prime] (N' : Finset (ZMod p)) : Set (OnePoint (AlgClosureLoc6 p)) :=
  {s | ∃ c : ZMod p, s = linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (c : OnePoint (ZMod p)) ∧ c ∉ N' ∧ c ≠ 0}

def primeDef_26 (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup convexMeasureDef_312) (x : Θ × G) : OnePoint (AlgClosureLoc6 p) :=
  linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (((c x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def zmodDef_300 (PolynomialRingsNs2078 : WittSubspaceNs1120 D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) (t e : ℝ) (I₀ : Finset CombinatoricsGraphNs16)
    (G : Subgroup convexMeasureDef_312) {Θ : Type} (lv : Θ → towerBound → ℤ) (x : Θ × G) : W.M.F :=
  t.toNNReal • ((zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (lv x.1)) ⊞₂ (1 / 2 + e.toNNReal) • ((x.2 : convexMeasureDef_312) • convexMeasureDef_424 W I₀))

structure ZmodStruct52 (PolynomialRingsNs2078 : WittSubspaceNs1120 D) (n : ℕ) (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset CombinatoricsGraphNs16) (G : Subgroup convexMeasureDef_312) [Fintype G] (N' : Finset (ZMod p))
    {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ) (sl : Λ → ℤ) (Lv : Λ → towerBound → ℤ)
    (ε₁ δ' δ M η h_eq_hyp_66 ζ ρ : ℝ) where
  hw : IsConvexMeasureIffPred8
  hyps : MeasurableStruct6 t lam e S k i₀ n om
  deriv_norm_eventually_lem : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)
  T : ZmodStruct12 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e k om (IsZmodPrimeLePred N') ε₁ δ'
  prop_fld_1140 : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  val_fld_2406 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) + 1 ≤ M
  ht : 1 ≤ t
  hH : IsZmodZmodLePred8 PolynomialRingsNs2078 n I₀ ![h_step_hyp_41600, h_zmod_hyp_8] h_eq_hyp_66 (S + n + 2)
  lifts : ConvexMeasureNs16 W n h_step_hyp_41600 h_zmod_hyp_8 I₀ N' η ζ ρ M ν a a' sl Lv
  hcard : N'.card = k
  hζ : ζ ≤ 1
  prop_fld_1940 : 3 ≤ k
  core_arithmetic_eq_lem_17526 : k * t ≤ p
  hG : ∀ g ∈ G, convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀
  hpr : ∀ s : ZMod p, dist (Lift.IsAbsMemPred4 G (absDef_484 (IsPrimeLePred116 I₀) (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • convexMeasureDef_424 W I₀))
    (absDef_484 (IsPrimeLePred116 I₀) (absDef_484 (IsPrimeLePred116 I₀) (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • convexMeasureDef_424 W I₀)) ≤ h_eq_hyp_66
  hη : 0 ≤ η
  val_fld_4128 : 0 ≤ h_eq_hyp_66
  prop_fld_1328 : h_eq_hyp_66 + 2 * η + ε₁ ≤ δ ^ 2
  hδ1 : δ ^ 2 ≤ 1
  prop_fld_1244 : 0 ≤ δ
  val_fld_4130 : 0 ≤ δ'
  prop_fld_972 : 0 ≤ ζ

end AnalyticZeroFree.Field.Quantitative.GeneralPosition
