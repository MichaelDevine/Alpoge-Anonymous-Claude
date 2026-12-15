module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618InjMemPred4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs822CoreArithmetic22
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmodLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardNonemptyLog
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2752

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

open Classical in
def IsZmodPrimeLePred (p H' k : ℕ) : Finset (OnePoint (ZMod p)) :=
  (CombinatoricsGraphNs822.core_arithmetic_prop_of_matrix_lem p H' k).image fun c : ZMod p => (c : OnePoint (ZMod p))

def IsAbsZmodPrimeExistsPred (p H' k : ℕ) [Fact p.Prime] : Set (OnePoint (AlgClosureLoc6 p)) :=
  {s | ∃ c : ZMod p, s = linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (c : OnePoint (ZMod p)) ∧ c ∉ CombinatoricsGraphNs822.core_arithmetic_prop_of_matrix_lem p H' k ∧ c ≠ 0}

def primeDef_26 (p : ℕ) [Fact p.Prime] (Y H' : ℕ) (G : Subgroup convexMeasureDef_312) (x : (Bool × Fin H') × G) : OnePoint (AlgClosureLoc6 p) :=
  linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def zmodZmodDef_212 (PolynomialRingsNs2078 : WittSubspaceNs1120 D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) : W.M.F :=
  primeZmodDef_20 PolynomialRingsNs2078 n om h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8

def zmodDef_300 (PolynomialRingsNs2078 : WittSubspaceNs1120 D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) (t e : ℝ) (Y N' H' : ℕ)
    (I₀ : Finset CombinatoricsGraphNs16) (G : Subgroup convexMeasureDef_312) (x : (Bool × Fin H') × G) : W.M.F :=
  t.toNNReal • ((zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (coreArithmeticDef_2752 Y N' (CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' x.1))) ⊞₂
    (1 / 2 + e.toNNReal) • ((x.2 : convexMeasureDef_312) • convexMeasureDef_424 W I₀))

def zmodDef_26 (PolynomialRingsNs2078 : WittSubspaceNs1120 D) (n : ℕ) (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (β : CurveReduction p W.M)
    (s : OnePoint (AlgClosureLoc6 p)) (w : CurveReduction p W.M) : ℝ :=
  ConvexMeasureNs1422.convex_measure_le_lem_46 s (t.toNNReal • zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8
    (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) s)) w - t * tensorLiouvilleDef_126 β w

structure ConvexMeasureNs2056 (PolynomialRingsNs2078 : WittSubspaceNs1120 D) (n : ℕ) (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset CombinatoricsGraphNs16) (G : Subgroup convexMeasureDef_312) [Fintype G] (Y N' H' : ℕ)
    (ε₁ δ' δ M η h_eq_hyp_66 ζ : ℝ) where
  hw : IsConvexMeasureIffPred8
  hyps : MeasurableStruct6 t lam e S k i₀ n om
  deriv_norm_eventually_lem : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)
  T : ZmodStruct12 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e k om (IsZmodPrimeLePred p H' k) ε₁ δ'
  prop_fld_1140 : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  val_fld_2406 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) + 1 ≤ M
  prop_fld_480 : ∀ v : ℤ, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (coreArithmeticDef_2752 Y N' v)) ≤ M
  ht : 1 ≤ t
  hH : IsZmodZmodLePred8 PolynomialRingsNs2078 n I₀ ![h_step_hyp_41600, h_zmod_hyp_8] h_eq_hyp_66 (S + n + 2)
  edges : ∀ v : ℤ, |v| ≤ H' → |v + p - Y| ≤ 2 * H' →
    Nonempty (ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ (coreArithmeticDef_2752 Y N' v) (coreArithmeticDef_2752 Y N' (v + p)) η)
  prop_fld_1074 : Y ≤ p
  card_le_fld_18 : (p : ℝ) - Y ≤ ζ * H'
  hζ : ζ ≤ 1
  prop_fld_782 : 4 * H' + k ≤ p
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
  prop_fld_520 : 0 < H'

end AnalyticZeroFree
