module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart18
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart28
public import Proofs.ConvexMeasure.MatrixLinearNs370CompareInjLe34Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (Box ConvexMeasureNs1482 IsConvexMeasureLePred118 Sc core_arithmetic_iff_lem_206 mvpolyPolyDef_12)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsCoreArithmeticEqPred2 up)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Box
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Box (X Y)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Box
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Sc (lam)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

namespace Sc
open _root_.PlacedTensorLiouville.MatrixLinearNs370.Sc
def matrix_linear_le_lem_4 (s : Sc) (n C₀ k : ℕ) : ℕ := s.ArtinGaloisStruct12 n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.matrix_linear_le_lem_4 n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem convex_measure_le_lem_1610 (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.matrix_linear_le_lem_4 n C₀ k := le_add_self
def idealNormIdealDiscrDef_2 (s : Sc) : ℝ≥0 := s.lam.toNNReal
def rho (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def mvpolyPolyDef_720 (s : Sc) (c : ℕ) : ℝ≥0 := (s.convexMeasureDef_126 c).toNNReal
def convexMeasureDef_254 (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def zmodDef_310 (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.MatrixLinearNs2568 {q q' : ℕ} (B : Box q q') : towerBound → ZMod q := convex_measure_eq_lem_1760 (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {lam η : ℝ} (T : TowerConstants W n lam η)
variable {q : ℕ} [NeZero q]

structure PolynomialRingsNs1658 (j : ℕ) (δ : ℝ) (yo : (towerBound → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  deriv_norm_integral_le_lem_2 : ∀ X, MatrixLinearNs1134 X → ConvexMeasureNs250 δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : IsConvexMeasureLePred118 δ yo fun X => convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W X
def ConvexMeasureNs2114 (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (towerBound → ZMod q) → W.M.F) : Prop :=
  ∀ (X : towerBound → ZMod q) (Y : towerBound → ZMod q') (E : towerBound → ZMod (p ^ n)), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) →
    ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 Y) →
    dist (yo (mvpolyPolyDef_12 X fun ω => p * core_arithmetic_iff_lem_206 Y ω) ⊞₂ convexMeasureDef_912 η lam • T.G j E) (yo X ⊞₂ convexMeasureDef_912 η lam • T.G j E) ≤ δ
structure ConvexMeasureNs742 (j : ℕ) (δ m : ℝ) (yo : (towerBound → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : towerBound → ZMod q) (V : towerBound → ℤ), MatrixLinearNs1134 X → Indep X V →
    (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (mvpolyPolyDef_12 X V)) (yo X) ≤ δ
  two : ∀ (X : towerBound → ZMod q) (E : towerBound → ZMod (p ^ n)), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E) →
    dist (yo (mvpolyPolyDef_12 X fun ω => -(p * core_arithmetic_iff_lem_206 E ω)) ⊞₂ convexMeasureDef_912 η lam • T.G j E) (yo X ⊞₂ convexMeasureDef_912 η lam • T.G j E) ≤ δ
structure CoreArithmeticNs2922 (j : ℕ) (δ : ℝ) (yh : (towerBound → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : IsConvexMeasureLePred118 δ yh fun E => lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W E
  low : IsConvexMeasureLePred118 δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : IsConvexMeasureLePred118 δ yh fun E => lam.toNNReal • T.f j E
def IsZmodLePred10 {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  core_arithmetic_prop_lem_2 W θ (IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) (fun v => B.g (convexMeasureDef_106 v) • z) 6)

variable {T}
theorem PolynomialRingsNs1658.mono {j δ δ'} {yo : (towerBound → ZMod q) → W.M.F} (h : PolynomialRingsNs1658 T j δ yo) (hδ : δ ≤ δ') :
    PolynomialRingsNs1658 T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hI => (h.deriv_norm_integral_le_lem_2 X hX E hE hI).trans hδ,
    fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem ConvexMeasureNs2114.mono {s j δ δ' q'} [NeZero q'] {yo : (towerBound → ZMod q) → W.M.F} (h : ConvexMeasureNs2114 T s j δ q' yo)
    (hδ : δ ≤ δ') : ConvexMeasureNs2114 T s j δ' q' yo :=
  fun X Y E hU hH => (h X Y E hU hH).trans hδ
theorem ConvexMeasureNs742.mono {j δ δ' m} {yo : (towerBound → ZMod q) → W.M.F} (h : ConvexMeasureNs742 T j δ m yo)
    (hδ : δ ≤ δ') : ConvexMeasureNs742 T j δ' m yo :=
  ⟨fun X V hX hI hV => (h.one X V hX hI hV).trans hδ, fun X E hU => (h.two X E hU).trans hδ⟩
theorem CoreArithmeticNs2922.mono {j δ δ'} {yh : (towerBound → ZMod (p ^ n)) → W.M.F} (h : CoreArithmeticNs2922 T j δ yh) (hδ : δ ≤ δ') :
    CoreArithmeticNs2922 T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
