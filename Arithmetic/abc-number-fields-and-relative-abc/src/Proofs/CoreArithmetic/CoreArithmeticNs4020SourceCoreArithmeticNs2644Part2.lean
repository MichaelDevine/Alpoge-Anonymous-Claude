import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart9

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

structure CoreArithmeticNs2644 (p n : ℕ) (l θ R : ℝ≥0) (t J : ℝ) : Prop where
  computable_eq_lem_80 : 7 ≤ p
  sum : θ + R = 3 * l
  le : θ ≤ 2 * l ∧ l ≤ R ∧ R ≤ 2 * l
  artinGaloisDef_934 : n * Real.log p ≤ t ^ 2 ∧ 4 ≤ t ∧ t ^ 2 ≤ J
  coreArithmeticDef_620 : 16 * l * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {j : ℕ}

def pre (c : ℝ≥0) (x : ConvexMeasureNs1340 W j) : ConvexMeasureNs1340 W (j + 1) := fun L => c • IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ x (zmodZmodDef_138 p j ∘ L)
def IsAbsPropPred {D : ConvexMeasureNs90 W} {η l : ℝ} (L : WittSubspaceNs138 D η l) : ℕ → ∀ j, ConvexMeasureNs1340 W j
  | i + 1, j + 1 => convexMeasureDef_394 (IsAbsPropPred L i j)
  | _, j => L.G j
structure CoreArithmeticStruct476 (l θ R : ℝ≥0) (t : ℝ) (x : ConvexMeasureNs1340 W (j + 1)) (x' : ConvexMeasureNs1340 W j) (q : ConvexMeasureNs1340 W (j + 1)) :
    Prop where
  convex_measure_eq_lem_1910 : ConvexMeasureStruct116 x ∧ ConvexMeasureStruct116 x' ∧ ConvexMeasureStruct116 q
  le : Le x (IsMvpolyPolyIdealEqZeroPred12 W) ∧ Le x' (IsMvpolyPolyIdealEqZeroPred12 W) ∧ Le q fun E => R • IsMvpolyPolyIdealEqZeroPred12 W E
  split : ∀ {Δ : Type} A₁ A₂ (Z : towerBound → Δ) (c : Fin 3 → W.M.F), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂) →
      Indep (mvpoly_poly_eq_lem_28 A₁ A₂) Z → (∀ v, ConvexMeasureConeNs2 Z (c v)) →
    dist (IsConvexMeasureLePred26 θ fun v => (l • x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ c v)
      ((q (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ IsConvexMeasureLePred26 θ c) ^ 2 ≤
          20 * l * t * norm_integral_eq_of_measurable_lem (absDef_564 (IsConvexMeasureLePred26 θ c))
def zmodDef_208 (θ : ℝ≥0) (y : ConvexMeasureNs1340 W (j + 1)) (y' : ConvexMeasureNs1340 W j) (E E₂ : towerBound → ZMod (p ^ (j + 1))) : W.M.F :=
  IsConvexMeasureLePred26 θ fun v => y (mvpolyPolyDef_42 E E₂ ((convexMeasureDef_106 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂
def IsZmodEqPred12 (θ : ℝ≥0) (y : ConvexMeasureNs1340 W (j + 1)) (y' : ConvexMeasureNs1340 W j) (y₄ : ConvexMeasureNs1340 W (j + 1)) : Prop :=
  Eqv y₄ ∧ ∀ E E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₂) → y₄ E = absDef_484 E (zmodDef_208 θ y y' E E₂)

section Source
variable {Δ : Type} {Q : ℕ} [NeZero Q] (Z : towerBound → Δ) (x : Δ → ZMod Q) (a : W.M.F)
structure SchemesCurvesNs10 (j : ℕ) (m J : ℝ) : Prop where
  loc : Loc Z
  deriv_norm_eventually_lem : MatrixLinearNs1134 (x ∘ Z)
  fix : ConvexMeasureConeNs2 Z a
  size : 2 * (p : ℝ) ^ j ≤ m ∧ m * J ^ 5 ≤ Q ∧ Real.log Q ≤ J
def coreArithmeticDef_2774 (l : ℝ≥0) (V : towerBound → ℤ) : W.M.F := absDef_484 V (a ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 (x ∘ Z) V))
def IsCoreArithmeticEqPred1442 (l : ℝ≥0) (Y : ConvexMeasureNs1340 W j) : Prop :=
  Eqv Y ∧ ∀ E, MatrixLinearNs1134 E → Indep E Z → Y E = coreArithmeticDef_2774 Z x a l (core_arithmetic_iff_lem_206 E)
def HasHasseSchmidtDerivationKernel {Γ : Type} (J : ℝ) (T : towerBound → Γ) (S : Γ → ℤ) (g : convexMeasureDef_312) : Prop :=
  convex_measure_eq_lem_1760 g T = T ∧ card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g (x ∘ Z) ω ≠ mvpolyPolyDef_12 (x ∘ Z) (S ∘ T) ω) ≤ J⁻¹ ^ 3
def ConvexMeasureNs2114 (j : ℕ) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : towerBound → Γ) (S : Γ → ℤ), Indep T Z →
  (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (T ω)) → ∃ g, HasHasseSchmidtDerivationKernel Z x J T S g ∧ dist (g • a) a ≤ d
def AbsStruct68 (q : ConvexMeasureNs1340 W j) (m J d : ℝ) : Prop :=
  ∀ {Γ : Type} (T : towerBound → Γ) (S : Γ → ℤ), Indep T Z → (∀ ω, |(S (T ω) : ℝ)| ≤ m) →
  MatrixLinearNs1134 (matrixLinearDef_666 (p ^ j) (S ∘ T)) → ∃ g, HasHasseSchmidtDerivationKernel Z x J T S g ∧
      dist (g • a ⊞₂ q (matrixLinearDef_666 _ (S ∘ T))) (a ⊞₂ q (matrixLinearDef_666 _ (S ∘ T))) ≤ d
def CoreArithmeticNs3500 (r : ConvexMeasureNs1340 W j) (d : ℝ) : Prop := ConvexMeasureNs250 d r Z (fun z => ((x z).val : ZMod (p ^ j))) a
end Source

def IsConvexMeasureLePred18 {D : ConvexMeasureNs90 W} {η l : ℝ} (L : WittSubspaceNs138 D η l) (n : ℕ) (E : towerBound → Fin n → ZMod (p ^ n)) :
    W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin n => zmodDef_76 η l • (L.G (n - i)).up n fun ω => E ω i
structure Chain2 (n : ℕ) (q : ℕ → ℕ) where
  idx : ℕ → ℕ
  box : ∀ i : Fin n, Box (q i) (q (i + 1))
  coreArithmeticDef_324 : ∀ i : Fin n, (box i).val_fld_4726 = idx i ∧ (box i).val_fld_2586 = idx (i + 1)
abbrev Chain2.X {n q} (c : Chain2 n q) (i : ℕ) : towerBound → ZMod (q i) := artinGaloisDef_50 (q i) (c.idx i)
abbrev Chain2.name {n q} (c : Chain2 n q) (i : ℕ) : CombinatoricsGraphNs16 := val_iff_lem_8 (q i) (c.idx i)
def WittSubspaceWeightNs2 {D : ConvexMeasureNs90 W} {η l : ℝ} (L : WittSubspaceNs138 D η l) {n q} (c : Chain2 n q) (I : Finset CombinatoricsGraphNs16)
    (δ : ℝ) (u : W.M.F) : Prop :=
  ∀ E : towerBound → Fin n → ZMod (p ^ n), MatrixLinearNs1134 E → Indep E (IsPrimeLePred116 I) →
    dist (IsConvexMeasureLePred18 L n (fun ω i => E ω i + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c.X i)) ω) ⊞₂ u) (IsConvexMeasureLePred18 L n E ⊞₂ u) ≤ δ

end Arithmetic2.E.CoreArithmeticNs4020
