import Proofs.CoreArithmetic.ConstantFamilyCoreArithmeticEq
import Proofs.WittSubspace.AllDegreesFormValuesMatrix172Part2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.E.ConstantFamily
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 primeZmodDef_40)

section Algebra
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def LiesOver2 (D : ℕ) (x : ConvexMeasureNs106 dep → WittSubspaceNs46 p) (y : ι → WittSubspaceNs46 p) : Prop :=
  ∀ β : ConvexMeasureNs106 dep, (WittVector.frobenius)^[D + β.1.2] (x β) = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1)

def IsMvpolyPolyLePred66 (π : ∀ N : ℝ, CoreArithmeticNs16 (AlgClosureLoc6 p) dep →ₗ[AlgClosureLoc6 p] SubmoduleStruct50 p dep (AlgClosureLoc6 p) N) (e : CoreArithmeticNs16 (AlgClosureLoc6 p) dep) (y : ι → WittSubspaceNs46 p) : Prop :=
  MvPolynomial.constantCoeff e = 1 ∧ ∀ N : ℝ, N ≤ p → ∀ (T : Finset ι) (θ : ℝ),
    ((IsSubmoduleAbsLePred6 p dep (AlgClosureLoc6 p) (wittSubspaceDef_564 T) θ).map (LinearMap.mulLeft (AlgClosureLoc6 p) e)).map (π N) =
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (AlgClosureLoc6 p) N (submoduleDef_36 dep (AlgClosureLoc6 p) y (wittSubspaceDef_564 T) θ)

def MatrixStruct84 {A : Type} [Ring A] [Algebra (AlgClosureLoc6 p) A] (D : ℕ) (t : CombinatoricsGraphNs4 (WittSubspaceNs1048.convexMeasureDef_112 dep) →₀ A)
    (ϱ : CoreArithmeticNs16 (AlgClosureLoc6 p) dep →ₐ[AlgClosureLoc6 p] A) (e : CoreArithmeticNs16 (AlgClosureLoc6 p) dep) (x : ConvexMeasureNs106 dep → WittSubspaceNs46 p) : Prop :=
  ∃ J ∈ abs_exists_lem_108 p (AlgClosureLoc6 p) t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ e - val t x * J ∈ abs_exists_lem_108 p (AlgClosureLoc6 p) t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Algebra

def IsPrimeExistsPred44 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ∃ χ : (ι → WittSubspaceNs46 p) → CoreArithmeticNs16 (AlgClosureLoc6 p) dep, ConvexMeasureConeNs4 p dep (AlgClosureLoc6 p) π e ∧ (∀ y, IsMvpolyPolyLePred66 π (χ y) y) ∧
    ∀ (A : Type) [Ring A] [Algebra (AlgClosureLoc6 p) A] (D : ℕ) (t : CombinatoricsGraphNs4 (WittSubspaceNs1048.convexMeasureDef_112 dep) →₀ A), MatrixLinearCommNs p (AlgClosureLoc6 p) t →
      (∀ I (β : ConvexMeasureNs106 dep), p ^ (D + β.1.2 + 1) ≤ absDef_436 p I β → t I = 0) →
      ∃ ϱ ν, Lift p (AlgClosureLoc6 p) D t e ϱ ν ∧ ∀ x y, LiesOver2 D x y → MatrixStruct84 D t ϱ (χ y) x

def ConvexMeasureLiftNs : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122), P.ConvexMeasureSitesNs2 j κ → ∀ c : ℕ, ∀ᶠ D in atTop, ∀ u : ConvexMeasureModNs2 X D c,
    ∃ m : TensorLiouvilleNs16 X P D, ∀ (x : B → WittSubspaceNs46 p) (T : Finset B) (Y : ℝ → Ω.Sub Unit), T.Nonempty →
      (∀ a, (X.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 a).matrixLinearDef_58 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D)) →
      ∀ d (a : ℝ), a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - ConvexMeasureNs1770.IsConvexMeasureLePred102 p j D d β) → (m.a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 m.a.T x) ≤ m.lift (Y a)

section PrimeStruct122
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ConvexMeasureNs860 dep)
structure SumStruct146 (y : ι → WittSubspaceNs46 S.p) (T : Finset ι) (Y : ℝ → S.Ω.Sub Unit) : Prop where
  len : ∀ a, ConvexMeasureNs826.matrixLinearDef_900 (S.X.M S.P ⊓ Y a ⊔ S.X.CoreArithmeticNs16 S.P) = ConvexMeasureNs826.matrixLinearDef_900 (S.X.M S.P ⊓ S.X.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T)) 0 a ⊔ S.X.CoreArithmeticNs16 S.P)
  move : ∃ (x : ConvexMeasureNs106 dep → WittSubspaceNs46 S.p) (e : CoreArithmeticNs16 (AlgClosureLoc6 S.p) dep), IsMvpolyPolyLePred66 S.h.π e y ∧ MatrixStruct84 S.mvpoly_poly_det_exists_lem_2 S.m.a.T S.h.ϱ e x ∧
    ∀ d (a : ℝ), a ≤ ∑ β ∈ InjSurjStruct dep T, (S.P.A + S.P.Δ - 3 - ConvexMeasureNs1770.IsConvexMeasureLePred102 S.p (artinGaloisDef_1574 dep) S.mvpoly_poly_det_exists_lem_2 d β) →
      (S.m.a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 S.m.a.T x) ≤ S.m.lift (Y a)
def IsWittSubspacePropPred28 (Z : S.Ω.Sub Unit) (b : Submodule (AlgClosureLoc6 S.p) (SubmoduleStruct50 S.p dep (AlgClosureLoc6 S.p) S.P.N)) : Prop :=
  (∃ y T Y θ, (InjSurjStruct dep T).Nonempty ∧ SumStruct146 S y T Y ∧
    Z = S.X.M S.P ⊓ Y ((InjSurjStruct dep T).card * S.P.A - θ) ⊔ S.X.CoreArithmeticNs16 S.P ∧
    b = poly_deriv_ne_zero_of_inf_place_finrank_lem S.p dep (AlgClosureLoc6 S.p) S.P.N (submoduleDef_36 dep (AlgClosureLoc6 S.p) y (wittSubspaceDef_564 T) θ)) ∨ S.Pair Z b
end PrimeStruct122

def CardStruct126 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  IsConvexMeasureLePred92 dep (absDef_34 (absDef dep) C₀) 1 fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ y T Y θ, (InjSurjStruct dep T).Nonempty → SumStruct146 S y T Y →
    ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t (S.X.M S.P ⊓ Y ((InjSurjStruct dep T).card * S.P.A - θ) ⊔ S.X.CoreArithmeticNs16 S.P))
      (S.submoduleDef_14 t (poly_deriv_ne_zero_of_inf_place_finrank_lem S.p dep (AlgClosureLoc6 S.p) S.P.N (submoduleDef_36 dep (AlgClosureLoc6 S.p) y (wittSubspaceDef_564 T) θ))) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P

def MatrixLinearNs406 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  IsConvexMeasureLePred92 dep (coreArithmeticDef_2894 (absDef dep)) 1 fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : ArtinGaloisJoinNs α),
    (x.CoreArithmeticNs186 fun a => IsWittSubspacePropPred28 S (Z a) (b a)) → (y.CoreArithmeticNs186 fun a => IsWittSubspacePropPred28 S (Z a) (b a)) →
    |ConvexMeasureNs2062.rel (x.eval Z) (y.eval Z) - S.X.convexMeasureDef_642 S.P * (finrankSubmoduleDef_6 (x.eval b) (y.eval b) /
      Module.finrank (AlgClosureLoc6 S.p) (SubmoduleStruct50 S.p dep (AlgClosureLoc6 S.p) S.P.N))| ≤ C * (absDef_456 x + absDef_456 y) * S.P.ε * S.X.convexMeasureDef_642 S.P

def IsMatrixPrimeZmodEqPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n)
  (κ σ : ℝ) (l : ℝ≥0) {ι A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  (dep : ι → ℕ) (Z : A → towerBound → ZMod (p ^ n)) (w : G.MatrixLinearNs1586 dep → A → WittSubspaceNs46 p) (Z' : A' → towerBound → ZMod (p ^ n))
  (w' : G.MatrixLinearNs1586 dep → A' → WittSubspaceNs46 p) (x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → WittSubspaceNs46 p))), WittSubspaceNs702 ζ ξ κ l → MatrixLinearNs1134 (fun ω α => Z α ω) →
    IsFrame (Matrix.of w) → MatrixLinearNs1134 (fun ω α => Z' α ω) → IsFrame (Matrix.of w') →
    ConvexMeasureNs2062.val (x.eval (matrixDef_172 ξ Z w σ)) = ConvexMeasureNs2062.val (x.eval (matrixDef_172 ξ Z' w' σ))

def IsPrimeZmodEventuallyPred : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n)
  (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n))
  (s : Finset (ι → WittSubspaceNs46 p)), p ≠ 2 → (∀ i, dep i ≤ n) → WittSubspaceNs702 ζ ξ κ l → MatrixLinearNs1134 (fun ω α => E α ω) →
    ∃ (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) (c : ℕ), ∀ᶠ D in atTop, ∃ u : ConvexMeasureModNs2 d.polynomial_rings_eq_lem_2166 D c, ∀ y ∈ s, ∀ x, LiesOver2 D x y →
      ∀ (T : Finset (ConvexMeasureNs106 dep)) (a : ℝ), (d.polynomial_rings_eq_lem_2166.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 a).matrixLinearDef_58 (u.U x).1 ≤
        matrixDef_172 ξ E (fun α => Pi.single α 1) 1
          ⟨fun i => (WittVector.frobenius)^[dep i - 1] (y i), polynomial_rings_prop_of_mvpoly_poly_lem_412 T, 0, a - c / (p : ℝ) ^ D⟩

def IsWittSubspaceEqPred148 : Prop := ConvexMeasureStruct136 → CardStruct132 → CardStruct12 → CardStruct126
def IsWittSubspaceEqPred894 : Prop := ConvexMeasureStruct54 → CardStruct126 → ConvexMeasureStruct50 → ConvexMeasureStruct104 → ConvexMeasureStruct136 → CardAbsStruct2 → MatrixLinearNs406
def IsPolynomialRingsEqPred548 : Prop := IsPrimeExistsPred44 → ConvexMeasureLiftNs → IsMatrixPrimeZmodEqPred2 → IsPrimeZmodEventuallyPred → MatrixLinearNs406 →
  PrimeCardZmodStruct2 comparisonConstantDiagonal

end Arithmetic2.AllDegreesForm
