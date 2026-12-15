import Proofs.WittSubspace.CoreArithmeticNs3626FrameZmod304
import Proofs.ConvexMeasure.GPrimePrimeZmodStructPart2

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 primeZmodDef_40)

def IsWittSubspaceEqPred1292 : Prop := MatrixLinearNs2520 → PrimeCardZmodStruct2 E.ConstantFamily.comparisonConstantDiagonal

def IsWittSubspaceEqPred578 : Prop := IsMatrixPrimeZmodEqPred2 → WittSubspaceStruct290 → MatrixLinearNs2520

def CoreArithmeticNs382 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (l : ℝ≥0) (E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n)),
  WittSubspaceNs702 ζ ξ κ l → MatrixLinearNs1134 (fun ω α => E α ω) → ∀ (σ : ℝ) (s : CoreArithmeticNs3364),
    (G.CoreArithmeticNs3364.M dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ E (zmodDef_304 dep p) σ) =
      (G.CoreArithmeticNs3364.M dep s (V := ι → ZMod (p ^ n))).eval (G.primeZmodDef_38 ζ E σ) ∧
    (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ E (zmodDef_304 dep p) σ) =
      (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → ZMod (p ^ n))).eval (G.primeZmodDef_38 ζ E σ) ∧
    wittSubspaceDef_712 ξ E (zmodDef_304 dep p) σ s = G.zmodDef_352 s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.CoreArithmeticNs3364.S dep s (V := ι → WittSubspaceNs46 p) (.c ω γ)).eval (matrixDef_172 ξ E (zmodDef_304 dep p) σ) =
      (G.CoreArithmeticNs3364.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.primeZmodDef_38 ζ E σ)

def PrimeZmodStruct4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (l : ℝ≥0) (E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n))
  (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) (P : ConvexMeasureNs1122) (s : CoreArithmeticNs3364) (σ : ℝ), WittSubspaceNs702 ζ ξ κ l → Nonempty (G.WittSubspaceNs122 dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → WittSubspaceNs46 p) (T : Finset ι) (θ : ℝ),
    (G.CoreArithmeticNs3364.S dep s (.t z T θ)).eval (matrixDef_172 ξ E (zmodDef_304 dep p) σ) =
      d.polynomial_rings_eq_lem_2166.M P ⊓ zmodDef_340 ξ E z T ((InjSurjStruct dep T).card * P.A - θ * P.N) ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P

def PrimeStruct138 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : CoreArithmeticNs1034 p Ω (artinGaloisDef_1574 dep) κ) (P : ConvexMeasureNs1122) (D : ℕ) (m : TensorLiouvilleNs16 X P D), IsPrimeExistsPred44 →
  P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 dep) κ → P.R + P.Δ + 3 ≤ p →
  ∃ (h : PrimeStruct p (dep := dep) m.a.T D P.N) (χ : (ι → WittSubspaceNs46 p) → CoreArithmeticNs16 (AlgClosureLoc6 p) dep),
    (∀ y, IsMvpolyPolyLePred66 h.π (χ y) y) ∧ ∀ x y, LiesOver2 D x y → MatrixStruct84 D m.a.T h.ϱ (χ y) x

def PrimeZmodStruct6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (l : ℝ≥0) (E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n))
  (P : ConvexMeasureNs1122) (s : Finset (ι → WittSubspaceNs46 p)), ConvexMeasureLiftNs → IsPrimeZmodEventuallyPred → p ≠ 2 → (∀ i, dep i ≤ n) →
  WittSubspaceNs702 ζ ξ κ l → MatrixLinearNs1134 (fun ω α => E α ω) → P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 dep) κ →
  ∃ (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) (D : ℕ) (m : TensorLiouvilleNs16 d.polynomial_rings_eq_lem_2166 P D), ∀ y ∈ s, ∀ x, LiesOver2 D x y → ∀ T : Finset ι,
    (InjSurjStruct dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ InjSurjStruct dep T, (P.A + P.Δ - 3 - ConvexMeasureNs1770.IsConvexMeasureLePred102 p (artinGaloisDef_1574 dep) D d' β) →
      (m.a.G.core_arithmetic_prop_lem_12 {d'}).matrixLinearDef_58 (coreArithmeticDef_584 m.a.T x) ≤
        m.lift (zmodDef_340 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)

def PrimeZmodStruct2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (l : ℝ≥0) (E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n))
  (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) (P : ConvexMeasureNs1122), IsMatrixPrimeZmodEqPred2 → WittSubspaceNs702 ζ ξ κ l → P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 dep) κ →
  ∀ (z : ι → WittSubspaceNs46 p) (T : Finset ι) (a : ℝ), (InjSurjStruct dep T).Nonempty →
    ConvexMeasureNs826.matrixLinearDef_900 (d.polynomial_rings_eq_lem_2166.M P ⊓ zmodDef_340 ξ E z T a ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P) =
      ConvexMeasureNs826.matrixLinearDef_900 (d.polynomial_rings_eq_lem_2166.M P ⊓ d.polynomial_rings_eq_lem_2166.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T)) 0 a ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P)

def WittSubspaceNs844 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → WittSubspaceNs46 p), ∃ x : ConvexMeasureNs106 dep → WittSubspaceNs46 p, LiesOver2 D x y

def PrimeZmodStruct12 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (l : ℝ≥0) (E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n))
  (P : ConvexMeasureNs1122) (ok : P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 dep) κ) (h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → WittSubspaceNs46 p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → WittSubspaceNs702 ζ ξ κ l → MatrixLinearNs1134 (fun ω α => E α ω) →
  ∃ (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) (D : ℕ) (m : TensorLiouvilleNs16 d.polynomial_rings_eq_lem_2166 P D) (h : PrimeStruct p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (InjSurjStruct dep T).Nonempty →
      SumStruct146 (G.IsZmodLePred14 d ok h_eq_hyp_4572 h) y T (zmodDef_340 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)

def IsWittSubspaceEqPred546 : Prop := IsPrimeExistsPred44 → ConvexMeasureLiftNs → IsMatrixPrimeZmodEqPred2 → IsPrimeZmodEventuallyPred → PrimeStruct138 →
  PrimeZmodStruct6 → PrimeZmodStruct2 → WittSubspaceNs844 → PrimeZmodStruct12

def PrimeZmodStruct8 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (l : ℝ≥0) (E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n))
  (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) (P : ConvexMeasureNs1122) (ok : P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 dep) κ) (h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : TensorLiouvilleNs16 d.polynomial_rings_eq_lem_2166 P D)
  (h : PrimeStruct p (dep := dep) m.a.T D P.N) (s : CoreArithmeticNs3364) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → WittSubspaceNs46 p) (a : CoreArithmeticNs2806 ι V),
  CoreArithmeticNs382 → PrimeZmodStruct4 → WittSubspaceNs702 ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.ConvexMeasureSitesNs2 k →
  (∀ v T θ, a = .t v T θ → (InjSurjStruct dep T).Nonempty → SumStruct146 (G.IsZmodLePred14 d ok h_eq_hyp_4572 h) (y v) T
      (zmodDef_340 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) →
  IsWittSubspacePropPred28 (G.IsZmodLePred14 d ok h_eq_hyp_4572 h)
    ((G.CoreArithmeticNs3364.S dep s (G.absDef_576 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (matrixDef_172 ξ E (zmodDef_304 dep p) σ)) (submoduleAbsDef_4 p dep P.N y a)

def IsWittSubspaceEqPred382 : Prop := PrimeZmodStruct12 → CoreArithmeticNs382 → PrimeZmodStruct4 → PrimeZmodStruct8 → MatrixLinearNs406 → WittSubspaceStruct290

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
