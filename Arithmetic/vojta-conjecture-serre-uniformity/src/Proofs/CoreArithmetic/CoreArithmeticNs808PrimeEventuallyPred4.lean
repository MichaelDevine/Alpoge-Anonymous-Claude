import Proofs.CoreArithmetic.CoreArithmeticNs808Zmod118

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 Arithmetic2.AllDegreesForm CoreArithmeticNs3666

def IsPrimeEventuallyPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : ConvexMeasureNs826.{0} (MatrixLinearNs370.AlgClosureLoc6 p)} {κ : ℝ}
  (X : MatrixLinearNs850 m Ω κ) {Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ), p ≠ 2 →
    ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : WittSubspaceOverNs (n := m + 1) (fun z => (X.CombinatoricsGraphNs350 z).map h) D c,
      ∀ ξ, u.U ξ = coeffZmodWittDef (fun z => (X.CombinatoricsGraphNs350 z).map h) D ξ

def IsPrimeCardZmodExistsPred : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → towerBound → ZMod (p ^ n)) (d : ArtinGaloisNs2300 ζ κ j E)
  (D c : ℕ) (u : ∀ β, WittSubspaceOverNs (d.convexMeasureDef_42 β) D c),
    ∃ w : ConvexMeasureModNs2 d.polynomial_rings_eq_lem_2166 D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = wittSubspaceDef_898 fun β => ((u β).U (ξ β)).1

def WittSubspaceNs144 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → WittSubspaceNs46 p), IsFrame (Matrix.of (G.matrix_linear_exists_lem dep y fun α : G.MatrixLinearNs1586 dep => Pi.single α (1 : WittSubspaceNs46 p)))

def IsMatrixPrimeZmodEqZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n)
  (ξ : MatrixZmodStruct10 W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n))
  (y : ι → WittSubspaceNs46 p) (hj : ∀ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, β.1.2 < n), MatrixSumZmodStruct8 ζ ξ κ → MatrixLinearNs1134 (fun ω α => E α ω) →
    IsFrame (Matrix.of (G.matrix_linear_exists_lem dep y fun α : G.MatrixLinearNs1586 dep => Pi.single α (1 : WittSubspaceNs46 p))) →
    zmodDef_118 ξ E y ∅ = 0 ∧ ∀ (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) (T : Finset (WittSubspaceNs1048.ConvexMeasureNs106 dep)), β ∉ T →
      zmodDef_118 ξ E y (insert β T) =
        ξ E (matrixDef_474 β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1) ⊞₂ zmodDef_118 ξ E y T

def CombinatoricsGraphNs548 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → towerBound → ZMod (p ^ n)) (d : ArtinGaloisNs2300 ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, WittSubspaceOverNs (d.convexMeasureDef_42 β) D c) (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = t β ⊞₂ cone T) →
    (∀ β, HasHasseSchmidtDerivationKernel ((u β).U (ξ β)).1 (d.convexMeasureDef_42 β 0).up (t β) ε) →
    ∀ T, HasHasseSchmidtDerivationKernel (wittSubspaceDef_898 fun β => ((u β).U (ξ β)).1) (artinGaloisDef_1050 ζ j E 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0) (cone T) (T.card * ε)

def IsCoreArithmeticEqPred2354 : Prop :=
  IsPrimeEventuallyPred4 → IsPrimeCardZmodExistsPred → WittSubspaceNs144 → IsMatrixPrimeZmodEqZeroPred → CombinatoricsGraphNs548 → IsPrimeZmodEventuallyPred

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
