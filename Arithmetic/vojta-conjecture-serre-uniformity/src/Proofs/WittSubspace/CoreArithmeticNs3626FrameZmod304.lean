import Proofs.WittSubspace.AllDegreesFormAlgebraLiesOver2
import Proofs.ConvexMeasure.ConstantFamilyPrimeZmodLe

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (primeZmodDef_40)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]

def zmodDef_304 : G.MatrixLinearNs1586 dep → G.MatrixLinearNs1586 dep → WittSubspaceNs46 p := fun α => Pi.single α 1

variable {dep p} [NeZero p] {W : primeZmodDef_40 p} {n : ℕ}

def zmodDef_340 (ξ : MatrixZmodStruct10 W n) (E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n)) (z : ι → WittSubspaceNs46 p) (T : Finset ι) (a : ℝ) :
    W.M.Sub Unit :=
  matrixDef_172 ξ E (zmodDef_304 dep p) 1 ⟨z, polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T), 0, a⟩
end Frame

section Constants
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def IsMatrixPrimeZmodLePred (n k : ℕ) (s : CoreArithmeticNs3364) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (σ : ℝ) (l : ℝ≥0)
    {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (w : G.MatrixLinearNs1586 dep → A → WittSubspaceNs46 p) {V : Type}
    (y : V → ι → WittSubspaceNs46 p), WittSubspaceNs702 ζ ξ (σ ^ 2) l → MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame (Matrix.of w) → σ₀ ≤ σ →
    σ ^ 3 ≤ p → v₀ ≤ wittSubspaceDef_712 ξ Z w σ s ∧ ∀ x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), x.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) → x'.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) →
      absDef_456 x + absDef_456 x' ≤ k →
      |ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (wittSubspaceDef_966 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        wittSubspaceDef_712 ξ Z w σ s * finrankDef_26 p dep (s.N * σ) y x x'| ≤ 1 / k * wittSubspaceDef_712 ξ Z w σ s

def IsPrimeZmodLePred16 (n k : ℕ) (s : CoreArithmeticNs3364) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (σ : ℝ) (l : ℝ≥0)
    (E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n)) {V : Type} (y : V → ι → WittSubspaceNs46 p), WittSubspaceNs702 ζ ξ (σ ^ 2) l →
    MatrixLinearNs1134 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ wittSubspaceDef_712 ξ E (zmodDef_304 dep p) σ s ∧ ∀ x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), x.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) →
      x'.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) → absDef_456 x + absDef_456 x' ≤ k →
      |ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ E (zmodDef_304 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (wittSubspaceDef_966 ξ E (zmodDef_304 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        wittSubspaceDef_712 ξ E (zmodDef_304 dep p) σ s * finrankDef_26 p dep (s.N * σ) y x x'| ≤
        1 / k * wittSubspaceDef_712 ξ E (zmodDef_304 dep p) σ s
end Constants

def MatrixLinearNs2520 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamily.absDef dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamily.coreArithmeticDef_2894 (E.ConstantFamily.absDef dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : ConvexMeasureNs1122, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) P.N)) →
  IsMatrixPrimeZmodLePred dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def WittSubspaceStruct290 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamily.absDef dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamily.coreArithmeticDef_2894 (E.ConstantFamily.absDef dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : ConvexMeasureNs1122, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) P.N)) →
  IsPrimeZmodLePred16 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
