import Proofs.SchemesCurves.TorsionPointsMatrixLinearNs1734

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open scoped MatrixGroups
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : Ground} (X : ℕ) (A B : AbelianVariety K)

def WittSubspaceAtPrimeNs : Prop := ∃ l : List (AbelianVariety K), l.length ≤ X ∧ ∀ B : AbelianVariety K, B.primeSpectrumDef_2 = A.primeSpectrumDef_2 →
  (∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K Algebraic2) f).Finite) → ∃ C ∈ l, Nonempty (B.toGrp ≅ C.toGrp)

def MvpolyPolyFinrankStruct : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ f : A.toGrp ⟶ B.toGrp, kernel (algebraMap K Algebraic2) f ⊆ {1} →
  ∃ f' : B.toGrp ⟶ A.toGrp, (f ≫ f').hom.hom = 𝟙 A.X ^ N

def CoreArithmeticNs22 : Prop := ∀ n, X < n → ∀ φ : CoreArithmeticNs1034 A → CoreArithmeticNs1034 B, IsSchemesCurvesEqPred118 n φ →
  (∀ s P, P ^ n = 1 → φ (arithmeticAction s P) = arithmeticAction s (φ P)) → (∀ P, P ^ n = 1 → φ P = 1 → P = 1) →
    ∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K Algebraic2) f).Finite

section
variable {A} {σ : K →+* ℂ} (u : (Fin A.primeSpectrumDef_2 → ℂ) →+ Additive (A.CoreArithmeticNs62 σ))
def SchemesCurvesStruct122 : Prop := ∃ (U : _) (t : Fin A.primeSpectrumDef_2 → Γ(A.X.left, U)), Function.Surjective u ∧
  (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => value_2 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
  ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value_2 (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

theorem abelian_heights_iff_lem_32 (Λ) : A.IsDiffOnDiffContExistsPred σ Λ ↔
    ∃ u : _ →+ Additive (A.CoreArithmeticNs62 σ), u.ker = Λ ∧ SchemesCurvesStruct122 u :=
  ⟨fun ⟨u, U, t, a, b⟩ => ⟨u, a, U, t, b⟩, fun ⟨u, a, U, t, b⟩ => ⟨u, U, t, a, b⟩⟩

def OverGround {I : Type} [Fintype I] (P : Matrix (Fin A.primeSpectrumDef_2) I ℂ) (E : Matrix I I ℤ) : Prop :=
  ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ x) = σ x) → ∀ n : ℕ, n ≠ 0 → ∀ m q : Fin 2 → I → ℤ,
    (∀ k, (u (P *ᵥ fun i => q k i / n)).toMul.left = specMap (τ : ℂ →+* ℂ) ≫ (u (P *ᵥ fun i => m k i / n)).toMul.left) →
      τ (Complex.exp (2 * Real.pi * Complex.I * ((m 0 ⬝ᵥ E *ᵥ m 1 : ℤ) / n))) =
        Complex.exp (2 * Real.pi * Complex.I * ((q 0 ⬝ᵥ E *ᵥ q 1 : ℤ) / n))
end

def WittSubspaceNs488 : Prop := ∀ σ (u : _ →+ Additive (A.CoreArithmeticNs62 σ)), SchemesCurvesStruct122 u →
  ∃ (P : _) (j : MatrixLinearNs1734 A.primeSpectrumDef_2 ℝ) (E : _), LinearRecurrenceNs4 u.ker P j ∧ IsMatrixMatrixEqPred j E ∧ E.det ≤ X ∧ OverGround u P E

def IsFinrankLePred56 : Prop := ∀ g d (K : Ground) [NumberField K] (A B : AbelianVariety K), finrank ℚ K ≤ d → A.primeSpectrumDef_2 ≤ g →
  B.primeSpectrumDef_2 ≤ g → WittSubspaceAtPrimeNs (bound g d) A ∧ MvpolyPolyFinrankStruct (bound g d) A B ∧ CoreArithmeticNs22 (bound g d) A B ∧
    WittSubspaceNs488 (bound g d) A

def IsFinrankMatrixCardExistsPred : Prop := ∀ g d, ∃ S : Finset (MatrixLinearNs1734 g ℝ), S.card ≤ bound g d ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.primeSpectrumDef_2 = g → ∀ σ Λ P (j : MatrixLinearNs1734 g ℝ),
    A.IsDiffOnDiffContExistsPred σ Λ → LinearRecurrenceNs4 Λ P j → IsLieAbelian (submoduleMatrixAbsDef j) → ∃ P', ∃ j' ∈ S, LinearRecurrenceNs4 Λ P' j'

variable {A} in
def IsMatrixZmodPropPred2 {n : ℕ} (e : Multiplicative (Fin 2 → ZMod n) →* CoreArithmeticNs1034 A) (s : Algebraic2 ≃ₐ[K] Algebraic2)
    (a : Matrix (Fin 2) (Fin 2) (ZMod n)) : Prop := ∀ v, arithmeticAction s (e (ofAdd v)) = e (ofAdd (a *ᵥ v))

def IsMatrixInjCardExistsPred : Prop := ∃ M, 0 < M ∧ M ≤ X ∧ ∀ n ≠ 0, ∀ e : Multiplicative (Fin 2 → ZMod n) →* CoreArithmeticNs1034 A, Function.Injective e →
  (∀ a : SL(2, ZMod n), (∃ Y : Matrix (Fin 2) (Fin 2) (ZMod n), a.1 = 1 + M • Y) → ∃ s ∈ commutator _, IsMatrixZmodPropPred2 e s a.1) ∧
    Nat.card (GL (Fin 2) (ZMod n)) ≤ X * Nat.card {a : GL (Fin 2) (ZMod n) | ∃ s, IsMatrixZmodPropPred2 e s a.1}

def AbelianHeightsNs194 : Prop := ∀ d (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.primeSpectrumDef_2 = 1 →
  IsSchemesCurvesExistsPred154 (IsPolynomialRingsExistsPred102 A) ℤ → IsMatrixInjCardExistsPred (bound 1 d) A

end TorsionPoints
