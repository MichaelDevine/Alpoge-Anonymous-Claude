module
public import Proofs.SchemesCurves.AbelianHeightsDiffMatrixEq
public import Proofs.AbelianHeights.MatrixAbsMatrix
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix128

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField MeasureTheory

def IsMvpolyPolyMatrixEqPred16 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ →
        ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
          (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ), Siegel τ' →
          (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε →
          ∀ (n : ℕ) (r : Fin n → mvpolyPolyDef_804 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
            (∀ᵐ z, ∑ j, c j * mvpolyPolyDef_1036 s τ' σ ε ρ ((r j : mvpolyPolyDef_804 hM ρ) : F) z = 0) →
              ∃ e : Fin n → mvpolyPolyDef_804 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
                ∑ j, e j * r j = 0

def IsMvpolyPolyMatrixExistsPred8 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → IsMatrixPropPred16 L i τ M →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ k : mvpolyPolyDef_804 hM ρ, IsAlgebraic L k →
          k ∈ Set.range (algebraMap L (mvpolyPolyDef_804 hM ρ))

def IsMatrixLinearLtPred22 : Prop :=
  IsAnalyticMatrixEqPred → IsAnalyticAbsExistsPred2 →
    ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixEqPred16 g M hM → IsMvpolyPolyMatrixExistsPred8 g M hM →
      IsMvpolyPolyMatrixExistsPred18 g M hM

def IsMvpolyPolyIdealExistsPred6 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M ≤
          Ideal.map (MvPolynomial.map i) (mvpolyPolyIdealDef_176 L i τ M)

def IsMatrixLinearExistsPred394 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → IsMvpolyPolyIdealExistsPred6 g M

def IsMvpolyPolyFinrankExistsPred114 : Prop :=
  ∀ (g N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < N → 0 < k → Siegel τ →
    Module.finrank ℂ (Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (matrixMatrixDef_128 N τ z) G}) ≤ (k * N ^ 2) ^ g

def IsMatrixPrimeEqPred : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ), Siegel τ →
      (mvpolyPolyIdealDef_146 ℂ (RingHom.id ℂ) τ M σ ε).IsPrime

def IsMatrixLinearEqPred1578 : Prop :=
  IsAnalyticMatrixEqPred → IsMatrixPrimeEqPred

def IsMvpolyPolyMatrixExistsPred126 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ), 1 ≤ g → 2 ≤ M → 2 ∣ M → Siegel τ → (∀ c, ε c ≠ 0) →
      (∃ v : Fin (g + 1) →
          MvPolynomial (CoreArithmeticNs3768 g M) ℂ ⧸ mvpolyPolyIdealDef_146 ℂ (RingHom.id ℂ) τ M σ ε,
        AlgebraicIndependent ℂ v) ∧
      ∀ v : Fin (g + 2) →
          MvPolynomial (CoreArithmeticNs3768 g M) ℂ ⧸ mvpolyPolyIdealDef_146 ℂ (RingHom.id ℂ) τ M σ ε,
        ¬ AlgebraicIndependent ℂ v

def IsMatrixLinearEqPred1942 : Prop :=
  IsAnalyticMatrixEqPred → IsMatrixEqPred70 → IsLinIndepMatrixDerivLtPred → IsMvpolyPolyFinrankExistsPred114 →
    IsMvpolyPolyMatrixExistsPred126

def MvpolyPolyIdealStruct168 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι]
    (P : Ideal (MvPolynomial ι L)) (i s : L →+* ℂ),
      (Ideal.map (MvPolynomial.map i) P).IsPrime → (Ideal.map (MvPolynomial.map s) P).IsPrime

def MvpolyPolyIdealStruct134 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P Q : Ideal (MvPolynomial ι ℂ)) (n : ℕ), P.IsPrime → Q.IsPrime →
    P ≤ Q → (∃ v : Fin n → MvPolynomial ι ℂ ⧸ Q, AlgebraicIndependent ℂ v) →
    (∀ v : Fin (n + 1) → MvPolynomial ι ℂ ⧸ P, ¬ AlgebraicIndependent ℂ v) → P = Q

def IsMatrixLinearLtPred58 : Prop :=
  IsMatrixPrimeEqPred → ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixExistsPred8 g M hM

def IsMatrixLinearLePred124 : Prop :=
  IsAnalyticMatrixEqPred → IsAnalyticAbsExistsPred2 → IsMatrixPrimeEqPred → IsMvpolyPolyMatrixExistsPred126 →
    MvpolyPolyIdealStruct168 → MvpolyPolyIdealStruct134 → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      IsMvpolyPolyMatrixEqPred16 g M hM

def IsMatrixLinearLtPred16 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixEqPred16 0 M hM

def IsMatrixLinearExistsPred268 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → IsMvpolyPolyMatrixEqPred16 g M hM) →
    IsMatrixLinearExistsPred394 → IsMvpolyPolyMatrixExistsPred118

end Arithmetic2.AbelianHeights
