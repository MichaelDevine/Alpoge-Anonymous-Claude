module
public import Proofs.SchemesCurves.AbelianHeightsDiffMatrixEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Filter Asymptotics Topology

variable {g : ℕ}

def matrixDef_746 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticNs3768 g M) :
    Set (Fin g → ℂ) :=
  {z | matrixDef_362 M τ z b ≠ 0}

def matrixDef_276 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b c : CoreArithmeticNs3768 g M) :
    matrixDef_746 M τ b → ℂ :=
  fun z => matrixDef_362 M τ z c / matrixDef_362 M τ z b

def matrixDef_570 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticNs3768 g M) :
    Subalgebra ℂ (matrixDef_746 M τ b → ℂ) :=
  Algebra.adjoin ℂ (Set.range (matrixDef_276 M τ b))

def idealMatrixDef (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticNs3768 g M)
    (z₀ : matrixDef_746 M τ b) : Ideal (matrixDef_570 M τ b) :=
  RingHom.ker ((Pi.evalRingHom (fun _ : matrixDef_746 M τ b => ℂ) z₀).comp
    (matrixDef_570 M τ b).val.toRingHom)

instance h_step_hyp_42046 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : CoreArithmeticNs3768 g M) (z₀ : matrixDef_746 M τ b) : (idealMatrixDef M τ b z₀).IsPrime :=
  RingHom.ker_isPrime _

abbrev MatrixStruct86 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticNs3768 g M)
    (z₀ : matrixDef_746 M τ b) : Type :=
  Localization.AtPrime (idealMatrixDef M τ b z₀)

def matrixDef_620 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticNs3768 g M)
    (z₀ : matrixDef_746 M τ b) (I : Fin g → CoreArithmeticNs3768 g M) (j : Fin g) :
    matrixDef_570 M τ b :=
  ⟨matrixDef_276 M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩ -
    algebraMap ℂ (matrixDef_570 M τ b) (matrixDef_276 M τ b (I j) z₀)

def matrixDef_826 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticNs3768 g M)
    (I : Fin g → CoreArithmeticNs3768 g M) (z : Fin g → ℂ) : ℂ :=
  (Matrix.of fun j k : Fin g => fderiv ℂ
    (fun w => matrixDef_362 M τ w (I j) / matrixDef_362 M τ w b) z (Pi.single k 1)).det

def IsMvpolyPolyMatrixExistsPred96 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (b c : CoreArithmeticNs3768 g M) (k : Fin g),
      ∃ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ, ∀ z, matrixDef_362 M τ z b ≠ 0 →
        fderiv ℂ (fun w => matrixDef_362 M τ w c / matrixDef_362 M τ w b) z (Pi.single k 1) =
          eval (fun a => matrixDef_362 M τ z a / matrixDef_362 M τ z b) P

def IsMatrixCardExistsPred6 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ b : CoreArithmeticNs3768 g M,
      Algebra.trdeg ℂ (matrixDef_570 M τ b) ≤ Fintype.card (Fin g)

def IsMatrixPropPred38 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticNs3768 g M)
    (z₀ : matrixDef_746 M τ b) (I : Fin g → CoreArithmeticNs3768 g M) : Prop :=
  IsLocalRing.maximalIdeal (MatrixStruct86 M τ b z₀) =
    Ideal.span (Set.range fun j => algebraMap (matrixDef_570 M τ b) (MatrixStruct86 M τ b z₀)
      (matrixDef_620 M τ b z₀ I j))

def IsMatrixExistsPred170 : Prop :=
  IsMvpolyPolyMatrixExistsPred96 → IsMatrixCardExistsPred6 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (b : CoreArithmeticNs3768 g M)
        (z₀ : matrixDef_746 M τ b) (I : Fin g → CoreArithmeticNs3768 g M),
        matrixDef_826 M τ b I z₀ ≠ 0 → IsMatrixPropPred38 M τ b z₀ I

def IsMatrixPropPred32 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticNs3768 g M)
    (z₀ : matrixDef_746 M τ b) : Prop :=
  (∀ (k : ℕ) (a : matrixDef_570 M τ b),
    (fun z : matrixDef_746 M τ b => (a : matrixDef_746 M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : matrixDef_746 M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) →
    algebraMap (matrixDef_570 M τ b) (MatrixStruct86 M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (MatrixStruct86 M τ b z₀) ^ k) ∧
  ∀ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ → ∀ k : ℕ, ∃ a : matrixDef_570 M τ b,
    (fun z : matrixDef_746 M τ b => H z - (a : matrixDef_746 M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : matrixDef_746 M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k)

def IsMatrixNeZeroPred8 : Prop :=
  IsAnalyticMatrixEqPred → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (b : CoreArithmeticNs3768 g M) (z₀ : matrixDef_746 M τ b) (I : Fin g → CoreArithmeticNs3768 g M),
      matrixDef_826 M τ b I z₀ ≠ 0 → IsMatrixPropPred38 M τ b z₀ I →
        IsMatrixPropPred32 M τ b z₀

def IsMatrixPropPred50 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticNs3768 g M)
    (z₀ : matrixDef_746 M τ b) : Prop :=
  ∀ s t : matrixDef_570 M τ b,
    (∃ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ ∧
      ∀ᶠ z in 𝓝 z₀, (s : matrixDef_746 M τ b → ℂ) z = (t : matrixDef_746 M τ b → ℂ) z * H z) →
    ∃ u v : matrixDef_570 M τ b, (u : matrixDef_746 M τ b → ℂ) z₀ ≠ 0 ∧ s * u = t * v

def IsMatrixEqPred26 : Prop :=
  IsAnalyticMatrixEqPred → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (b : CoreArithmeticNs3768 g M) (z₀ : matrixDef_746 M τ b),
      IsMatrixPropPred32 M τ b z₀ → IsMatrixPropPred50 M τ b z₀

def IsMatrixExistsPred46 : Prop :=
  IsAnalyticMatrixEqPred → IsMvpolyPolyMatrixExistsPred118 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (b : CoreArithmeticNs3768 g M)
        (z₀ : matrixDef_746 M τ b), IsMatrixPropPred50 M τ b z₀) →
    IsMvpolyPolyMatrixExistsPred104

end Arithmetic2.AbelianHeights
