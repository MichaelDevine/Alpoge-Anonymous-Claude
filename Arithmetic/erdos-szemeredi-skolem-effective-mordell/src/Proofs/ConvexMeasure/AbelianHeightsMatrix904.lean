module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsLt

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def matrixDef_904 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ) (z : Fin g → ℂ) :
    CoreArithmeticNs3768 g M → ℂ :=
  fun c => ε c * matrixDef_362 M τ z (σ c)

def IsMvpolyPolyPropPred86 {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) : Prop :=
  ∀ p : CoreArithmeticNs3768 g M → ℂ, p ≠ 0 → (∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0) →
    ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ p = κ • matrixDef_904 M τ σ ε z

def IsMvpolyPolyPropPred94 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) : Prop :=
  (∀ c, IsDiffMatrixMatrixEventuallyPred hM ρ c ∈ m.ring) ∧
    ∀ r ∈ m.ring, ∃ (d : ℕ) (A B : MvPolynomial (CoreArithmeticNs3768 g M) L), A.IsHomogeneous d ∧
      B.IsHomogeneous d ∧ ρ B ≠ 0 ∧ ((r : mvpolyPolyDef_804 hM ρ) : F) = ρ A / ρ B ∧
      ∃ β ∈ m.ring, ((β : mvpolyPolyDef_804 hM ρ) : F) = ρ (X (IsMatrixLinearLtPred38 hM)) ^ d / ρ B

def IsMeasurableMatrixLtPred : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ), Siegel τ →
    MeasurableSet (IsMatrixAbsMatrixExistsPred2 τ r) ∧ volume (IsMatrixAbsMatrixExistsPred2 τ r) < ⊤

def IsMatrixExistsPred176 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → Siegel τ → ∀ u : Fin g → ℂ,
    ∃ p q : Fin g → ℤ, u + IsMvpolyPolyMatrixLtPred12 τ M p q ∈ IsMatrixAbsMatrixExistsPred2 τ M

def IsMatrixExistsPred142 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ), 0 < M → Siegel τ → ∀ (u : Fin g → ℂ) (p q : Fin g → ℤ),
    ∃ e : ℂ, e ≠ 0 ∧ matrixDef_904 M τ σ ε (u + IsMvpolyPolyMatrixLtPred12 τ M p q) =
      e • matrixDef_904 M τ σ ε u

def IsDiffOnDiffContLePred : Prop :=
  ∀ (g : ℕ) (U A : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
    IsOpen U → MeasurableSet A → DifferentiableOn ℂ X U → ContinuousOn H U →
    ∫⁻ z, ∑' u : {u // u ∈ U ∩ A ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
      ∫⁻ u in U ∩ A, (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 * (‖H u‖₊ : ENNReal) ^ 2

def IsMvpolyPolyMatrixIffPred8 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ), (∀ a, φ (i a) = s a) →
    (∀ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ,
      (∀ z, eval (fun c => matrixDef_362 M τ z c) P = 0) ↔
        ∀ z, eval (matrixDef_904 M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    mvpolyPolyIdealDef_176 L i τ M = mvpolyPolyIdealDef_146 L s τ' M σ ε ∧
      ∀ (y : CoreArithmeticNs3768 g M → L) (inf_place_fld_8 κ₁ : ℂ), matrixDef_668 M τ = inf_place_fld_8 • (i ∘ y) →
        (fun c => ε c * matrixDef_668 M τ' (σ c)) = κ₁ • (φ ∘ matrixDef_668 M τ) →
        (fun c => ε c * matrixDef_668 M τ' (σ c)) = (κ₁ * φ inf_place_fld_8) • (s ∘ y)

def IsMvpolyPolyMatrixIffPred10 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ), (∀ c, ε c ≠ 0) → (∀ a, φ (i a) = s a) →
    IsMatrixPropPred16 L i τ M →
    (∀ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ,
      (∀ z, eval (fun c => matrixDef_362 M τ z c) P = 0) ↔
        ∀ z, eval (matrixDef_904 M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    (∀ p : CoreArithmeticNs3768 g M → ℂ, p ≠ 0 →
      (∀ P ∈ mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ' M, eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * matrixDef_362 M τ' z c) →
    ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
      IsMvpolyPolyPropPred40 L i τ M F ρ → IsMvpolyPolyPropPred86 ρ s τ' σ ε

def IsMatrixDetNormNeZeroPred : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (v : CoreArithmeticNs3768 g M → ℂ) (κ : ℂ) (b₀ : ℝ), 0 < b₀ →
    (∀ c, ‖ε c‖ = 1) → b₀ ≤ (⨆ c, ‖matrixDef_668 M τ c‖) ^ 4 * (τ.map Complex.im).det →
    (fun c => ε c * matrixDef_668 M τ (σ c)) = κ • v → κ ≠ 0

def IsMvpolyPolyCoeffExistsPred28 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F), ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 →
    ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g,
      ∃ m' : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.ring ≤ m'.ring ∧
        (∀ j, (m.coord j : mvpolyPolyDef_804 hM ρ) = m'.coord j) ∧
        (m.coeff : mvpolyPolyDef_804 hM ρ) = m'.coeff ∧ IsMvpolyPolyPropPred94 hM m'

def IsMvpolyPolyMatrixLtPred22 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g),
    Siegel τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    IsMvpolyPolyPropPred86 ρ s τ σ ε → IsMvpolyPolyPropPred94 hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ DifferentiableOn ℂ X U ∧ DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = mvpolyPolyDef_400 hM m s τ σ ε u) ∧
      ∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ IsMatrixAbsMatrixExistsPred2 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2

def IsConvexMeasureEqPred206 : Prop :=
  IsMatrixExistsPred176 → IsMatrixExistsPred142 → IsMvpolyPolyMatrixLtPred22

def IsMvpolyPolyMatrixLtPred14 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (c : ℂ),
    Siegel τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    IsMvpolyPolyPropPred86 ρ s τ σ ε → IsMvpolyPolyPropPred94 hM m →
    (∀ᵐ z, mvpolyPolyDef_400 hM m s τ σ ε z = c) →
    m.IsCoeffNormSumEqPred s ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (IsMatrixAbsMatrixExistsPred2 τ M)

def IsConvexMeasureEqPred154 : Prop :=
  IsMeasurableMatrixLtPred → IsDiffOnDiffContLePred → IsMvpolyPolyMatrixLtPred22 → IsMvpolyPolyMatrixLtPred14

def IsMvpolyPolyExistsPred14 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 0 M) L →ₐ[L] F), ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 →
    ∃ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) 0, m.Regular2

def IsMvpolyPolyMatrixExistsPred122 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∃ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2

def IsMvpolyPolyMatrixExistsPred86 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∃ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g,
          m.Regular2 ∧ ∃ h : ℝ, m.mvpolyPolyIdealDef_80 = (h : EReal)

end Arithmetic2.AbelianHeights
