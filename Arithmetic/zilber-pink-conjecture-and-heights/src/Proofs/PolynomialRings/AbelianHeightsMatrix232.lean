module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def matrixDef_232 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ :=
  Sum.elim (matrixDef_668 M τ) fun c => matrixDef_362 M τ z c

def matrixDef_64 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ) (z : Fin g → ℂ) :
    CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ :=
  Sum.elim (fun c => ε c * matrixDef_668 M τ (σ c)) fun c => ε c * matrixDef_362 M τ z (σ c)

def polynomialRingsDef_1158 (g M : ℕ) : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℕ :=
  Sum.elim (fun _ => 1) fun _ => 0

def mvpolyPolyDef_188 (g M : ℕ) : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

def WittSubspaceLawsNs {R : Type} [CommSemiring R]
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) R) (d e : ℕ) : Prop :=
  P.IsWeightedHomogeneous (polynomialRingsDef_1158 g M) d ∧
    P.IsWeightedHomogeneous (mvpolyPolyDef_188 g M) e

def IsMvpolyPolyPropPred54 (M : ℕ) (I : Option (Fin g) → CoreArithmeticNs3768 g M) (b : CoreArithmeticNs3768 g M)
    (A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
    eval (matrixDef_232 M τ z) B * matrixDef_878 M τ z I =
      (2 * Real.pi * Complex.I) ^ g * eval (matrixDef_232 M τ z) A * matrixDef_668 M τ b ^ 2 *
        matrixDef_362 M τ z (I none) ^ (g + 1)

def mvpolyPolyMvpolyDef_166 {L : Type} [Field L] (y : CoreArithmeticNs3768 g M → L)
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) L) :
    MvPolynomial (CoreArithmeticNs3768 g M) L :=
  aeval (Sum.elim (fun c => MvPolynomial.C (y c)) X) P

def IsMvpolyPolyMatrixExistsPred78 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (I : Option (Fin g) → CoreArithmeticNs3768 g M) (b : CoreArithmeticNs3768 g M),
      matrixDef_668 M τ b ≠ 0 → (∃ z, matrixDef_878 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) (d e : ℕ),
        WittSubspaceLawsNs A d e ∧ WittSubspaceLawsNs B d e ∧ IsMvpolyPolyPropPred54 M I b A B ∧
          ∃ z, eval (matrixDef_232 M τ z) B ≠ 0 ∧ matrixDef_878 M τ z I ≠ 0

def IsMvpolyPolyMatrixExistsPred44 (g M : ℕ) : Prop :=
  0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (I : Option (Fin g) → CoreArithmeticNs3768 g M) (b : CoreArithmeticNs3768 g M)
      (A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) (d e : ℕ),
      WittSubspaceLawsNs A d e → WittSubspaceLawsNs B d e → IsMvpolyPolyPropPred54 M I b A B →
      ∀ z, eval (matrixDef_232 M τ z) B ≠ 0 → matrixDef_878 M τ z I ≠ 0 →
      ∃ A' B' : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ,
        (∀ m, A'.coeff m ∈ mvpolyPolyDef_190 M) ∧ (∀ m, B'.coeff m ∈ mvpolyPolyDef_190 M) ∧
        WittSubspaceLawsNs A' d e ∧ WittSubspaceLawsNs B' d e ∧ IsMvpolyPolyPropPred54 M I b A' B' ∧
          eval (matrixDef_232 M τ z) B' ≠ 0

def IsMvpolyPolyMatrixExistsPred92 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (I : Option (Fin g) → CoreArithmeticNs3768 g M) (b : CoreArithmeticNs3768 g M),
      matrixDef_668 M τ b ≠ 0 → (∃ z, matrixDef_878 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ mvpolyPolyDef_190 M) ∧ (∀ m, B.coeff m ∈ mvpolyPolyDef_190 M) ∧
        WittSubspaceLawsNs A d e ∧ WittSubspaceLawsNs B d e ∧ IsMvpolyPolyPropPred54 M I b A B ∧
          ∃ z, eval (matrixDef_232 M τ z) B ≠ 0 ∧ matrixDef_878 M τ z I ≠ 0

def IsPolynomialRingsLtPred136 : Prop :=
  IsMvpolyPolyMatrixExistsPred78 → (∀ g M : ℕ, IsMvpolyPolyMatrixExistsPred44 g M) → IsMvpolyPolyMatrixExistsPred92

def IsMvpolyPolyMatrixMemPred2 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k →
    ∀ σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M, (∀ c, σ c = polynomialRingsDef_1190 hM k c) →
    ∀ (I : Option (Fin g) → CoreArithmeticNs3768 g M) (b : CoreArithmeticNs3768 g M)
      (A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ),
      (∀ m, A.coeff m ∈ mvpolyPolyDef_190 M) → (∀ m, B.coeff m ∈ mvpolyPolyDef_190 M) →
      IsMvpolyPolyPropPred54 M I b A B →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ' → ∀ z : Fin g → ℂ,
        eval (matrixDef_64 M τ' σ (IsSumLtPred22 M k) z) (B.map (φ : ℂ →+* ℂ)) *
            ((∏ s, IsSumLtPred22 M k (I s)) * matrixDef_878 M τ' z (σ ∘ I)) =
          (2 * Real.pi * Complex.I) ^ g *
            eval (matrixDef_64 M τ' σ (IsSumLtPred22 M k) z) (A.map (φ : ℂ →+* ℂ)) *
            (IsSumLtPred22 M k b * matrixDef_668 M τ' (σ b)) ^ 2 *
            (IsSumLtPred22 M k (I none) * matrixDef_362 M τ' z (σ (I none))) ^ (g + 1)

def IsDiffMatrixDetNeZeroPred : Prop :=
  ∀ (g : ℕ) (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ),
    (∀ s, DifferentiableAt ℂ (f s) z) → f none z ≠ 0 →
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => f (some j) w / f none w) z (Pi.single k 1)).det *
        f none z ^ (g + 1) =
      (Matrix.of fun s t : Option (Fin g) =>
        t.elim (f s z) fun k => fderiv ℂ (f s) z (Pi.single k 1)).det

def IsMvpolyPolyMatrixNeZeroPred2 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ),
    Siegel τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε →
    ∀ P Q : MvPolynomial (CoreArithmeticNs3768 g M) L, ρ Q ≠ 0 →
      (∀ᵐ z, mvpolyPolyDef_88 s τ' σ ε Q z ≠ 0) ∧
      (∀ᵐ z, mvpolyPolyDef_1036 s τ' σ ε ρ (ρ P / ρ Q) z =
        mvpolyPolyDef_88 s τ' σ ε P z / mvpolyPolyDef_88 s τ' σ ε Q z) ∧
      ∀ᵐ z, fderiv ℂ (mvpolyPolyDef_1036 s τ' σ ε ρ (ρ P / ρ Q)) z =
        fderiv ℂ (fun w => mvpolyPolyDef_88 s τ' σ ε P w / mvpolyPolyDef_88 s τ' σ ε Q w) z

def IsPolynomialRingsEqPred200 : Prop := IsAnalyticMatrixEqPred → IsAnalyticAbsExistsPred2 → IsMvpolyPolyMatrixNeZeroPred2

def IsMatrixExistsPred126 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → Siegel τ →
    ∀ c : CoreArithmeticNs3768 g M, ∃ z, matrixDef_362 M τ z c ≠ 0

def CoeffStruct10 : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (S : Finset K),
    IntermediateField.adjoin L (S : Set K) = ⊤ → ∀ (x : Fin g → K) (f : K),
      IsTranscendenceBasis L x → f ≠ 0 →
        ∃ m : AbelianHeightsNs168 L K g, (∀ j, (m.coord j : K) = x j) ∧ (m.coeff : K) = f

def IsMvpolyPolyIdealExistsPred34 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F), IsMvpolyPolyPropPred40 L i τ M F ρ →
      ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 →
      mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M ≤
        Ideal.map (MvPolynomial.map i) (mvpolyPolyIdealDef_176 L i τ M) →
      ∀ I : Option (Fin g) → CoreArithmeticNs3768 g M, (∃ z, matrixDef_878 M τ z I ≠ 0) →
        ∃ x : Fin g → mvpolyPolyDef_804 hM ρ,
          (∀ j, (x j : F) = ρ (X (I (some j))) / ρ (X (I none))) ∧ IsTranscendenceBasis L x

def IsMvpolyPolyExistsPred190 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : CoreArithmeticNs3768 g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (b : CoreArithmeticNs3768 g M)
    (A B : MvPolynomial (CoreArithmeticNs3768 g M) L) (e : ℕ) (x : Fin g → mvpolyPolyDef_804 hM ρ),
    A.IsHomogeneous e → B.IsHomogeneous e → ρ A ≠ 0 → ρ B ≠ 0 → y b ≠ 0 →
    ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 → IsTranscendenceBasis L x →
    ∃ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g,
      (∀ j, (m.coord j : mvpolyPolyDef_804 hM ρ) = x j) ∧
      ((m.coeff : mvpolyPolyDef_804 hM ρ) : F) = ρ B / (ρ A * algebraMap L F (y b ^ 2))

def IsPolynomialRingsEqPred302 : Prop := CoeffStruct10 → IsMvpolyPolyExistsPred190

def IsMvpolyPolyMatrixLtPred2 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : CoreArithmeticNs3768 g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (I : Option (Fin g) → CoreArithmeticNs3768 g M)
    (b : CoreArithmeticNs3768 g M) (A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) L)
    (d e : ℕ) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ) (κ : ℂ),
    WittSubspaceLawsNs A d e → WittSubspaceLawsNs B d e → y b ≠ 0 → κ ≠ 0 →
    ρ (mvpolyPolyMvpolyDef_166 y A) ≠ 0 → ρ (X (I none)) ≠ 0 →
    (∀ j, ((m.coord j : mvpolyPolyDef_804 hM ρ) : F) = ρ (X (I (some j))) / ρ (X (I none))) →
    ((m.coeff : mvpolyPolyDef_804 hM ρ) : F) =
      ρ (mvpolyPolyMvpolyDef_166 y B) / (ρ (mvpolyPolyMvpolyDef_166 y A) * algebraMap L F (y b ^ 2)) →
    Siegel τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε →
    (fun c => ε c * matrixDef_668 M τ' (σ c)) = κ • (s ∘ y) →
    (∀ z, eval (matrixDef_64 M τ' σ ε z) (B.map s) *
          ((∏ t, ε (I t)) * matrixDef_878 M τ' z (σ ∘ I)) =
        (2 * Real.pi * Complex.I) ^ g * eval (matrixDef_64 M τ' σ ε z) (A.map s) *
          (ε b * matrixDef_668 M τ' (σ b)) ^ 2 *
          (ε (I none) * matrixDef_362 M τ' z (σ (I none))) ^ (g + 1)) →
    ∀ᵐ z, mvpolyPolyDef_400 hM m s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def IsPolynomialRingsEqPred364 : Prop := IsMvpolyPolyMatrixNeZeroPred2 → IsDiffMatrixDetNeZeroPred → IsAnalyticMatrixEqPred → IsMvpolyPolyMatrixLtPred2

def IsPolynomialRingsMemPred38 : Prop :=
  ∀ (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (ζ : L), i ζ = IsPolynomialRingsLtPred52 M 1 →
    ∀ x ∈ mvpolyPolyDef_190 M, x ∈ i.range

def IsPolynomialRingsExistsPred250 : Prop :=
  IsMvpolyPolyMatrixExistsPred92 → (∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixMemPred2 g M hM) →
    IsMvpolyPolyExistsPred190 → IsMvpolyPolyMatrixLtPred2 → IsMvpolyPolyIdealExistsPred34 → IsMatrixLinearExistsPred394 →
    IsMatrixExistsPred126 → IsPolynomialRingsMemPred38 → IsCoprimeExistsPred22 → PolynomialRingsStruct22 →
    IsMatrixExistsPred8 → IsMatrixExistsPred114 → IsNormLtPred2 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → IsMvpolyPolyMatrixExistsPred110 g M hM

end Arithmetic2.AbelianHeights
