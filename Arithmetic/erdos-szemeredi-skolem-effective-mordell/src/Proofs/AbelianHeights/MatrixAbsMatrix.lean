module
public import Proofs.AbelianHeights.PrimeSpectrumFin
public import Proofs.ArtinGalois.AbelianHeightsPrimeSpectrumIff
public import Proofs.SchemesCurves.AbelianHeightsNumberFieldAbelianVariety

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial IsDedekindDomain NumberField MeasureTheory

variable {g M : ℕ}

def IsMatrixAbsMatrixExistsPred2 (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) : Set (Fin g → ℂ) :=
  {z | ∃ p q : Fin g → ℝ, (∀ j, p j ∈ Set.Ico 0 r ∧ q j ∈ Set.Ico 0 r) ∧
    z = (fun j => (p j : ℂ)) + Matrix.mulVec τ fun j => (q j : ℂ)}

def IsMvpolyPolyMatrixLtPred12 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (fun j => (M : ℂ) * p j) + Matrix.mulVec τ fun j => (M : ℂ) * q j

def IsMvpolyPolyPropPred128 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) : Prop :=
  ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧ ∀ z ∈ IsMatrixAbsMatrixExistsPred2 τ' M \ Z, ∀ z' ∈ IsMatrixAbsMatrixExistsPred2 τ' M \ Z,
    z ≠ z' → ∃ c, mvpolyPolyDef_1036 s τ' σ ε ρ (ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM))) z ≠
      mvpolyPolyDef_1036 s τ' σ ε ρ (ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM))) z'

def IsMvpolyPolyPropPred224 {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (y : CoreArithmeticNs3768 g M → L)
    (m₀ : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (N₁ : ℕ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K'] [Algebra L' K']
    [Algebra (mvpolyPolyDef_804 hM ρ) K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L (mvpolyPolyDef_804 hM ρ) K'] (b : CoreArithmeticNs3768 g M)
    (a : Fin (g + 1) → CoreArithmeticNs3768 g M → L') (β : K'),
    y b ≠ 0 → mvpolyPolyDef_894 hM ρ (a 0) ≠ (0 : K') → m₀.primeSpectrumCoeffDef L' K' ≠ 0 →
    exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K'
        (mvpolyPolyDef_894 hM ρ (a j.succ) / mvpolyPolyDef_894 hM ρ (a 0))) =
      β • (algebraMap L K' (y b ^ 2) • m₀.primeSpectrumCoeffDef L' K') →
    IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun IsDerivExistsPred14 : Fin (g + 1) × CoreArithmeticNs3768 g M => algebraMap L' K' (a IsDerivExistsPred14.1 IsDerivExistsPred14.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c) /
          mvpolyPolyDef_894 hM ρ (a 0))))
      ((N₁ : K') * β)

def IsMvpolyPolyPropPred12 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (δ : ℕ) : Prop :=
  ∀ (L'' : Type) [Field L''] [Algebra L L''] (K'' : Type) [Field K''] [Algebra L'' K'']
    [Algebra (mvpolyPolyDef_804 hM ρ) K''] [Algebra L K''] [IsScalarTower L L'' K'']
    [IsScalarTower L (mvpolyPolyDef_804 hM ρ) K''] (a : Fin (g + 1) → CoreArithmeticNs3768 g M → L''),
    IntermediateField.adjoin L'' (Set.range (algebraMap (mvpolyPolyDef_804 hM ρ) K'')) = ⊤ →
    AlgebraicIndependent L'' (fun j : Fin g =>
      mvpolyPolyDef_894 hM ρ (a j.succ) / mvpolyPolyDef_894 hM ρ (a 0) : Fin g → K'') →
    FiniteDimensional (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (mvpolyPolyDef_894 hM ρ (a j.succ) / mvpolyPolyDef_894 hM ρ (a 0) : K''))) K'' ∧
      Module.finrank (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (mvpolyPolyDef_894 hM ρ (a j.succ) / mvpolyPolyDef_894 hM ρ (a 0) : K''))) K'' ≤ δ

def IsMvpolyPolyPropPred62 {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (y : CoreArithmeticNs3768 g M → L)
    (N₁ : ℕ) : Prop :=
  ∃ m₀ : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, IsMvpolyPolyPropPred224 hM ρ y m₀ N₁ ∧
    ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
      (ε : CoreArithmeticNs3768 g M → ℂ) (κ : ℂ), Siegel τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
      RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε ∧
      (fun c => ε c * matrixDef_668 M τ' (σ c)) = κ • (s ∘ y) ∧
      ∀ᵐ z, mvpolyPolyDef_400 hM m₀ s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def IsFinrankMatrixExistsPred2 (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        IsMatrixPropPred16 L i τ M →
        ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (_ : Algebra L L₁) (i₁ : L₁ →+* ℂ),
          i₁.comp (algebraMap L L₁) = i ∧ Module.finrank L L₁ ≤ 4 ∧
          ∀ (F₁ : Type) [Field F₁] [Algebra L₁ F₁]
            (ρ₁ : MvPolynomial (CoreArithmeticNs3768 g M) L₁ →ₐ[L₁] F₁), IsMvpolyPolyPropPred40 L₁ i₁ τ M F₁ ρ₁ →
            IsMvpolyPolyPropPred62 hM ρ₁ (algebraMap L L₁ ∘ y) N₁

def IsMatrixDetNormLePred (g M : ℕ) (b₀ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    b₀ ≤ (⨆ c, ‖matrixDef_668 M τ c‖) ^ 4 * (τ.map Complex.im).det

def IsMvpolyPolyMatrixExistsPred18 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ), Siegel τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε →
          ∀ k : mvpolyPolyDef_804 hM ρ, (∃ c : ℂ, ∀ᵐ z, mvpolyPolyDef_1036 s τ' σ ε ρ (k : F) z = c) →
            k ∈ Set.range (algebraMap L (mvpolyPolyDef_804 hM ρ))

def IsMvpolyPolyMatrixLtPred16 (g M : ℕ) (hM : 0 < M) (δ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → IsMvpolyPolyPropPred12 hM ρ δ

def IsMvpolyPolyMatrixEqPred4 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ), Siegel τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε → IsMvpolyPolyPropPred128 hM ρ s τ' σ ε

def IsAbelianHeightsExistsPred248 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N₁ δ : ℕ) (b₀ : ℝ), 0 < N₁ ∧ 0 < b₀ ∧ IsFinrankMatrixExistsPred2 g M hM N₁ ∧
      IsMatrixDetNormLePred g M b₀ ∧ IsMvpolyPolyMatrixExistsPred18 g M hM ∧
      IsMvpolyPolyMatrixLtPred16 g M hM δ ∧ IsMvpolyPolyMatrixEqPred4 g M hM

def IsMvpolyPolyMatrixEqPred14 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε →
    ∀ a : L, ∀ᵐ z, mvpolyPolyDef_1036 s τ' σ ε ρ (algebraMap L F a) z = s a

def IsMvpolyPolyMatrixLtPred24 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ)
    (m m' : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (e : mvpolyPolyDef_804 hM ρ),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε →
    AbelianHeightsNs168.sum_eq_lem_32 m = e • AbelianHeightsNs168.sum_eq_lem_32 m' →
    ∀ᵐ z, mvpolyPolyDef_400 hM m s τ' σ ε z =
      mvpolyPolyDef_1036 s τ' σ ε ρ (e : F) z * mvpolyPolyDef_400 hM m' s τ' σ ε z

def IsMvpolyPolyMatrixLtPred20 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ)
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (c : ℂ),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε →
    IsMvpolyPolyPropPred128 hM ρ s τ' σ ε → (∀ᵐ z, mvpolyPolyDef_400 hM m s τ' σ ε z = c) →
    ENNReal.ofReal (τ'.map Complex.im).det * (‖c‖₊ : ENNReal) ^ 2 ≤ m.IsCoeffNormSumEqPred s

def IsMvpolyPolyMatrixExistsPred88 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ)
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε →
    IsMvpolyPolyPropPred128 hM ρ s τ' σ ε → m.Regular2 → ∃ c : ℂ, ∀ᵐ z, mvpolyPolyDef_400 hM m s τ' σ ε z = c

def IsDiffCompactNormExistsPred : Prop :=
  ∀ (g : ℕ) (P Q : (Fin g → ℂ) → ℂ), Differentiable ℂ P → Differentiable ℂ Q → (∀ᵐ z, Q z ≠ 0) →
    (∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤) →
    ∃ H : (Fin g → ℂ) → ℂ, Differentiable ℂ H ∧ ∀ z, P z = H z * Q z

def IsMvpolyPolyMatrixExistsPred16 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ)
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε →
    IsMvpolyPolyPropPred128 hM ρ s τ' σ ε → m.Regular2 →
    ∃ P Q : (Fin g → ℂ) → ℂ, Differentiable ℂ P ∧ Differentiable ℂ Q ∧ (∀ᵐ z, Q z ≠ 0) ∧
      (∀ᵐ z, mvpolyPolyDef_400 hM m s τ' σ ε z = P z / Q z) ∧
      (∀ p q, ∀ᵐ z, P (z + IsMvpolyPolyMatrixLtPred12 τ' M p q) * Q z =
        P z * Q (z + IsMvpolyPolyMatrixLtPred12 τ' M p q)) ∧
      ∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤

def IsAbelianHeightsEqPred928 : Prop :=
  IsDiffCompactNormExistsPred → IsMvpolyPolyMatrixExistsPred16 → IsMvpolyPolyMatrixExistsPred88

def IsMvpolyPolyMatrixLtPred10 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ)
    (m m₀ : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (c₀ : ℂ),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ ε →
    IsMvpolyPolyPropPred128 hM ρ s τ' σ ε →
    (∀ k : mvpolyPolyDef_804 hM ρ, (∃ c : ℂ, ∀ᵐ z, mvpolyPolyDef_1036 s τ' σ ε ρ (k : F) z = c) →
      k ∈ Set.range (algebraMap L (mvpolyPolyDef_804 hM ρ))) →
    c₀ ≠ 0 → (∀ᵐ z, mvpolyPolyDef_400 hM m₀ s τ' σ ε z = c₀) → m.Regular2 →
    ∃ a : L, a ≠ 0 ∧ AbelianHeightsNs168.sum_eq_lem_32 m = algebraMap L (mvpolyPolyDef_804 hM ρ) a • AbelianHeightsNs168.sum_eq_lem_32 m₀

def IsAbelianHeightsEqPred1090 : Prop :=
  IsMvpolyPolyMatrixLtPred24 → IsMvpolyPolyMatrixExistsPred88 → IsMvpolyPolyMatrixLtPred10

def IsMatrixDetNormNeZeroPred2 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (y : CoreArithmeticNs3768 g M → L) (a : L) (κ : ℂ) (b₀ : ℝ)
    (A : ENNReal), a ≠ 0 → 0 < b₀ → (∀ c, ‖ε c‖ = 1) →
    (fun c => ε c * matrixDef_668 M τ' (σ c)) = κ • (s ∘ y) →
    b₀ ≤ (⨆ c, ‖matrixDef_668 M τ' c‖) ^ 4 * (τ'.map Complex.im).det → A ≠ ⊤ →
    ENNReal.ofReal (τ'.map Complex.im).det *
        (‖s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g‖₊ : ENNReal) ^ 2 ≤ A →
    Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) ≤
      (1 / 2 : ℝ) * Real.log A.toReal

def IsAbelianHeightsEqPred334 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m m₀ : AbelianHeightsNs168 L K g)
    (a : L) (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L L' K'] [IsScalarTower L K K'],
    AbelianHeightsNs168.sum_eq_lem_32 m = algebraMap L K a • AbelianHeightsNs168.sum_eq_lem_32 m₀ →
    m.primeSpectrumCoeffDef L' K' = algebraMap L K' a • m₀.primeSpectrumCoeffDef L' K'

def WittSubspaceNs640 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : CoreArithmeticNs3768 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (m m₀ : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (a : L) (N₁ δ : ℕ),
    ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 → y ≠ 0 → a ≠ 0 → 0 < N₁ → IsMvpolyPolyPropPred224 hM ρ y m₀ N₁ →
    IsMvpolyPolyPropPred12 hM ρ δ →
    AbelianHeightsNs168.sum_eq_lem_32 m = algebraMap L (mvpolyPolyDef_804 hM ρ) a • AbelianHeightsNs168.sum_eq_lem_32 m₀ →
    ∀ (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
      (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (mvpolyPolyDef_804 hM ρ) K']
      [IsScalarTower L L' K'] [IsScalarTower L (mvpolyPolyDef_804 hM ρ) K']
      (w' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap
        (IsScalarTower.toAlgHom L (mvpolyPolyDef_804 hM ρ) K') (IsScalarTower.toAlgHom L L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap (mvpolyPolyDef_804 hM ρ) K')) = ⊤ →
      IsAbovePlace w w' →
      ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
        (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
        (m.primeSpectrumDef_46 w w' O).Nonempty ∧ ∀ t ∈ m.primeSpectrumDef_46 w w' O,
          Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
            Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t

def IsMvpolyPolyMatrixExistsPred130 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → IsMvpolyPolyPropPred62 hM ρ y N₁ →
        ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          ∃ a : L, a ≠ 0 ∧
            (∀ w : HeightOneSpectrum (𝓞 L),
              ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.PrimeSpectrumInjPrimeSpectrumStruct w) ∧
            ∀ s : L →+* ℂ,
              ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s)

def IsAbelianHeightsEqPred1116 : Prop :=
  IsPrimeSpectrumValIffPred → IsPrimeSpectrumExistsPred2 → IsPrimeSpectrumFinrankPrimeLePred → IsPrimeSpectrumEqPred → IsAbelianHeightsEqPred334 →
    WittSubspaceNs640

def IsMvpolyPolyMatrixLtPred8 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (i₁ : L₁ →+* ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
    Siegel τ → i₁.comp (algebraMap L L₁) = i → IsMvpolyPolyPropPred40 L i τ M F ρ →
    IsMatrixPropPred16 L i τ M →
    (∀ k : mvpolyPolyDef_804 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (mvpolyPolyDef_804 hM ρ))) →
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra L₁ F₁)
      (ρ₁ : MvPolynomial (CoreArithmeticNs3768 g M) L₁ →ₐ[L₁] F₁)
      (φ : mvpolyPolyDef_804 hM ρ →+* mvpolyPolyDef_804 hM ρ₁),
      IsMvpolyPolyPropPred40 L₁ i₁ τ M F₁ ρ₁ ∧ IsMatrixPropPred16 L₁ i₁ τ M ∧
        IsCompositum (algebraMap L L₁) (algebraMap L (mvpolyPolyDef_804 hM ρ))
          (algebraMap L₁ (mvpolyPolyDef_804 hM ρ₁)) φ

def IsLogHeightFinrankEqPred2 : Prop :=
  ∀ (L L₁ : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁] (ι : Type)
    [Fintype ι] (y : ι → L),
    Height.logHeight (algebraMap L L₁ ∘ y) = Module.finrank L L₁ * Height.logHeight y

end Arithmetic2.AbelianHeights
