module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation4
public import Proofs.Scheme.SchemeIntermediateFieldNumberFieldDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial IsDedekindDomain NumberField MeasureTheory

variable {g M : ℕ}

def matrixComplexDef_210 (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) : Set (Fin g → ℂ) :=
  {z | ∃ p q : Fin g → ℝ, (∀ j, p j ∈ Set.Ico 0 r ∧ q j ∈ Set.Ico 0 r) ∧
    z = (fun j => (p j : ℂ)) + Matrix.mulVec τ fun j => (q j : ℂ)}

def matrixComplexDef_147 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (fun j => (M : ℂ) * p j) + Matrix.mulVec τ fun j => (M : ℂ) * q j

def measureMvpolyMatrixDef_2 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) : Prop :=
  ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧ ∀ z ∈ matrixComplexDef_210 τ' M \ Z, ∀ z' ∈ matrixComplexDef_210 τ' M \ Z,
    z ≠ z' → ∃ c, mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (ρ (X c) / ρ (X (aux_sym_5276 hM))) z ≠
      mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (ρ (X c) / ρ (X (aux_sym_5276 hM))) z'

def numberFieldKaehlerMvpolyDef {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (y : aux_sym_10374 g M → L)
    (m₀ : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (N₁ : ℕ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K'] [Algebra L' K']
    [Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'] (b : aux_sym_10374 g M)
    (a : Fin (g + 1) → aux_sym_10374 g M → L') (β : K'),
    y b ≠ 0 → mvpolyAlgHomSumDef hM ρ (a 0) ≠ (0 : K') → m₀.kaehlerAlgHomCoeffDef L' K' ≠ 0 →
    exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K'
        (mvpolyAlgHomSumDef hM ρ (a j.succ) / mvpolyAlgHomSumDef hM ρ (a 0))) =
      β • (algebraMap L K' (y b ^ 2) • m₀.kaehlerAlgHomCoeffDef L' K') →
    IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun aux_sym_7980 : Fin (g + 1) × aux_sym_10374 g M => algebraMap L' K' (a aux_sym_7980.1 aux_sym_7980.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c) /
          mvpolyAlgHomSumDef hM ρ (a 0))))
      ((N₁ : K') * β)

def intermediateFieldMvpolyFinrankDef {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (δ : ℕ) : Prop :=
  ∀ (L'' : Type) [Field L''] [Algebra L L''] (K'' : Type) [Field K''] [Algebra L'' K'']
    [Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K''] [Algebra L K''] [IsScalarTower L L'' K'']
    [IsScalarTower L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K''] (a : Fin (g + 1) → aux_sym_10374 g M → L''),
    IntermediateField.adjoin L'' (Set.range (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'')) = ⊤ →
    AlgebraicIndependent L'' (fun j : Fin g =>
      mvpolyAlgHomSumDef hM ρ (a j.succ) / mvpolyAlgHomSumDef hM ρ (a 0) : Fin g → K'') →
    FiniteDimensional (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (mvpolyAlgHomSumDef hM ρ (a j.succ) / mvpolyAlgHomSumDef hM ρ (a 0) : K''))) K'' ∧
      Module.finrank (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (mvpolyAlgHomSumDef hM ρ (a j.succ) / mvpolyAlgHomSumDef hM ρ (a 0) : K''))) K'' ≤ δ

def numberFieldMvpolyMatrixDef_16 {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (y : aux_sym_10374 g M → L)
    (N₁ : ℕ) : Prop :=
  ∃ m₀ : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, numberFieldKaehlerMvpolyDef hM ρ y m₀ N₁ ∧
    ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
      (ε : aux_sym_10374 g M → ℂ) (κ : ℂ), AuxNs1421 τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
      RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε ∧
      (fun c => ε c * matrixComplexDef_138 M τ' (σ c)) = κ • (s ∘ y) ∧
      ∀ᵐ z, mvpolyMatrixDetDef_8 hM m₀ s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def numberFieldMvpolyMatrixDef_28 (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        mvpolyMatrixIdealDef_3 L i τ M →
        ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (_ : Algebra L L₁) (i₁ : L₁ →+* ℂ),
          i₁.comp (algebraMap L L₁) = i ∧ Module.finrank L L₁ ≤ 4 ∧
          ∀ (F₁ : Type) [Field F₁] [Algebra L₁ F₁]
            (ρ₁ : MvPolynomial (aux_sym_10374 g M) L₁ →ₐ[L₁] F₁), mvpolyMatrixRingHomDef_8 L₁ i₁ τ M F₁ ρ₁ →
            numberFieldMvpolyMatrixDef_16 hM ρ₁ (algebraMap L L₁ ∘ y) N₁

def matrixDetComplexDef_7 (g M : ℕ) (b₀ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    b₀ ≤ (⨆ c, ‖matrixComplexDef_138 M τ c‖) ^ 4 * (τ.map Complex.im).det

def numberFieldMvpolyMatrixDef_8 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ), AuxNs1421 τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε →
          ∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ, (∃ c : ℂ, ∀ᵐ z, mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (k : F) z = c) →
            k ∈ Set.range (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ))

def numberFieldMvpolyMatrixDef_49 (g M : ℕ) (hM : 0 < M) (δ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → intermediateFieldMvpolyFinrankDef hM ρ δ

def numberFieldMvpolyMatrixDef_10 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ), AuxNs1421 τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε → measureMvpolyMatrixDef_2 hM ρ s τ' σ ε

def auxDef_10957 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N₁ δ : ℕ) (b₀ : ℝ), 0 < N₁ ∧ 0 < b₀ ∧ numberFieldMvpolyMatrixDef_28 g M hM N₁ ∧
      matrixDetComplexDef_7 g M b₀ ∧ numberFieldMvpolyMatrixDef_8 g M hM ∧
      numberFieldMvpolyMatrixDef_49 g M hM δ ∧ numberFieldMvpolyMatrixDef_10 g M hM

def mvpolyMatrixRingHomDef_29 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ),
    AuxNs1421 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε →
    ∀ a : L, ∀ᵐ z, mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (algebraMap L F a) z = s a

def numberFieldMvpolyMatrixDef_59 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ)
    (m m' : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (e : intermediateFieldMvpolyAlgHomDef_5 hM ρ),
    AuxNs1421 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε →
    AuxNs1953.aux_sym_198 m = e • AuxNs1953.aux_sym_198 m' →
    ∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ' σ ε z =
      mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (e : F) z * mvpolyMatrixDetDef_8 hM m' s τ' σ ε z

def numberFieldMvpolyMatrixDef_54 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ)
    (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (c : ℂ),
    AuxNs1421 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε →
    measureMvpolyMatrixDef_2 hM ρ s τ' σ ε → (∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ' σ ε z = c) →
    ENNReal.ofReal (τ'.map Complex.im).det * (‖c‖₊ : ENNReal) ^ 2 ≤ m.integralRingHomAlgHomDef s

def numberFieldMvpolyMatrixDef_33 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ)
    (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g),
    AuxNs1421 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε →
    measureMvpolyMatrixDef_2 hM ρ s τ' σ ε → m.AuxNs315 → ∃ c : ℂ, ∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ' σ ε z = c

def integralComplexDerivDef_4 : Prop :=
  ∀ (g : ℕ) (P Q : (Fin g → ℂ) → ℂ), Differentiable ℂ P → Differentiable ℂ Q → (∀ᵐ z, Q z ≠ 0) →
    (∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤) →
    ∃ H : (Fin g → ℂ) → ℂ, Differentiable ℂ H ∧ ∀ z, P z = H z * Q z

def integralNumberFieldMvpolyDef : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ)
    (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g),
    AuxNs1421 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε →
    measureMvpolyMatrixDef_2 hM ρ s τ' σ ε → m.AuxNs315 →
    ∃ P Q : (Fin g → ℂ) → ℂ, Differentiable ℂ P ∧ Differentiable ℂ Q ∧ (∀ᵐ z, Q z ≠ 0) ∧
      (∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ' σ ε z = P z / Q z) ∧
      (∀ p q, ∀ᵐ z, P (z + matrixComplexDef_147 τ' M p q) * Q z =
        P z * Q (z + matrixComplexDef_147 τ' M p q)) ∧
      ∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤

def auxDef_11318 : Prop :=
  integralComplexDerivDef_4 → integralNumberFieldMvpolyDef → numberFieldMvpolyMatrixDef_33

def numberFieldMvpolyMatrixDef_38 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ)
    (m m₀ : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (c₀ : ℂ),
    AuxNs1421 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε →
    measureMvpolyMatrixDef_2 hM ρ s τ' σ ε →
    (∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ, (∃ c : ℂ, ∀ᵐ z, mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (k : F) z = c) →
      k ∈ Set.range (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ))) →
    c₀ ≠ 0 → (∀ᵐ z, mvpolyMatrixDetDef_8 hM m₀ s τ' σ ε z = c₀) → m.AuxNs315 →
    ∃ a : L, a ≠ 0 ∧ AuxNs1953.aux_sym_198 m = algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a • AuxNs1953.aux_sym_198 m₀

def auxDef_13063 : Prop :=
  numberFieldMvpolyMatrixDef_59 → numberFieldMvpolyMatrixDef_33 → numberFieldMvpolyMatrixDef_38

def matrixDetRingHomDef_8 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (y : aux_sym_10374 g M → L) (a : L) (κ : ℂ) (b₀ : ℝ)
    (A : ENNReal), a ≠ 0 → 0 < b₀ → (∀ c, ‖ε c‖ = 1) →
    (fun c => ε c * matrixComplexDef_138 M τ' (σ c)) = κ • (s ∘ y) →
    b₀ ≤ (⨆ c, ‖matrixComplexDef_138 M τ' c‖) ^ 4 * (τ'.map Complex.im).det → A ≠ ⊤ →
    ENNReal.ofReal (τ'.map Complex.im).det *
        (‖s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g‖₊ : ENNReal) ^ 2 ≤ A →
    Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) ≤
      (1 / 2 : ℝ) * Real.log A.toReal

def numberFieldAlgHomDef_9 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m m₀ : AuxNs1953 L K g)
    (a : L) (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L L' K'] [IsScalarTower L K K'],
    AuxNs1953.aux_sym_198 m = algebraMap L K a • AuxNs1953.aux_sym_198 m₀ →
    m.kaehlerAlgHomCoeffDef L' K' = algebraMap L K' a • m₀.kaehlerAlgHomCoeffDef L' K'

def AuxNs3794 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : aux_sym_10374 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (m m₀ : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (a : L) (N₁ δ : ℕ),
    ρ (X (aux_sym_5276 hM)) ≠ 0 → y ≠ 0 → a ≠ 0 → 0 < N₁ → numberFieldKaehlerMvpolyDef hM ρ y m₀ N₁ →
    intermediateFieldMvpolyFinrankDef hM ρ δ →
    AuxNs1953.aux_sym_198 m = algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a • AuxNs1953.aux_sym_198 m₀ →
    ∀ (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
      (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K']
      [IsScalarTower L L' K'] [IsScalarTower L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K']
      (w' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap
        (IsScalarTower.toAlgHom L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K') (IsScalarTower.toAlgHom L L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K')) = ⊤ →
      IsAbovePlaceInternal w w' →
      ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
        (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
        (m.numberFieldAlgHomDef_16 w w' O).Nonempty ∧ ∀ t ∈ m.numberFieldAlgHomDef_16 w w' O,
          Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
            Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t

def numberFieldPlaceMvpolyDef_39 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → numberFieldMvpolyMatrixDef_16 hM ρ y N₁ →
        ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          ∃ a : L, a ≠ 0 ∧
            (∀ w : HeightOneSpectrum (𝓞 L),
              ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.intermediateFieldNumberFieldIdealDef w) ∧
            ∀ s : L →+* ℂ,
              ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s)

def auxDef_13304 : Prop :=
  intermediateFieldNumberFieldAlgHomDef_3 → intermediateFieldNumberFieldAlgHomDef_5 → intermediateFieldNumberFieldKaehlerDef → numberFieldAlgHomComapDef → numberFieldAlgHomDef_9 →
    AuxNs3794

def numberFieldMvpolyMatrixDef_34 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (i₁ : L₁ →+* ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
    AuxNs1421 τ → i₁.comp (algebraMap L L₁) = i → mvpolyMatrixRingHomDef_8 L i τ M F ρ →
    mvpolyMatrixIdealDef_3 L i τ M →
    (∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ))) →
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra L₁ F₁)
      (ρ₁ : MvPolynomial (aux_sym_10374 g M) L₁ →ₐ[L₁] F₁)
      (φ : intermediateFieldMvpolyAlgHomDef_5 hM ρ →+* intermediateFieldMvpolyAlgHomDef_5 hM ρ₁),
      mvpolyMatrixRingHomDef_8 L₁ i₁ τ M F₁ ρ₁ ∧ mvpolyMatrixIdealDef_3 L₁ i₁ τ M ∧
        IsCompositumInternal (algebraMap L L₁) (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ))
          (algebraMap L₁ (intermediateFieldMvpolyAlgHomDef_5 hM ρ₁)) φ

def numberFieldFinrankAlgHomDef_16 : Prop :=
  ∀ (L L₁ : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁] (ι : Type)
    [Fintype ι] (y : ι → L),
    Height.logHeight (algebraMap L L₁ ∘ y) = Module.finrank L L₁ * Height.logHeight y

end aux_sym_5167.aux_sym_6953
