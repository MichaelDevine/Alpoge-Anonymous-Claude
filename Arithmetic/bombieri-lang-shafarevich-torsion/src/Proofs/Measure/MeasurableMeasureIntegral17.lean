module
public import Proofs.NumberField.NumberFieldMvpolyMatrix32

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def matrixComplexDef_204 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ) (z : Fin g → ℂ) :
    aux_sym_10374 g M → ℂ :=
  fun c => ε c * aux_sym_3667 M τ z (σ c)

def mvpolyMatrixRingHomDef_11 {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) : Prop :=
  ∀ p : aux_sym_10374 g M → ℂ, p ≠ 0 → (∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0) →
    ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ p = κ • matrixComplexDef_204 M τ σ ε z

def mvpolyAlgHomDef_13 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}
    (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) : Prop :=
  (∀ c, auxDef_13540 hM ρ c ∈ m.ring) ∧
    ∀ r ∈ m.ring, ∃ (d : ℕ) (A B : MvPolynomial (aux_sym_10374 g M) L), A.IsHomogeneous d ∧
      B.IsHomogeneous d ∧ ρ B ≠ 0 ∧ ((r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ A / ρ B ∧
      ∃ β ∈ m.ring, ((β : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ (X (aux_sym_5276 hM)) ^ d / ρ B

def measurableMeasureMatrixDef_2 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ), AuxNs1421 τ →
    MeasurableSet (matrixComplexDef_210 τ r) ∧ volume (matrixComplexDef_210 τ r) < ⊤

def matrixComplexDef_137 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → AuxNs1421 τ → ∀ u : Fin g → ℂ,
    ∃ p q : Fin g → ℤ, u + matrixComplexDef_147 τ M p q ∈ matrixComplexDef_210 τ M

def matrixComplexDef_124 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ), 0 < M → AuxNs1421 τ → ∀ (u : Fin g → ℂ) (p q : Fin g → ℤ),
    ∃ e : ℂ, e ≠ 0 ∧ matrixComplexDef_204 M τ σ ε (u + matrixComplexDef_147 τ M p q) =
      e • matrixComplexDef_204 M τ σ ε u

def measurableIntegralMatrixDef : Prop :=
  ∀ (g : ℕ) (U A : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
    IsOpen U → MeasurableSet A → DifferentiableOn ℂ X U → ContinuousOn H U →
    ∫⁻ z, ∑' u : {u // u ∈ U ∩ A ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
      ∫⁻ u in U ∩ A, (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 * (‖H u‖₊ : ENNReal) ^ 2

def mvpolyMatrixRingHomDef_19 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ), (∀ a, φ (i a) = s a) →
    (∀ P : MvPolynomial (aux_sym_10374 g M) ℂ,
      (∀ z, eval (fun c => aux_sym_3667 M τ z c) P = 0) ↔
        ∀ z, eval (matrixComplexDef_204 M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    mvpolyMatrixIdealDef_10 L i τ M = mvpolyMatrixIdealDef_7 L s τ' M σ ε ∧
      ∀ (y : aux_sym_10374 g M → L) (aux_sym_6518 κ₁ : ℂ), matrixComplexDef_138 M τ = aux_sym_6518 • (i ∘ y) →
        (fun c => ε c * matrixComplexDef_138 M τ' (σ c)) = κ₁ • (φ ∘ matrixComplexDef_138 M τ) →
        (fun c => ε c * matrixComplexDef_138 M τ' (σ c)) = (κ₁ * φ aux_sym_6518) • (s ∘ y)

def mvpolyMatrixRingHomDef_20 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ), (∀ c, ε c ≠ 0) → (∀ a, φ (i a) = s a) →
    mvpolyMatrixIdealDef_3 L i τ M →
    (∀ P : MvPolynomial (aux_sym_10374 g M) ℂ,
      (∀ z, eval (fun c => aux_sym_3667 M τ z c) P = 0) ↔
        ∀ z, eval (matrixComplexDef_204 M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    (∀ p : aux_sym_10374 g M → ℂ, p ≠ 0 →
      (∀ P ∈ mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ' M, eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * aux_sym_3667 M τ' z c) →
    ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
      mvpolyMatrixRingHomDef_8 L i τ M F ρ → mvpolyMatrixRingHomDef_11 ρ s τ' σ ε

def matrixDetComplexDef_5 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (v : aux_sym_10374 g M → ℂ) (κ : ℂ) (b₀ : ℝ), 0 < b₀ →
    (∀ c, ‖ε c‖ = 1) → b₀ ≤ (⨆ c, ‖matrixComplexDef_138 M τ c‖) ^ 4 * (τ.map Complex.im).det →
    (fun c => ε c * matrixComplexDef_138 M τ (σ c)) = κ • v → κ ≠ 0

def mvpolyAlgHomCoeffDef_5 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F), ρ (X (aux_sym_5276 hM)) ≠ 0 →
    ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g,
      ∃ m' : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.ring ≤ m'.ring ∧
        (∀ j, (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = m'.coord j) ∧
        (m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = m'.coeff ∧ mvpolyAlgHomDef_13 hM m'

def mvpolyMatrixDetDef_36 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g),
    AuxNs1421 τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    mvpolyMatrixRingHomDef_11 ρ s τ σ ε → mvpolyAlgHomDef_13 hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ DifferentiableOn ℂ X U ∧ DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = mvpolyMatrixDetDef_8 hM m s τ σ ε u) ∧
      ∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ matrixComplexDef_210 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2

def auxDef_11597 : Prop :=
  matrixComplexDef_137 → matrixComplexDef_124 → mvpolyMatrixDetDef_36

def measureMvpolyMatrixDef_3 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (c : ℂ),
    AuxNs1421 τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    mvpolyMatrixRingHomDef_11 ρ s τ σ ε → mvpolyAlgHomDef_13 hM m →
    (∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ σ ε z = c) →
    m.integralRingHomAlgHomDef s ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (matrixComplexDef_210 τ M)

def auxDef_8398 : Prop :=
  measurableMeasureMatrixDef_2 → measurableIntegralMatrixDef → mvpolyMatrixDetDef_36 → measureMvpolyMatrixDef_3

def mvpolyAlgHomDef_4 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 0 M) L →ₐ[L] F), ρ (X (aux_sym_5276 hM)) ≠ 0 →
    ∃ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) 0, m.AuxNs315

def numberFieldMvpolyMatrixDef_47 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∃ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315

def numberFieldMvpolyMatrixDef_32 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∃ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g,
          m.AuxNs315 ∧ ∃ h : ℝ, m.ringHomComplexLogDef = (h : EReal)

end aux_sym_5167.aux_sym_6953
