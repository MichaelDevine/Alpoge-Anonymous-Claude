module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def matrixComplexDef_45 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ :=
  Sum.elim (matrixComplexDef_138 M τ) fun c => aux_sym_3667 M τ z c

def matrixComplexDef_12 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ) (z : Fin g → ℂ) :
    aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ :=
  Sum.elim (fun c => ε c * matrixComplexDef_138 M τ (σ c)) fun c => ε c * aux_sym_3667 M τ z (σ c)

def auxDef_12986 (g M : ℕ) : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℕ :=
  Sum.elim (fun _ => 1) fun _ => 0

def auxDef_1758 (g M : ℕ) : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

def AuxNs499 {R : Type} [CommSemiring R]
    (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) R) (d e : ℕ) : Prop :=
  P.IsWeightedHomogeneous (auxDef_12986 g M) d ∧
    P.IsWeightedHomogeneous (auxDef_1758 g M) e

def mvpolyMatrixComplexDef_6 (M : ℕ) (I : Option (Fin g) → aux_sym_10374 g M) (b : aux_sym_10374 g M)
    (A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z : Fin g → ℂ,
    eval (matrixComplexDef_45 M τ z) B * matrixDetComplexDef_71 M τ z I =
      (2 * Real.pi * Complex.I) ^ g * eval (matrixComplexDef_45 M τ z) A * matrixComplexDef_138 M τ b ^ 2 *
        aux_sym_3667 M τ z (I none) ^ (g + 1)

def mvpolyAevalDef_41 {L : Type} [Field L] (y : aux_sym_10374 g M → L)
    (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) L) :
    MvPolynomial (aux_sym_10374 g M) L :=
  aeval (Sum.elim (fun c => MvPolynomial.C (y c)) X) P

def mvpolyMatrixComplexDef_32 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (I : Option (Fin g) → aux_sym_10374 g M) (b : aux_sym_10374 g M),
      matrixComplexDef_138 M τ b ≠ 0 → (∃ z, matrixDetComplexDef_71 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) (d e : ℕ),
        AuxNs499 A d e ∧ AuxNs499 B d e ∧ mvpolyMatrixComplexDef_6 M I b A B ∧
          ∃ z, eval (matrixComplexDef_45 M τ z) B ≠ 0 ∧ matrixDetComplexDef_71 M τ z I ≠ 0

def mvpolyMatrixComplexDef_16 (g M : ℕ) : Prop :=
  0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (I : Option (Fin g) → aux_sym_10374 g M) (b : aux_sym_10374 g M)
      (A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) (d e : ℕ),
      AuxNs499 A d e → AuxNs499 B d e → mvpolyMatrixComplexDef_6 M I b A B →
      ∀ z, eval (matrixComplexDef_45 M τ z) B ≠ 0 → matrixDetComplexDef_71 M τ z I ≠ 0 →
      ∃ A' B' : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ,
        (∀ m, A'.coeff m ∈ subfieldComplexDef M) ∧ (∀ m, B'.coeff m ∈ subfieldComplexDef M) ∧
        AuxNs499 A' d e ∧ AuxNs499 B' d e ∧ mvpolyMatrixComplexDef_6 M I b A' B' ∧
          eval (matrixComplexDef_45 M τ z) B' ≠ 0

def mvpolyMatrixComplexDef_35 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (I : Option (Fin g) → aux_sym_10374 g M) (b : aux_sym_10374 g M),
      matrixComplexDef_138 M τ b ≠ 0 → (∃ z, matrixDetComplexDef_71 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ subfieldComplexDef M) ∧ (∀ m, B.coeff m ∈ subfieldComplexDef M) ∧
        AuxNs499 A d e ∧ AuxNs499 B d e ∧ mvpolyMatrixComplexDef_6 M I b A B ∧
          ∃ z, eval (matrixComplexDef_45 M τ z) B ≠ 0 ∧ matrixDetComplexDef_71 M τ z I ≠ 0

def auxDef_11644 : Prop :=
  mvpolyMatrixComplexDef_32 → (∀ g M : ℕ, mvpolyMatrixComplexDef_16 g M) → mvpolyMatrixComplexDef_35

def mvpolyMatrixRingHomDef_26 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complexExpDef_8 M 1) = complexExpDef_8 M k →
    ∀ σ : aux_sym_10374 g M ≃ aux_sym_10374 g M, (∀ c, σ c = auxDef_13416 hM k c) →
    ∀ (I : Option (Fin g) → aux_sym_10374 g M) (b : aux_sym_10374 g M)
      (A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ),
      (∀ m, A.coeff m ∈ subfieldComplexDef M) → (∀ m, B.coeff m ∈ subfieldComplexDef M) →
      mvpolyMatrixComplexDef_6 M I b A B →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ' → ∀ z : Fin g → ℂ,
        eval (matrixComplexDef_12 M τ' σ (complexExpSumDef_5 M k) z) (B.map (φ : ℂ →+* ℂ)) *
            ((∏ s, complexExpSumDef_5 M k (I s)) * matrixDetComplexDef_71 M τ' z (σ ∘ I)) =
          (2 * Real.pi * Complex.I) ^ g *
            eval (matrixComplexDef_12 M τ' σ (complexExpSumDef_5 M k) z) (A.map (φ : ℂ →+* ℂ)) *
            (complexExpSumDef_5 M k b * matrixComplexDef_138 M τ' (σ b)) ^ 2 *
            (complexExpSumDef_5 M k (I none) * aux_sym_3667 M τ' z (σ (I none))) ^ (g + 1)

def matrixDetComplexDef_36 : Prop :=
  ∀ (g : ℕ) (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ),
    (∀ s, DifferentiableAt ℂ (f s) z) → f none z ≠ 0 →
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => f (some j) w / f none w) z (Pi.single k 1)).det *
        f none z ^ (g + 1) =
      (Matrix.of fun s t : Option (Fin g) =>
        t.elim (f s z) fun k => fderiv ℂ (f s) z (Pi.single k 1)).det

def mvpolyMatrixRingHomDef_10 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ),
    AuxNs1421 τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε →
    ∀ P Q : MvPolynomial (aux_sym_10374 g M) L, ρ Q ≠ 0 →
      (∀ᵐ z, mvpolyMatrixRingHomDef_3 s τ' σ ε Q z ≠ 0) ∧
      (∀ᵐ z, mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (ρ P / ρ Q) z =
        mvpolyMatrixRingHomDef_3 s τ' σ ε P z / mvpolyMatrixRingHomDef_3 s τ' σ ε Q z) ∧
      ∀ᵐ z, fderiv ℂ (mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (ρ P / ρ Q)) z =
        fderiv ℂ (fun w => mvpolyMatrixRingHomDef_3 s τ' σ ε P w / mvpolyMatrixRingHomDef_3 s τ' σ ε Q w) z

def auxDef_2094 : Prop := matrixComplexDef_198 → measureComplexDef_3 → mvpolyMatrixRingHomDef_10

def matrixComplexDef_109 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → AuxNs1421 τ →
    ∀ c : aux_sym_10374 g M, ∃ z, aux_sym_3667 M τ z c ≠ 0

def intermediateFieldFinsetCoeffDef : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (S : Finset K),
    IntermediateField.adjoin L (S : Set K) = ⊤ → ∀ (x : Fin g → K) (f : K),
      IsTranscendenceBasis L x → f ≠ 0 →
        ∃ m : AuxNs1953 L K g, (∀ j, (m.coord j : K) = x j) ∧ (m.coeff : K) = f

def numberFieldMvpolyMatrixDef_19 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F), mvpolyMatrixRingHomDef_8 L i τ M F ρ →
      ρ (X (aux_sym_5276 hM)) ≠ 0 →
      mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M ≤
        Ideal.map (MvPolynomial.map i) (mvpolyMatrixIdealDef_10 L i τ M) →
      ∀ I : Option (Fin g) → aux_sym_10374 g M, (∃ z, matrixDetComplexDef_71 M τ z I ≠ 0) →
        ∃ x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ,
          (∀ j, (x j : F) = ρ (X (I (some j))) / ρ (X (I none))) ∧ IsTranscendenceBasis L x

def mvpolyAlgHomCoeffDef_4 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : aux_sym_10374 g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (b : aux_sym_10374 g M)
    (A B : MvPolynomial (aux_sym_10374 g M) L) (e : ℕ) (x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ),
    A.IsHomogeneous e → B.IsHomogeneous e → ρ A ≠ 0 → ρ B ≠ 0 → y b ≠ 0 →
    ρ (X (aux_sym_5276 hM)) ≠ 0 → IsTranscendenceBasis L x →
    ∃ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g,
      (∀ j, (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = x j) ∧
      ((m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ B / (ρ A * algebraMap L F (y b ^ 2))

def auxDef_3120 : Prop := intermediateFieldFinsetCoeffDef → mvpolyAlgHomCoeffDef_4

def mvpolyMatrixRingHomDef_7 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : aux_sym_10374 g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (I : Option (Fin g) → aux_sym_10374 g M)
    (b : aux_sym_10374 g M) (A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) L)
    (d e : ℕ) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ) (κ : ℂ),
    AuxNs499 A d e → AuxNs499 B d e → y b ≠ 0 → κ ≠ 0 →
    ρ (mvpolyAevalDef_41 y A) ≠ 0 → ρ (X (I none)) ≠ 0 →
    (∀ j, ((m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ (X (I (some j))) / ρ (X (I none))) →
    ((m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) =
      ρ (mvpolyAevalDef_41 y B) / (ρ (mvpolyAevalDef_41 y A) * algebraMap L F (y b ^ 2)) →
    AuxNs1421 τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε →
    (fun c => ε c * matrixComplexDef_138 M τ' (σ c)) = κ • (s ∘ y) →
    (∀ z, eval (matrixComplexDef_12 M τ' σ ε z) (B.map s) *
          ((∏ t, ε (I t)) * matrixDetComplexDef_71 M τ' z (σ ∘ I)) =
        (2 * Real.pi * Complex.I) ^ g * eval (matrixComplexDef_12 M τ' σ ε z) (A.map s) *
          (ε b * matrixComplexDef_138 M τ' (σ b)) ^ 2 *
          (ε (I none) * aux_sym_3667 M τ' z (σ (I none))) ^ (g + 1)) →
    ∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def auxDef_3547 : Prop := mvpolyMatrixRingHomDef_10 → matrixDetComplexDef_36 → matrixComplexDef_198 → mvpolyMatrixRingHomDef_7

def ringHomComplexDef_68 : Prop :=
  ∀ (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (ζ : L), i ζ = complexExpDef_8 M 1 →
    ∀ x ∈ subfieldComplexDef M, x ∈ i.range

def auxDef_7450 : Prop :=
  mvpolyMatrixComplexDef_35 → (∀ (g M : ℕ) (hM : 0 < M), mvpolyMatrixRingHomDef_26 g M hM) →
    mvpolyAlgHomCoeffDef_4 → mvpolyMatrixRingHomDef_7 → numberFieldMvpolyMatrixDef_19 → auxDef_9123 →
    matrixComplexDef_109 → ringHomComplexDef_68 → ringHomCoprimeComplexDef → numberFieldRingHomComplexDef →
    matrixComplexOptionDef → matrixComplexFinsetDef → normDef_21 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → numberFieldMvpolyMatrixDef_42 g M hM

end aux_sym_5167.aux_sym_6953
