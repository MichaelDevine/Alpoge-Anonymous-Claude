module
public import Proofs.Measure.MeasureNumberFieldKaehler
public import Proofs.Measure.MeasureIntegralIntermediateField
public import Proofs.MvPolynomial.MvpolyMatrixLinIndep3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField MeasureTheory

def numberFieldMvpolyMatrixDef_58 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ →
        ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
          (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ), AuxNs1421 τ' →
          (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ ε →
          ∀ (n : ℕ) (r : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
            (∀ᵐ z, ∑ j, c j * mvpolyMatrixRingHomDef_22 s τ' σ ε ρ ((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z = 0) →
              ∃ e : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
                ∑ j, e j * r j = 0

def numberFieldMvpolyMatrixDef_4 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → mvpolyMatrixIdealDef_3 L i τ M →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsAlgebraic L k →
          k ∈ Set.range (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ))

def auxDef_4009 : Prop :=
  matrixComplexDef_198 → measureComplexDef_3 →
    ∀ (g M : ℕ) (hM : 0 < M), numberFieldMvpolyMatrixDef_58 g M hM → numberFieldMvpolyMatrixDef_4 g M hM →
      numberFieldMvpolyMatrixDef_8 g M hM

def numberFieldMvpolyMatrixDef_7 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M ≤
          Ideal.map (MvPolynomial.map i) (mvpolyMatrixIdealDef_10 L i τ M)

def auxDef_9123 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → numberFieldMvpolyMatrixDef_7 g M

def mvpolyMatrixFinrankDef : Prop :=
  ∀ (g N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < N → 0 < k → AuxNs1421 τ →
    Module.finrank ℂ (Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (aux_sym_10374 g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (matrixComplexDef_77 N τ z) G}) ≤ (k * N ^ 2) ^ g

def matrixRingHomComplexDef_2 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ), AuxNs1421 τ →
      (mvpolyMatrixIdealDef_7 ℂ (RingHom.id ℂ) τ M σ ε).IsPrime

def auxDef_11246 : Prop :=
  matrixComplexDef_198 → matrixRingHomComplexDef_2

def mvpolyMatrixRingHomDef_27 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ), 1 ≤ g → 2 ≤ M → 2 ∣ M → AuxNs1421 τ → (∀ c, ε c ≠ 0) →
      (∃ v : Fin (g + 1) →
          MvPolynomial (aux_sym_10374 g M) ℂ ⧸ mvpolyMatrixIdealDef_7 ℂ (RingHom.id ℂ) τ M σ ε,
        AlgebraicIndependent ℂ v) ∧
      ∀ v : Fin (g + 2) →
          MvPolynomial (aux_sym_10374 g M) ℂ ⧸ mvpolyMatrixIdealDef_7 ℂ (RingHom.id ℂ) τ M σ ε,
        ¬ AlgebraicIndependent ℂ v

def auxDef_13691 : Prop :=
  matrixComplexDef_198 → matrixComplexExpDef_31 → matrixLinIndepComplexDef → mvpolyMatrixFinrankDef →
    mvpolyMatrixRingHomDef_27

def numberFieldMvpolyIdealDef_12 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι]
    (P : Ideal (MvPolynomial ι L)) (i s : L →+* ℂ),
      (Ideal.map (MvPolynomial.map i) P).IsPrime → (Ideal.map (MvPolynomial.map s) P).IsPrime

def mvpolyIdealComplexDef_52 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P Q : Ideal (MvPolynomial ι ℂ)) (n : ℕ), P.IsPrime → Q.IsPrime →
    P ≤ Q → (∃ v : Fin n → MvPolynomial ι ℂ ⧸ Q, AlgebraicIndependent ℂ v) →
    (∀ v : Fin (n + 1) → MvPolynomial ι ℂ ⧸ P, ¬ AlgebraicIndependent ℂ v) → P = Q

def auxDef_10497 : Prop :=
  matrixRingHomComplexDef_2 → ∀ (g M : ℕ) (hM : 0 < M), numberFieldMvpolyMatrixDef_4 g M hM

def auxDef_11222 : Prop :=
  matrixComplexDef_198 → measureComplexDef_3 → matrixRingHomComplexDef_2 → mvpolyMatrixRingHomDef_27 →
    numberFieldMvpolyIdealDef_12 → mvpolyIdealComplexDef_52 → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      numberFieldMvpolyMatrixDef_58 g M hM

def auxDef_3191 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), numberFieldMvpolyMatrixDef_58 0 M hM

def auxDef_6604 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → numberFieldMvpolyMatrixDef_58 g M hM) →
    auxDef_9123 → numberFieldMvpolyMatrixDef_46

end aux_sym_5167.aux_sym_6953
