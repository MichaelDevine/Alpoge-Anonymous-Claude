module
public import Proofs.Integration.IntegralMvpolyMatrix
public import Proofs.Polynomial.PolyIdealLocalization
public import Proofs.MvPolynomial.MvpolyMatrixDet71

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology

def mvpolyMatrixLinearMapDef_2 : Prop :=
  ∀ g M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧
    ∃ Φ : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ →ₗ[ℂ] ((auxDef_8359 g → ℤ) → ℂ),
      (∀ G T, Φ G T ≠ 0 → ∀ x : Fin g → ℝ, 0 ≤ ∑ p : auxDef_8359 g, (T p : ℝ) * x p.1.1 * x p.1.2) ∧
      (∀ G (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
        HasSum (fun T : auxDef_8359 g → ℤ =>
            Φ G T * exp (2 * Real.pi * I * (∑ p : auxDef_8359 g, (T p : ℂ) * τ p.1.1 p.1.2) / L))
          (aeval (aux_sym_2204 M τ) G)) ∧
      (∀ m T, IsAlgebraic ℚ (Φ (monomial m 1) T)) ∧
      ∀ G, (∀ τ, AuxNs1421 τ → aeval (aux_sym_2204 M τ) G = 0) → Φ G = 0

def mvpolySubmoduleComplexDef_3 : Prop :=
  ∀ g M : ℕ, 0 < M → ∀ G : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ,
    (∀ τ, AuxNs1421 τ → aeval (aux_sym_2204 M τ) G = 0) →
      G ∈ Submodule.span ℂ {G' | (∀ τ, AuxNs1421 τ → aeval (aux_sym_2204 M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}

def mvpolyMatrixLinIndepDef_3 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    ∀ s : Finset (MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (auxDef_1708 g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} =>
        aeval (aux_sym_2204 M τ.1) G.1) →
      (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def mvpolyComplexEvalDef_29 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ h : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ,
      (∃ τ, AuxNs1421 τ ∧ eval (aux_sym_2204 M τ) h ≠ 0) ∧
      ∀ x : aux_sym_10374 g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ,
          (∀ τ, AuxNs1421 τ → eval (aux_sym_2204 M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, AuxNs1421 τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * matrixComplexDef_138 M τ c)
            (fun f => s ^ auxDef_4242 g * auxDef_8630 M τ f)

namespace MvpolyPolyNs6

variable {g M : ℕ} {ε : Type}

def mvpolyMatrixIdealDef_4 {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ}) => F s τ.1)

def matrixComplexDef_69 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    aux_sym_10374 g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => matrixComplexDef_138 M τ c) (Sum.elim (fun f τ => auxDef_8630 M τ f) E)

def auxDef_3269 (g M : ℕ) (h_step_15634 : ε → ℕ) : aux_sym_10374 g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => auxDef_4242 g) h_step_15634)

abbrev mvpolyMatrixIdealDef_10 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (aux_sym_10374 g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  mvpolyMatrixIdealDef_4 (matrixComplexDef_69 M E)

abbrev mvpolyMatrixComplexDef_34 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (aux_sym_10374 g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ mvpolyMatrixIdealDef_10 M E

def matrixComplexDef_198 (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_step_15634 : ε → ℕ) : Prop :=
  ∃ _ : (mvpolyMatrixIdealDef_10 M E).IsPrime,
    (∀ P ∈ mvpolyMatrixIdealDef_10 M E, ∀ m,
      weightedHomogeneousComponent (auxDef_3269 g M h_step_15634) m P ∈ mvpolyMatrixIdealDef_10 M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ mvpolyMatrixIdealDef_10 M E) ∧
    (∀ s, ContinuousOn (matrixComplexDef_69 M E s) {τ | AuxNs1421 τ}) ∧
    (∀ Q ∉ mvpolyMatrixIdealDef_10 M E, ∀ τ, AuxNs1421 τ →
      τ ∈ closure {τ' | AuxNs1421 τ' ∧ aeval (fun s => matrixComplexDef_69 M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (aux_sym_10374 g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ mvpolyMatrixIdealDef_10 M E →
      IsIntegral (mvpolyMatrixComplexDef_34 M E)
        (algebraMap (mvpolyMatrixComplexDef_34 M E) (FractionRing (mvpolyMatrixComplexDef_34 M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (mvpolyMatrixComplexDef_34 M E) (FractionRing (mvpolyMatrixComplexDef_34 M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | AuxNs1421 τ} ∧ ∀ τ, AuxNs1421 τ →
        aeval (fun s => matrixComplexDef_69 M E s τ) Q * v τ =
          aeval (fun s => matrixComplexDef_69 M E s τ) P

def mvpolyPolyCoeffDef_25 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (auxDef_4242 g * (q.natDegree - i))) ∧
      ∀ τ, AuxNs1421 τ →
        (q.map (aeval (R := ℚ) (matrixComplexDef_138 M τ)).toRingHom).eval (auxDef_8630 M τ f) = 0

def auxDef_2149 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    matrixComplexDef_198 g M (ε := Empty) Empty.elim Empty.elim

end MvpolyPolyNs6

open MvpolyPolyNs6

def auxDef_12028 : Prop := mvpolyMatrixLinearMapDef_2 → mvpolySubmoduleComplexDef_3

def auxDef_4989 : Prop :=
  mvpolyMatrixLinearMapDef_2 → matrixDetComplexDef_59 → matrixDetComplexDef_61 → matrixComplexDef_142 →
    mvpolyMatrixComplexDef_8 → matrixComplexDef_187 → mvpolyMatrixLinIndepDef_3

def auxDef_557 : Prop := mvpolyMatrixLinIndepDef_3 → mvpolyComplexAevalDef_12

def auxDef_1762 : Prop :=
  matrixComplexNormDef_14 → mvpolyComplexEvalDef_29 → algHomComplexNormDef_3 → mvpolyComplexAevalDef → mvpolySubmoduleComplexDef_3 →
    matrixComplexEventuallyDef → continuousDef_22 → mvpolyMatrixComplexDef_56 → mvpolyPolyCoeffDef_25

def auxDef_10687 : Prop :=
  mvpolyPolyCoeffDef_25 → mvpolyComplexAevalDef → matrixComplexEventuallyDef → continuousDef_22 →
    mvpolyMatrixComplexDef_56 → mvpolyPolyMatrixDef_6 → auxDef_2149

end aux_sym_5167.aux_sym_6953
