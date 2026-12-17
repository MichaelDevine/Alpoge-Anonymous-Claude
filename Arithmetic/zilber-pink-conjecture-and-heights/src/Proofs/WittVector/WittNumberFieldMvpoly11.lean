module
public import Proofs.NumberField.NumberFieldMatrixDet20
public import Proofs.WittVector.WittMvpolySubmodule124
public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Height Module

structure Cone where
  θ : Type
  η : Type
  Φ : Type
  A : Type
  [h_step_4978 : Fintype θ]
  [h_step_18541 : Fintype η]
  [h_step_33610 : Fintype Φ]
  [aux_sym_5055 : Fintype A]
  [h_step_53478 : DecidableEq θ]
  [h_step_53960 : DecidableEq η]
  wt : η → ℕ
  I : Ideal (MvPolynomial (θ ⊕ η) ℤ)
  aux_sym_6678 : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I
  k₁ : ℕ
  W : Φ → MvPolynomial (θ ⊕ η) ℤ
  fld_2844 : ∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) k₁
  bound : A → Finset (θ ⊕ η)
  eqn : ∀ α, bound α → MvPolynomial (θ ⊕ η) ℤ
  aux_sym_4722 : ∀ α i, eqn α i ∈ I
  Δ : A → MvPolynomial (θ ⊕ η) ℤ
  fld_2181 : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) m
  matrix_fld_6 : ∀ α, (Matrix.of fun i j : bound α => pderiv (j : θ ⊕ η) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))

attribute [instance] Cone.h_step_4978 Cone.h_step_18541 Cone.h_step_33610 Cone.aux_sym_5055 Cone.h_step_53478 Cone.h_step_53960

namespace Cone

variable (𝒞 : Cone)

def aux_sym_257 : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt

def aux_decl_954 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S) : Prop :=
  (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit ((aeval x (𝒞.Δ α)).coeff 0)

def depth : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 2) fun _ => 1

def auxDef_208 (g e b : ℕ) : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ x : Fin d → aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) (aux_sym_1256.aux_sym_7932 p), (∀ j, 𝒞.aux_decl_954 (x j)) →
      ∃ P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) (p * e + b) ∧
          (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev (aux_sym_1256.aux_sym_7932 p) _ (x j) (P f) ≠ 0) ∧
        ∀ (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S),
          𝒞.aux_decl_954 y →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (aux_sym_1256.aux_sym_7932 p) _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (aux_sym_1256.aux_sym_7932 p) _ y (P f')) ∧
          ∀ f (t : WittVector p S), t.coeff 0 = 1 →
            ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t ^ 𝒞.aux_sym_257 l * y l) (P f) =
              ev (aux_sym_1256.aux_sym_7932 p) _ y (P f)

def matrixComplexDef_16 {g M : ℕ} (aux_sym_7857 : 𝒞.θ ≃ aux_sym_10374 g M) (value : 𝒞.η → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  Sum.elim (fun a => matrixComplexDef_138 M τ (aux_sym_7857 a)) value

def AuxNs431 (g M : ℕ) : Prop :=
  𝒞.k₁ = auxDef_4242 g ∧
    ∃ (aux_sym_7857 : 𝒞.θ ≃ aux_sym_10374 g M) (aux_sym_3847 : 𝒞.Φ ≃ Frame g M)
      (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        (∀ G ∈ 𝒞.I, aeval (𝒞.matrixComplexDef_16 aux_sym_7857 (fun y => value y τ) τ) G = 0) ∧
        (∃ α, aeval (𝒞.matrixComplexDef_16 aux_sym_7857 (fun y => value y τ) τ) (𝒞.Δ α) ≠ 0) ∧
        (∃ f, aeval (𝒞.matrixComplexDef_16 aux_sym_7857 (fun y => value y τ) τ) (𝒞.W f) ≠ 0) ∧
        ∀ f, aeval (𝒞.matrixComplexDef_16 aux_sym_7857 (fun y => value y τ) τ) (𝒞.W f) = c * auxDef_8630 M τ (aux_sym_3847 f)

end Cone

def auxDef_7227 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ (𝒞 : Cone) (b : ℕ), 𝒞.AuxNs431 g M ∧ 𝒞.auxDef_208 g (g * auxDef_4242 g - 2) b

end aux_sym_5167.aux_sym_6953
