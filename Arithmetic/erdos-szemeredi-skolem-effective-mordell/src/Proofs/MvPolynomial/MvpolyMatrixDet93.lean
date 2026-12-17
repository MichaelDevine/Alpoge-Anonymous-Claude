module
public import Proofs.Measure.MeasureNumberFieldKaehler

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial Filter Asymptotics Topology

variable {g : ℕ}

def auxDef_10777 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_10374 g M) :
    Set (Fin g → ℂ) :=
  {z | aux_sym_3667 M τ z b ≠ 0}

def matrixComplexDef_53 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b c : aux_sym_10374 g M) :
    auxDef_10777 M τ b → ℂ :=
  fun z => aux_sym_3667 M τ z c / aux_sym_3667 M τ z b

def matrixSubalgebraComplexDef (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_10374 g M) :
    Subalgebra ℂ (auxDef_10777 M τ b → ℂ) :=
  Algebra.adjoin ℂ (Set.range (matrixComplexDef_53 M τ b))

def matrixIdealRingHomDef (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_10374 g M)
    (z₀ : auxDef_10777 M τ b) : Ideal (matrixSubalgebraComplexDef M τ b) :=
  RingHom.ker ((Pi.evalRingHom (fun _ : auxDef_10777 M τ b => ℂ) z₀).comp
    (matrixSubalgebraComplexDef M τ b).val.toRingHom)

instance h_step_37087 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : aux_sym_10374 g M) (z₀ : auxDef_10777 M τ b) : (matrixIdealRingHomDef M τ b z₀).IsPrime :=
  RingHom.ker_isPrime _

abbrev matrixLocalizationComplexDef (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_10374 g M)
    (z₀ : auxDef_10777 M τ b) : Type :=
  Localization.AtPrime (matrixIdealRingHomDef M τ b z₀)

def matrixAlgHomComplexDef_6 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_10374 g M)
    (z₀ : auxDef_10777 M τ b) (I : Fin g → aux_sym_10374 g M) (j : Fin g) :
    matrixSubalgebraComplexDef M τ b :=
  ⟨matrixComplexDef_53 M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩ -
    algebraMap ℂ (matrixSubalgebraComplexDef M τ b) (matrixComplexDef_53 M τ b (I j) z₀)

def matrixDetComplexDef_63 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_10374 g M)
    (I : Fin g → aux_sym_10374 g M) (z : Fin g → ℂ) : ℂ :=
  (Matrix.of fun j k : Fin g => fderiv ℂ
    (fun w => aux_sym_3667 M τ w (I j) / aux_sym_3667 M τ w b) z (Pi.single k 1)).det

def mvpolyMatrixComplexDef_37 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ (b c : aux_sym_10374 g M) (k : Fin g),
      ∃ P : MvPolynomial (aux_sym_10374 g M) ℂ, ∀ z, aux_sym_3667 M τ z b ≠ 0 →
        fderiv ℂ (fun w => aux_sym_3667 M τ w c / aux_sym_3667 M τ w b) z (Pi.single k 1) =
          eval (fun a => aux_sym_3667 M τ z a / aux_sym_3667 M τ z b) P

def matrixComplexCardDef_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ b : aux_sym_10374 g M,
      Algebra.trdeg ℂ (matrixSubalgebraComplexDef M τ b) ≤ Fintype.card (Fin g)

def matrixIdealLocalRingDef (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_10374 g M)
    (z₀ : auxDef_10777 M τ b) (I : Fin g → aux_sym_10374 g M) : Prop :=
  IsLocalRing.maximalIdeal (matrixLocalizationComplexDef M τ b z₀) =
    Ideal.span (Set.range fun j => algebraMap (matrixSubalgebraComplexDef M τ b) (matrixLocalizationComplexDef M τ b z₀)
      (matrixAlgHomComplexDef_6 M τ b z₀ I j))

def matrixComplexDef_133 : Prop :=
  mvpolyMatrixComplexDef_37 → matrixComplexCardDef_2 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ (b : aux_sym_10374 g M)
        (z₀ : auxDef_10777 M τ b) (I : Fin g → aux_sym_10374 g M),
        matrixDetComplexDef_63 M τ b I z₀ ≠ 0 → matrixIdealLocalRingDef M τ b z₀ I

def matrixLocalRingAlgHomDef (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_10374 g M)
    (z₀ : auxDef_10777 M τ b) : Prop :=
  (∀ (k : ℕ) (a : matrixSubalgebraComplexDef M τ b),
    (fun z : auxDef_10777 M τ b => (a : auxDef_10777 M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : auxDef_10777 M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) →
    algebraMap (matrixSubalgebraComplexDef M τ b) (matrixLocalizationComplexDef M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (matrixLocalizationComplexDef M τ b z₀) ^ k) ∧
  ∀ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ → ∀ k : ℕ, ∃ a : matrixSubalgebraComplexDef M τ b,
    (fun z : auxDef_10777 M τ b => H z - (a : auxDef_10777 M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : auxDef_10777 M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k)

def matrixComplexDef_73 : Prop :=
  matrixComplexDef_198 → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ (b : aux_sym_10374 g M) (z₀ : auxDef_10777 M τ b) (I : Fin g → aux_sym_10374 g M),
      matrixDetComplexDef_63 M τ b I z₀ ≠ 0 → matrixIdealLocalRingDef M τ b z₀ I →
        matrixLocalRingAlgHomDef M τ b z₀

def matrixComplexAnalyticDef_4 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_10374 g M)
    (z₀ : auxDef_10777 M τ b) : Prop :=
  ∀ s t : matrixSubalgebraComplexDef M τ b,
    (∃ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ ∧
      ∀ᶠ z in 𝓝 z₀, (s : auxDef_10777 M τ b → ℂ) z = (t : auxDef_10777 M τ b → ℂ) z * H z) →
    ∃ u v : matrixSubalgebraComplexDef M τ b, (u : auxDef_10777 M τ b → ℂ) z₀ ≠ 0 ∧ s * u = t * v

def matrixComplexDef_62 : Prop :=
  matrixComplexDef_198 → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ (b : aux_sym_10374 g M) (z₀ : auxDef_10777 M τ b),
      matrixLocalRingAlgHomDef M τ b z₀ → matrixComplexAnalyticDef_4 M τ b z₀

def matrixComplexDef_43 : Prop :=
  matrixComplexDef_198 → numberFieldMvpolyMatrixDef_46 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ (b : aux_sym_10374 g M)
        (z₀ : auxDef_10777 M τ b), matrixComplexAnalyticDef_4 M τ b z₀) →
    measureNumberFieldMvpolyDef_2

end aux_sym_5167.aux_sym_6953
