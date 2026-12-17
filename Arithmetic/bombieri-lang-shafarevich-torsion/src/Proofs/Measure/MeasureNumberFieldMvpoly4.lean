module
public import Proofs.Measure.MeasureNumberFieldKaehler

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField MeasureTheory

def numberFieldMvpolyMatrixDef_6 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ →
          ∀ (b : aux_sym_10374 g M) (φ : aux_sym_9361 hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (aux_sym_9361 hM ρ b) a) = i a) →
              haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
              UniqueFactorizationMonoid (Localization.AtPrime (RingHom.ker φ))

def measureNumberFieldMvpolyDef (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ →
          ∀ (b : aux_sym_10374 g M) (φ : aux_sym_9361 hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (aux_sym_9361 hM ρ b) a) = i a) →
            ∀ z₀ : Fin g → ℂ,
            (∀ k : aux_sym_9361 hM ρ b, IsAlgebraic L (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) →
              ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
                ((k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z = φ k) →
            aux_sym_3667 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨auxDef_13540 hM ρ c / auxDef_13540 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                aux_sym_3667 M τ z₀ c / aux_sym_3667 M τ z₀ b) →
            haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
            ∀ s t : aux_sym_9361 hM ρ b, t ≠ 0 →
              IsRelPrime (algebraMap (aux_sym_9361 hM ρ b) (Localization.AtPrime (RingHom.ker φ)) s)
                (algebraMap (aux_sym_9361 hM ρ b) (Localization.AtPrime (RingHom.ker φ)) t) →
              (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)), IsOpen U ∧ z₀ ∈ U ∧
                AnalyticOnNhd ℂ H U ∧ ∀ᵐ z ∂(volume.restrict U),
                  mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
                    (((s : intermediateFieldMvpolyAlgHomDef_5 hM ρ) / (t : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
                      intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z = H z) →
              φ t ≠ 0

def auxDef_4078 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    numberFieldMvpolyMatrixDef_6 g M hM ∧ measureNumberFieldMvpolyDef g M hM) → measureNumberFieldMvpolyDef_2

end aux_sym_5167.aux_sym_6953
