module
public import Proofs.SchemesCurves.AbelianHeightsDiffMatrixEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField MeasureTheory

def IsMvpolyPolyMatrixEqPred2 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ →
          ∀ (b : CoreArithmeticNs3768 g M) (φ : mvpolyPolyDef_1234 hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (mvpolyPolyDef_1234 hM ρ b) a) = i a) →
              haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
              UniqueFactorizationMonoid (Localization.AtPrime (RingHom.ker φ))

def IsMvpolyPolyMatrixEqPred6 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ →
          ∀ (b : CoreArithmeticNs3768 g M) (φ : mvpolyPolyDef_1234 hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (mvpolyPolyDef_1234 hM ρ b) a) = i a) →
            ∀ z₀ : Fin g → ℂ,
            (∀ k : mvpolyPolyDef_1234 hM ρ b, IsAlgebraic L (k : mvpolyPolyDef_804 hM ρ) →
              ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ
                ((k : mvpolyPolyDef_804 hM ρ) : F) z = φ k) →
            matrixDef_362 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                matrixDef_362 M τ z₀ c / matrixDef_362 M τ z₀ b) →
            haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
            ∀ s t : mvpolyPolyDef_1234 hM ρ b, t ≠ 0 →
              IsRelPrime (algebraMap (mvpolyPolyDef_1234 hM ρ b) (Localization.AtPrime (RingHom.ker φ)) s)
                (algebraMap (mvpolyPolyDef_1234 hM ρ b) (Localization.AtPrime (RingHom.ker φ)) t) →
              (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)), IsOpen U ∧ z₀ ∈ U ∧
                AnalyticOnNhd ℂ H U ∧ ∀ᵐ z ∂(volume.restrict U),
                  mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ
                    (((s : mvpolyPolyDef_804 hM ρ) / (t : mvpolyPolyDef_804 hM ρ) :
                      mvpolyPolyDef_804 hM ρ) : F) z = H z) →
              φ t ≠ 0

def IsPolynomialRingsExistsPred136 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    IsMvpolyPolyMatrixEqPred2 g M hM ∧ IsMvpolyPolyMatrixEqPred6 g M hM) → IsMvpolyPolyMatrixExistsPred104

end Arithmetic2.AbelianHeights
