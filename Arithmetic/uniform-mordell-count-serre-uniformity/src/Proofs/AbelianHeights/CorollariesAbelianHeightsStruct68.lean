module

public import Proofs.AbelianHeights.CorollariesAbelianHeights466
public import Proofs.AbelianHeights.CorollariesAbelianHeights48

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def AbelianHeightsStruct68 : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed E] [CharZero E] (S : Set E),
    S.Finite → (∀ f : E →ₐ[K] E, ∀ x ∈ S, f x ∈ S) → ∀ x ∈ S, IsAlgebraic K x

def AbsStruct10 : Prop :=
  ∀ (F : Type) [Field F] [Algebra F ℂ] (ι : AlgebraicClosure F →ₐ[F] ℂ) (W : WeierstrassCurve F)
    (n : ℕ), {T : (W.baseChange ℂ).toAffine.Point | n • T = 0}.Finite →
    ∀ T : (W.baseChange ℂ).toAffine.Point, n • T = 0 → T ∈ (Affine.Point.map (W' := W) ι).range

def IsAbelianHeightsEqPred854 : Prop := AbelianHeightsStruct68 → AbsStruct10

def PrimeInjCardStruct : Prop :=
  ∀ (A : Type) [AddCommGroup A] (p : ℕ) [Fact p.Prime], Nat.card {T : A // p • T = 0} = p ^ 2 →
    ∃ e : (Fin 2 → ZMod p) →+ A, Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def IsAbelianHeightsEqPred1134 : Prop :=
  IsAbelianHeightsEqPred752 → AbsStruct10 → PrimeInjCardStruct → IsPrimeCardNormIffPred → PrimeProdZmodStruct

def WittSubspaceNs128 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => valPrimeSpectrumDef_6 v x).Finite ∧
    (x ≠ 0 → ∑ᶠ v : HeightOneSpectrum (𝓞 F), (valPrimeSpectrumDef_6 v x : ℝ) * log (Ideal.absNorm v.asIdeal) =
      ∑ σ : F →+* ℂ, log ‖σ x‖) ∧
    Height.logHeight₁ x =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), max (-(valPrimeSpectrumDef_6 v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) +
        ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖)

def PrimeStruct116 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (p : ℕ) (T T' : W.toAffine.Point), p.Prime →
    addOrderOf T = p → addOrderOf T' = p → T' ∈ AddSubgroup.zmultiples T →
      abelianHeightsDef_502 W p T' = abelianHeightsDef_502 W p T

def PrimeStruct142 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : SchemesCurvesStruct92 W),
    p.Prime → addOrderOf T = p → (∀ σ, schemesCurvesDef_452 W σ T ∈ AddSubgroup.zmultiples T) →
      ∃ ρ : F, algebraMap F (AlgebraicClosure F) ρ =
        abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p T

def IsAbelianHeightsEqPred492 : Prop := IsAbelianHeightsEqPred752 → PrimeStruct116 → PrimeStruct142

def IsPrimeNormExistsPred10 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : SchemesCurvesStruct92 W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖σ (jInv W)‖ * ‖σ ρ‖

def IsAbelianHeightsEqPred768 : Prop := IsAbelianHeightsEqPred752 → IsPrimeNormExistsPred → IsPrimeNormExistsPred10

def IsPrimeNormExistsPred6 : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, IsPrimeSpectrumPropPred p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      IsPrimeSpectrumIdealNormIdealLtPred2 j ≤ 2 / (p + 1) * ht j + C

def IsAbelianHeightsEqPred1192 : Prop := WittSubspaceNs128 → IsPrimeNormExistsPred6

def PrimeSpectrumGaloisFinrankStruct : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)), ∃ (w : HeightOneSpectrum (𝓞 L)) (e : ℕ), 0 < e ∧
      (∀ x : F, valPrimeSpectrumDef_6 w (algebraMap F L x) = e * valPrimeSpectrumDef_6 v x) ∧ (IsGalois F L → e ∣ finrank F L)

def AbelianHeightsStruct154 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (L : IntermediateField F (AlgebraicClosure F)) (T : SchemesCurvesStruct92 W),
    (∀ σ ∈ L.fixingSubgroup, schemesCurvesDef_452 W σ T = T) → T ∈ (Affine.Point.map (W' := W) L.val).range

def PrimeSpectrumGaloisFinrankStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : SchemesCurvesStruct92 W, p • T = 0 → schemesCurvesDef_452 W σ T = T) →
      ∀ v : HeightOneSpectrum (𝓞 F), valPrimeSpectrumDef_6 v (jInv W) < 0 → (p : ℤ) ∣ valPrimeSpectrumDef_6 v (jInv W) ∨
        -((p : ℤ) ^ 2 - 1) * valPrimeSpectrumDef_6 v (jInv W) ≤ 12 * valPrimeSpectrumDef_6 v (p : F)

def IsAbelianHeightsEqPred848 : Prop :=
  IsAbelianHeightsEqPred752 → PrimeSpectrumGaloisFinrankStruct → AbelianHeightsStruct154 → PrimeSpectrumPrimeStruct4 → PrimeProdZmodStruct → PrimeSpectrumGaloisFinrankStruct2

def IsPrimeSpectrumPrimeExistsPred : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), valPrimeSpectrumDef_6 v j < 0 → (p : ℤ) ∣ valPrimeSpectrumDef_6 v j ∨
      -((p : ℤ) ^ 2 - 1) * valPrimeSpectrumDef_6 v j ≤ 12 * valPrimeSpectrumDef_6 v (p : F)) →
      IsPrimeSpectrumIdealNormIdealLtPred2 j ≤ 1 / p * ht j + C

def IsAbelianHeightsEqPred638 : Prop := WittSubspaceNs128 → IsPrimeSpectrumPrimeExistsPred

def MatrixPrimeZmodStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W), IsInjZmodEqZeroPred W p e →
      ∃ r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p), ∀ σ v,
        schemesCurvesDef_452 W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def IsFinrankExistsPred196 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : Type) [Group G]
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* G) (S : Set (AlgebraicClosure F)),
    S.Finite → (∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x) →
      ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
        finrank F L = Nat.card r.range ∧ L.fixingSubgroup = r.ker

def IsAbelianHeightsEqPred692 : Prop := MatrixPrimeZmodStruct4 → IsFinrankExistsPred196 → IsAbelianHeightsEqPred444

def IsCoprimeAbsNeZeroPred2 : Prop :=
  ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → log (naturalRadical b.natAbs) ≤ IsPrimeSpectrumIdealNormIdealLtPred2 ((a : ℚ) / b) ∧
    ht ((a : ℚ) / b) ≤ log ((max |a| |b| : ℤ) : ℝ)

def IsAbelianHeightsEqPred1066 : Prop := IsCoprimeAbsNeZeroPred2 → IsAbelianHeightsEqPred70

end Corollaries
