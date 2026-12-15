module
public import Proofs.AbelianHeights.CorollariesLocalPrimeSpectrumPrimePart3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section WittSubspaceNs360

variable {F : Type} [Field F] [NumberField F]

def IsPrimeSpectrumAbsEqZeroPred (M p : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | valPrimeSpectrumDef_6 v (6 * p : F) = 0 ∧
    ((0 < -valPrimeSpectrumDef_6 v j ∧ -valPrimeSpectrumDef_6 v j < M) ∨ (0 < valPrimeSpectrumDef_6 v j ∧ ¬ (3 : ℤ) ∣ valPrimeSpectrumDef_6 v j) ∨
      (0 < valPrimeSpectrumDef_6 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ valPrimeSpectrumDef_6 v (j - 1728)))}

variable {L : Type} [Field L] [NumberField L] [Algebra F L]

def IsPrimeSpectrumIdealPrimeSpectrumEqPred (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal

noncomputable def primeSpectrumIdealPrimeSpectrumDef (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  w.asIdeal.ramificationIdx (𝓞 F)

def IsInertiaAt (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

end WittSubspaceNs360

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

open Classical in
def AbelianHeightsOrderNs {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (σ : L ≃ₐ[F] L)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) = e (M.mulVec v)

open Classical in
def zmodZmodDef_34 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    Subgroup (GL (Fin 2) (ZMod p)) :=
  Subgroup.closure {g | ∃ σ : L ≃ₐ[F] L, AbelianHeightsOrderNs e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))}

end Torsion

open Classical in
structure IsMvpolyPolyInfPlaceExistsPred4 (F L : Type) [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (ι : L →+* ℂ) (ζ : L) where
  e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point
  inj_eq_lem_460 : Function.Injective e
  prop_fld_1518 : ∀ T, p • T = 0 → T ∈ e.range
  τ : ℍ
  lattice : ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 (W.map (ι.comp (algebraMap F L))) Λ ∧
    (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 → ι ((e v).xRep 0) =
      Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) - ι (algebraMap F L W.b₂) / 12
  cyclotomic : ∀ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
    AbelianHeightsOrderNs e σ M → σ ζ = ζ ^ M.det.val

def IsPrimeSpectrumZmodMatrixExistsPred {p : ℕ} (ψ M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ψ * M₁ = M₂ * ψ ∨ (M₁ = M₂ ∧ ∃ c : ZMod p,
    M₁ * ((2 : ZMod p) • ψ - ψ.trace • 1) = c • (((2 : ZMod p) • ψ - ψ.trace • 1) * M₁))

def primeSpectrumDef_18 {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | valPrimeSpectrumDef_6 v (6 * p : F) = 0 ∧ -(M : ℤ) < valPrimeSpectrumDef_6 v j₁ ∧ -(M : ℤ) < valPrimeSpectrumDef_6 v j₂ ∧
    (IsPrimeSpectrumLtPred v j₁ ∨ IsPrimeSpectrumLtPred v j₂)}

noncomputable def abelianHeightsDef_494 (p : ℕ) : ℝ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ / 3

noncomputable def abelianHeightsDef_514 (p : ℕ) : ℝ := (p : ℝ) ^ (1 / 2 : ℝ) / 10

end Corollaries
