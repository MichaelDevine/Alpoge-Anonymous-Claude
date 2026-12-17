module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField34

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section AuxNs2209

variable {F : Type} [Field F] [NumberField F]

def auxDef_7332 (M p : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | aux_sym_7900 v (6 * p : F) = 0 ∧
    ((0 < -aux_sym_7900 v j ∧ -aux_sym_7900 v j < M) ∨ (0 < aux_sym_7900 v j ∧ ¬ (3 : ℤ) ∣ aux_sym_7900 v j) ∨
      (0 < aux_sym_7900 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ aux_sym_7900 v (j - 1728)))}

variable {L : Type} [Field L] [NumberField L] [Algebra F L]

def algHomComapDef_4 (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal

noncomputable def auxDef_3039 (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  w.asIdeal.ramificationIdx (𝓞 F)

def AuxNs3302 (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

end AuxNs2209

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

open Classical in
def AuxNs2996 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (σ : L ≃ₐ[F] L)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) = e (M.mulVec v)

open Classical in
def weierstrassMatrixAlgHomDef {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    Subgroup (GL (Fin 2) (ZMod p)) :=
  Subgroup.closure {g | ∃ σ : L ≃ₐ[F] L, AuxNs2996 e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))}

end Torsion

open Classical in
structure aux_decl_720 (F L : Type) [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (ι : L →+* ℂ) (ζ : L) where
  e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point
  aux_sym_8880 : Function.Injective e
  fld_1920 : ∀ T, p • T = 0 → T ∈ e.range
  τ : ℍ
  lattice : ∃ Λ : PeriodPair, weierstrassComplexDef_10 (W.map (ι.comp (algebraMap F L))) Λ ∧
    (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 → ι ((e v).xRep 0) =
      Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) - ι (algebraMap F L W.b₂) / 12
  cyclotomic : ∀ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
    AuxNs2996 e σ M → σ ζ = ζ ^ M.det.val

def matrixTraceZmodDef {p : ℕ} (ψ M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ψ * M₁ = M₂ * ψ ∨ (M₁ = M₂ ∧ ∃ c : ZMod p,
    M₁ * ((2 : ZMod p) • ψ - ψ.trace • 1) = c • (((2 : ZMod p) • ψ - ψ.trace • 1) * M₁))

def numberFieldDef_56 {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | aux_sym_7900 v (6 * p : F) = 0 ∧ -(M : ℤ) < aux_sym_7900 v j₁ ∧ -(M : ℤ) < aux_sym_7900 v j₂ ∧
    (numberFieldDef_110 v j₁ ∨ numberFieldDef_110 v j₂)}

noncomputable def auxDef_7919 (p : ℕ) : ℝ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ / 3

noncomputable def auxDef_8261 (p : ℕ) : ℝ := (p : ℝ) ^ (1 / 2 : ℝ) / 10

end AuxNs3019
