module
public import Proofs.Integration.IntegralIntermediateFieldNumberFieldDefs
public import Proofs.Scheme.SchemeIntermediateFieldNumberFieldDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors

section AuxNs5246
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

def RegularOnInternal (R : Set K) (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • exteriorPower.ιMulti K g fun i => KaehlerDifferential.D L K (f j i)

def IsSmoothPlaceInternal (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def smoothMultipliers_2 (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O, IsSmoothPlaceInternal L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
    RegularOnInternal L O (algebraMap L K c • ω)}
end AuxNs5246

variable {L : Type} [Field L]

structure AuxNs4412 (A : AuxNs6036 L) (R : Type) [CommRing R] [Algebra R L] where
  left : Scheme.{0}
  hom : left ⟶ Spec (.of R)
  smooth : Smooth hom
  separated : IsSeparated hom
  fld_16 : QuasiCompact hom
  aux_sym_7162 : A.toOver.left ⟶ left
  isPullback : IsPullback aux_sym_7162 A.toOver.hom hom (Spec.map (CommRingCat.ofHom (algebraMap R L)))

namespace AuxNs4412
variable {A : AuxNs6036 L} {R : Type} [CommRing R] [Algebra R L] (𝒩 : AuxNs4412 A R)

def schemeAlgHomDef_3 : Prop := ∀ (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (.of R)) (y' : Y' ⟶ Spec (.of L)) (j : Y' ⟶ Y),
  Smooth y → IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) →
    ∀ φ : Y' ⟶ A.toOver.left, φ ≫ A.toOver.hom = y' → ∃! f : Y ⟶ 𝒩.left, f ≫ 𝒩.hom = y ∧ j ≫ f = φ ≫ 𝒩.aux_sym_7162

def aux_sym_5398 (z : 𝒩.left) : Set A.auxDef_212 :=
  {x | ∃ (U : 𝒩.left.Opens) (_ : z ∈ U) (_ : Nonempty (𝒩.aux_sym_7162 ⁻¹ᵁ U)) (s : Γ(𝒩.left, U)),
    x = A.toOver.left.germToFunctionField (𝒩.aux_sym_7162 ⁻¹ᵁ U) (𝒩.aux_sym_7162.app U s)}

def aux_decl_480 {g : ℕ} (ω : ⋀[A.auxDef_212]^g Ω[A.auxDef_212⁄L]) : Set L :=
  {c | ∀ z, RegularOnInternal L (𝒩.aux_sym_5398 z) (algebraMap L A.auxDef_212 c • ω)}
end AuxNs4412

def numberFieldLocalizationSubmonoidDef (P : ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AuxNs6036 L),
    AuxNs4412 A R → Prop) : Prop :=
  ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L] [IsScalarTower (𝓞 L) R L]
    (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : AuxNs6036 L) (𝒩 : AuxNs4412 A R), P L R A 𝒩

def aux_decl_789 : Prop := numberFieldLocalizationSubmonoidDef fun L R _ _ _ A 𝒩 => 𝒩.schemeAlgHomDef_3 ∨ IsProper 𝒩.hom →
  ∀ g, finrank A.auxDef_212 Ω[A.auxDef_212⁄L] = g → ∀ ω : ⋀[A.auxDef_212]^g Ω[A.auxDef_212⁄L],
    𝒩.aux_decl_480 ω = smoothMultipliers_2 L R ω

variable [NumberField L]

def auxDef_3860 {K L' : Type} [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} (m : AuxNs1953 L K g)
    (𝔞 : Set L') (H : ℝ) : Prop := ∃ I : FractionalIdeal (𝓞 L')⁰ L', I ≠ 0 ∧ (I : Set L') = 𝔞 ∧
  -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' +
    (∑ s : L →+* ℂ, Real.log (m.integralRingHomAlgHomDef s).toReal / 2) / finrank ℚ L) ≤ H

def AuxNs50 (L K : Type) [Field L] [Field K] [Algebra L K]
    (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop) : Prop :=
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : L →+* L₁), ∀ (L' K' : Type) [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] [Algebra K K'] (b : L₁ →+* L'),
    IsCompositumInternal (b.comp a) (algebraMap L K) (algebraMap L' K') (algebraMap K K') → P L' K'

def numberFieldFinrankDef_82 (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AuxNs6036 K),
    AuxNs1953 K A.auxDef_212 A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K),
    A.matrixRingHomComplexDef_12 → ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.algHomDef_122 w) →
    ∀ m : AuxNs1953 K A.auxDef_212 A.dim, m.AuxNs315 → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def AuxNs2072 (C : ℕ → ℕ → ℕ → ℕ) : Prop := numberFieldFinrankDef_82 C fun K _ _ A m H =>
  AuxNs50 K A.auxDef_212 fun L' K' _ _ _ _ _ =>
    auxDef_3860 m (smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K')) H

def numberFieldRingHomAlgHomDef_6 (C : ℕ → ℕ → ℕ → ℕ) : Prop := numberFieldFinrankDef_82 C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : AuxNs6036 L') [Algebra A.auxDef_212 A'.auxDef_212],
    IsCompositumInternal (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.auxDef_212 A'.auxDef_212) →
      ∀ 𝒩 : AuxNs4412 A' (𝓞 L'), 𝒩.schemeAlgHomDef_3 ∨ IsProper 𝒩.hom →
        auxDef_3860 m (𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef L' A'.auxDef_212)) H

end aux_sym_5167.aux_sym_6953.AuxNs4886
