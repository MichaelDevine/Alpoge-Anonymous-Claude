module
public import Proofs.Scheme.SchemeIntermediateFieldNumberField

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open AlgebraicGeometry NumberField IsDedekindDomain Module AuxNs4886

def intermediateFieldNumberFieldFinrankDef_63 (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AuxNs6036 K),
    AuxNs1953 K A.auxDef_212 A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.algHomDef_122 w) →
    ∀ m : AuxNs1953 K A.auxDef_212 A.dim, m.AuxNs315 → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def auxDef_4626 (C : ℕ → ℕ → ℕ → ℕ) : Prop := intermediateFieldNumberFieldFinrankDef_63 C fun K _ _ A m H =>
  AuxNs50 K A.auxDef_212 fun L' K' _ _ _ _ _ =>
    auxDef_3860 m (smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K')) H

def numberFieldRingHomAlgHomDef_22 (C : ℕ → ℕ → ℕ → ℕ) : Prop := intermediateFieldNumberFieldFinrankDef_63 C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : AuxNs6036 L') [Algebra A.auxDef_212 A'.auxDef_212],
    IsCompositumInternal (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.auxDef_212 A'.auxDef_212) →
      ∀ 𝒩 : AuxNs4412 A' (𝓞 L'), 𝒩.schemeAlgHomDef_3 ∨ IsProper 𝒩.hom →
        auxDef_3860 m (𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef L' A'.auxDef_212)) H

def finrankDef_11 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  intermediateFieldNumberFieldFinrankDef_63 C fun K _ _ _ m H => m.ringHomComplexLogDef ≤ ((finrank ℚ K * H : ℝ) : EReal)

def intermediateFieldNumberFieldAlgHomDef : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K),
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.algHomDef_122 w) ∧
    ∃ m : AuxNs1953 K A.auxDef_212 A.dim, m.AuxNs315 ∧ ∀ m' : AuxNs1953 K A.auxDef_212 A.dim,
      m'.AuxNs315 ↔ ∃ a : K, m'.kaehlerAlgHomCoeffDef K A.auxDef_212 = algebraMap K A.auxDef_212 a • m.kaehlerAlgHomCoeffDef K A.auxDef_212

end aux_sym_5167.aux_sym_6953.Dual
