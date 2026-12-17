module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank12

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open NumberField IsDedekindDomain Module AuxNs4886

def AuxNs5120 (K : Type) [Field K] [NumberField K] (A : AuxNs6036 K) (m : AuxNs1953 K A.auxDef_212 A.dim)
    (H : ℝ) : Prop := auxDef_3860 m (smoothMultipliers_2 K (𝓞 K) (m.kaehlerAlgHomCoeffDef K A.auxDef_212)) H ∧
  ∀ 𝒩 : AuxNs4412 A (𝓞 K), 𝒩.schemeAlgHomDef_3 → auxDef_3860 m (𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef K A.auxDef_212)) H

def intermediateFieldNumberFieldFinrankDef_17 (C : ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AuxNs6036 K),
    AuxNs1953 K A.auxDef_212 A.dim → ℝ → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.algHomDef_122 w) →
    ∀ m : AuxNs1953 K A.auxDef_212 A.dim, m.AuxNs315 → P K A m (C A.dim (finrank ℚ K) *
      (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|))

def auxDef_1150 (C : ℕ → ℕ → ℕ) : Prop := intermediateFieldNumberFieldFinrankDef_17 C fun K _ _ A m E => ∀ H,
  (AuxNs50 K A.auxDef_212 fun L' K' _ _ _ _ _ => auxDef_3860 m (smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K')) H) →
    AuxNs5120 K A m (H + E)

def auxDef_12117 (C : ℕ → ℕ → ℕ) : Prop := intermediateFieldNumberFieldFinrankDef_17 C AuxNs5120

end aux_sym_5167.aux_sym_6953.AuxNs108
