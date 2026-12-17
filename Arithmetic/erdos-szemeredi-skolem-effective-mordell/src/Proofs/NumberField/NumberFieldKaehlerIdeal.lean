module
public import Proofs.Integration.IntegralIntermediateFieldNumberFieldDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

namespace AuxNs1953

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

def smul (m : AuxNs1953 L K g) (c : L) (hc : c ≠ 0) : AuxNs1953 L K g where
  ring := m.ring
  fld_143 := m.fld_143
  isFractionRing := m.isFractionRing
  coord := m.coord
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := algebraMap L m.ring c * m.coeff
  coeff_ne_zero := by
    refine mul_ne_zero ?_ m.coeff_ne_zero
    intro h
    apply hc
    have h' := congrArg (fun x : m.ring => (x : K)) h
    simpa using h'

def aux_sym_198 (m : AuxNs1953 L K g) : ⋀[K]^g Ω[K⁄L] :=
  (m.coeff : K) • exteriorPower.ιMulti K g fun j => KaehlerDifferential.D L K (m.coord j : K)

def auxDef_5676 (m m' : AuxNs1953 L K g) : Prop := m.aux_sym_198 = m'.aux_sym_198

end AuxNs1953

namespace AuxNs1953

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g)

open IsDedekindDomain NumberField

def numberFieldIdealAlgHomDef_3 {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L K']
    [Algebra L' K'] [Algebra K K'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) :
    Set ℝ :=
  {s : ℝ | ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
    (∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O) ∧
    (m.numberFieldAlgHomDef_16 w w' O).Nonempty ∧ BddBelow (m.numberFieldAlgHomDef_16 w w' O) ∧ s = sInf (m.numberFieldAlgHomDef_16 w w' O)}

end AuxNs1953

end aux_sym_5167.aux_sym_6953
