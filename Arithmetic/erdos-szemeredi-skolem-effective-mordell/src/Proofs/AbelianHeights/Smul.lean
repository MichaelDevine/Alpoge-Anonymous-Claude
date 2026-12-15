module
public import Proofs.AbelianHeights.AbelianHeightsNs168

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

namespace AbelianHeightsNs168

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

def smul (m : AbelianHeightsNs168 L K g) (c : L) (hc : c ≠ 0) : AbelianHeightsNs168 L K g where
  ring := m.ring
  ring_fg := m.ring_fg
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

def sum_eq_lem_32 (m : AbelianHeightsNs168 L K g) : ⋀[K]^g Ω[K⁄L] :=
  (m.coeff : K) • exteriorPower.ιMulti K g fun j => KaehlerDifferential.D L K (m.coord j : K)

def PolynomialRingsStruct188 (m m' : AbelianHeightsNs168 L K g) : Prop := m.sum_eq_lem_32 = m'.sum_eq_lem_32

end AbelianHeightsNs168

namespace AbelianHeightsNs168

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g)

open IsDedekindDomain NumberField

def primeSpectrumDef_36 {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L K']
    [Algebra L' K'] [Algebra K K'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) :
    Set ℝ :=
  {s : ℝ | ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
    (∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O) ∧
    (m.primeSpectrumDef_46 w w' O).Nonempty ∧ BddBelow (m.primeSpectrumDef_46 w w' O) ∧ s = sInf (m.primeSpectrumDef_46 w w' O)}

end AbelianHeightsNs168

end Arithmetic2.AbelianHeights
