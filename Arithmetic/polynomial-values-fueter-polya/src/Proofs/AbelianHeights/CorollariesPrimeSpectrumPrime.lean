module
public import Proofs.AbelianHeights.CorollariesAbsZmodPred12

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
structure PrimeSpectrumPrimeStruct2 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 L)) (u : L) (W : WeierstrassCurve L)
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (ρ : Option (ZMod p) → F) : Prop where
  core_arithmetic_le_lem_6742 : 5 ≤ p
  good : AbelianHeightsStruct50 (P.valuation L) W
  injective : Function.Injective e
  abelian_heights_eq_of_prime_spectrum_lem_6 : ∀ r : F, valPrimeSpectrumDef_6 P (algebraMap F L r) = Nat.card (primeSpectrumDef_48 F P) * valPrimeSpectrumDef_6 v r
  ratio : ∀ c, algebraMap F L (ρ c) = abelianHeightsDef_502 W p (e (IsAbsZmodPropPred12 p c))
  sum_fld : ∑ c, valPrimeSpectrumDef_6 v (ρ c) = -12 * valPrimeSpectrumDef_6 v (p : F)
  combinatorics_graph_ne_zero_of_nat_deg_lem : ∀ c, valPrimeSpectrumDef_6 v (ρ c) ≤ 0
  abelian_heights_lt_of_prime_spectrum_val_lem_2 : 0 < valPrimeSpectrumDef_6 v (p : F)
  scalar : ∀ σ ∈ primeSpectrumDef_48 F P, σ u = u →
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  card_le : Nat.card (primeSpectrumDef_48 F P) ≤
    12 * Nat.card ↥(primeSpectrumDef_48 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u)

end Corollaries
