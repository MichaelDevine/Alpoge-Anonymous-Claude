module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328

@[expose] public section

noncomputable section
open scoped NumberField
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2056
open AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L]

theorem card_le_lem_818 (p : Pair (𝓞 L)) :
    ∃ f : ℕ, 1 ≤ f ∧ Nat.card (𝓞 L ⧸ RingHom.ker p.ι) = (p.P : ℕ) ^ f := by
  classical
  have hPp : (p.P : ℕ).Prime := p.P.2
  have hmem : ((p.P : ℕ) : 𝓞 L) ∈ RingHom.ker p.ι := prime_mem_lem_20 p.ι
  have coeff_ne_zero_of_val_lem : RingHom.ker p.ι ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hmem
    exact hPp.ne_zero hmem
  have hprime : (RingHom.ker p.ι).IsPrime := RingHom.ker_isPrime p.ι
  have : (RingHom.ker p.ι).IsMaximal := hprime.isMaximal coeff_ne_zero_of_val_lem
  let : Field (𝓞 L ⧸ RingHom.ker p.ι) := Ideal.Quotient.field _
  have : Finite (𝓞 L ⧸ RingHom.ker p.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ coeff_ne_zero_of_val_lem
  let : Fintype (𝓞 L ⧸ RingHom.ker p.ι) := Fintype.ofFinite _
  have : CharP (𝓞 L ⧸ RingHom.ker p.ι) (p.P : ℕ) := by
    rw [CharP.charP_iff_prime_eq_zero hPp]
    have := (Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker p.ι)).2 hmem
    simpa using this
  obtain ⟨n, -, hcard⟩ := FiniteField.card (𝓞 L ⧸ RingHom.ker p.ι) (p.P : ℕ)
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hcard]⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2056

end
