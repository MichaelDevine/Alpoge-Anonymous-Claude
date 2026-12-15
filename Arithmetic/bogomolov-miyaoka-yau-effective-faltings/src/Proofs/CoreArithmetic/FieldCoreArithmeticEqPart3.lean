import Proofs.ArtinGalois.FieldArtinGaloisExists
import Proofs.WittSubspace.PolynomialRingsNs482PolynomialRingsNs232

namespace Arithmetic2.MilnorWood.Field

theorem core_arithmetic_eq_lem_18486 (m : IsArtinGaloisExistsPred90) (n : PolynomialRingsNs482.MatrixLinearNs148) (o : PolynomialRingsNs482.IsPrimeEqPred128) : SchemeSetting := by
  intro F K _ _ _ _ g j pos hK ht
  obtain ⟨card_le_of_prime_lem_16, ⟨C, hC, hd, e⟩, good⟩ := m F K g j pos hK ht
  refine ⟨⟨e ▸ n F g C pos (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit hC hd, card_le_of_prime_lem_16⟩, fun w hw h => ?_⟩
  obtain ⟨O, D, μ, Φ, hO, hD, hd', hΦ, e'⟩ := good w h
  exact o F g _ w O D μ Φ pos hO hw hD hd' hΦ e'

end Arithmetic2.MilnorWood.Field
