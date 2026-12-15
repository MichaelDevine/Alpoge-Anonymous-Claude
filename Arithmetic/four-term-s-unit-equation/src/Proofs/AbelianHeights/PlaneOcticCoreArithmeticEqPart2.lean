import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace AbelianHeightsNs82

theorem core_arithmetic_eq_lem_7242 {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (u : Fin 4 → R) :
    f (abelianHeightsDef_30 u) = abelianHeightsDef_30 (f ∘ u) := by
  simp only [abelianHeightsDef_30, sum_eq_lem_856, Function.comp_apply, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem log_le_lem_1426 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) (a : Fin 4 → F) (hF : Full S a) : IsPrimeSpectrumValExistsPred4 a ≤ count_2 (· ∈ S) := by
  refine Arithmetic2.LevelSeven.Field.WittSubspaceNs1092.witt_subspace_le_of_prime_spectrum_abs_lem _ _ hS ?_
  rintro v ⟨i, j, hj, hlt, hgt⟩
  by_contra core_arithmetic_eq_lem_15176
  rcases hF v core_arithmetic_eq_lem_15176 j hj i with h | h
  · rw [h] at hlt; exact lt_irrefl _ hlt
  · exact absurd h (not_le.2 hgt)

end AbelianHeightsNs82

theorem AbelianHeightsNs82 : IsAbelianHeightsEqPred730 := by
  intro hT hO F _ _ S hS a hP hF
  rcases hT F a hP with h | h
  · left
    obtain ⟨j, hj⟩ := hO _ _ h
    refine ⟨j, ?_⟩
    have e : abelianHeightsDef_30 ((fun i => algebraMap F (AlgebraicClosure F) (a i)) ∘ derivDef_2 j) =
        algebraMap F (AlgebraicClosure F) (abelianHeightsDef_30 (a ∘ derivDef_2 j)) := by
      rw [AbelianHeightsNs82.core_arithmetic_eq_lem_7242]; rfl
    rw [e] at hj
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).1 hj
  · right
    have hw := AbelianHeightsNs82.log_le_lem_1426 S hS a hF
    have h0 : (0 : ℝ) ≤ (ack 13 28 : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hw h0]

end Arithmetic2.PlaneOctic
