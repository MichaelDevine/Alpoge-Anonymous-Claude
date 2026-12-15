import Proofs.ArtinGalois.ArtinGaloisNs2322IdealNormIdeal

namespace LinearRecurrenceNs142

open NumberField IsDedekindDomain Module Real

noncomputable def IsSumLtPred (F : Type) [Field F] [NumberField F] : ℝ := log |(discr F : ℝ)|

noncomputable def idealNormIdealDiscrDef_2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem sum_mem_lem_712 : IsSumLtPred F = log (discr F).natAbs := by rw [IsSumLtPred, Nat.cast_natAbs, Int.cast_abs]

theorem discr_le_lem : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)

theorem prime_spectrum_le_lem : 0 ≤ IsSumLtPred F := sum_mem_lem_712 (F := F) ▸ log_natCast_nonneg _

theorem abelian_heights_le_of_prime_spectrum_lem_4 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ idealNormIdealDiscrDef_2 v := log_natCast_nonneg _

end LinearRecurrenceNs142
