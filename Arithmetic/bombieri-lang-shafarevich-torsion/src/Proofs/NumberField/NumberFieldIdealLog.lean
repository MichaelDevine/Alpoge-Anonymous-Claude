import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe3

namespace aux_sym_9224

open NumberField IsDedekindDomain Module Real

noncomputable def aux_decl_142 (F : Type) [Field F] [NumberField F] : ℝ := log |(discr F : ℝ)|

noncomputable def aux_sym_9989 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem aux_eq_lem_5894 : aux_decl_142 F = log (discr F).natAbs := by rw [aux_decl_142, Nat.cast_natAbs, Int.cast_abs]

theorem aux_le_lem_1011 : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)

theorem aux_le_lem_4690 : 0 ≤ aux_decl_142 F := aux_eq_lem_5894 (F := F) ▸ log_natCast_nonneg _

theorem aux_le_lem_3300 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ aux_sym_9989 v := log_natCast_nonneg _

end aux_sym_9224
