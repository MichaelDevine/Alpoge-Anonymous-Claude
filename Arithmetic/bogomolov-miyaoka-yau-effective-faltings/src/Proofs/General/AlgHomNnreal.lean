import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_5201 : auxDef_5124 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  obtain ⟨c0, h_step_10996, h_step_55453, hxy⟩ := (hM.par β).2.2 hβ
  have v2 : M.v (S.aux_sym_2786 β).1 (M.par β) = b.1 c0 := by
    rw [← hM.ext (S.aux_sym_2786 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have nz : ∀ {c : Ω}, c ≠ 0 → b.1 c ≠ 0 := fun h => (map_ne_zero _).mpr h
  have sq : ∀ c, c ≠ 0 → 2 * aux_sym_6360 (b.1 c) = M.aux_sym_272 β → b.1 c ^ 2 = b.1 c0 := fun c hc h => by
    rw [AuxStruct121.aux_sym_272, v2, ← Nat.cast_two, ← aux_lem_27474] at h
    exact le_antisymm ((iff_of_nnreal_lem_7 (nz h_step_10996) (pow_ne_zero _ (nz hc))).mp h.ge)
      ((iff_of_nnreal_lem_7 (pow_ne_zero _ (nz hc)) (nz h_step_10996)).mp h.le)
  have mid : ∀ c, c ≠ 0 → 2 * aux_sym_6360 (b.1 c) = M.aux_sym_272 β → M.aux_sym_7899 b.1 β c := fun c hc h => by
    have c1 : b.1 c < 1 := by rwa [← sq c hc h, pow_lt_one_iff two_ne_zero] at h_step_55453
    refine ⟨c1, fun _ => ?_⟩
    rw [v2, ← sq c hc h, pow_two]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr (nz hc)) c1
  refine ⟨?_, mid, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hB.aux_lem_159 c0 two_pos
    exact ⟨c, fun h => h_step_10996 (by simp [h]), by rw [AuxStruct121.aux_sym_272, v2, map_pow, aux_lem_27474, Nat.cast_two]⟩
  · rintro m m' ⟨c, hc, h1, h2⟩ ⟨c', hc', h_step_48525, h2'⟩
    obtain ⟨m₀, -, hu⟩ := K.middle L Ω F t hB X b S M hM β c hc (mid c hc h1)
    exact (hu c m rfl h2).trans (hu c' m' ((pow_left_inj₀ zero_le zero_le two_ne_zero).mp
      ((sq c' hc' h_step_48525).trans (sq c hc h1).symm)) h2').symm
  · rintro m ⟨c, hc, h1, h2, h3⟩
    refine ⟨c, hc, h1.trans ((K.coord L Ω F t hB X b S M hM β).2.2.2 hβ).2.symm, ?_, M.aux_lem_29337 β ▸ h3⟩
    have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have x0 : M.par β ≠ 0 := fun h => h2.aux_sym_356 (by rw [h, zero_div])
    rw [show M.par (S.aux_sym_2786 β) / algebraMap Ω F c = (c0 / c ^ 2) • (M.par β / algebraMap Ω F c)⁻¹ by
      rw [Algebra.smul_def, map_div₀, ← hxy, map_pow]
      field_simp]
    exact h2.aux_decl_130.aux_lem_71 (by rw [map_div₀, map_pow, sq c hc h1, div_self (nz h_step_10996)])

end aux_sym_5167.AuxNs6291.AuxNs2339
