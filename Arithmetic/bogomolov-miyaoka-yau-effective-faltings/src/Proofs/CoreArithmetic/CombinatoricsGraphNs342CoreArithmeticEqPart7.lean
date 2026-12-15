import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_4010 : IsArtinGaloisEqPred832 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  obtain ⟨c0, h_le_hyp_2986, h_step_hyp_62632, hxy⟩ := (hM.par β).2.2 hβ
  have v2 : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) = b.1 c0 := by
    rw [← hM.ext (S.matrix_linear_eq_lem_3368 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have nz : ∀ {c : Ω}, c ≠ 0 → b.1 c ≠ 0 := fun h => (map_ne_zero _).mpr h
  have sq : ∀ c, c ≠ 0 → 2 * matrixLinearDef_900 (b.1 c) = M.mvpolyPolySuppDef β → b.1 c ^ 2 = b.1 c0 := fun c hc h => by
    rw [ComplexAnalyticNs64.mvpolyPolySuppDef, v2, ← Nat.cast_two, ← card_eq_lem_550] at h
    exact le_antisymm ((log_iff_lem_6 (nz h_le_hyp_2986) (pow_ne_zero _ (nz hc))).mp h.ge)
      ((log_iff_lem_6 (pow_ne_zero _ (nz hc)) (nz h_le_hyp_2986)).mp h.le)
  have mid : ∀ c, c ≠ 0 → 2 * matrixLinearDef_900 (b.1 c) = M.mvpolyPolySuppDef β → M.CoreArithmeticNs2922 b.1 β c := fun c hc h => by
    have c1 : b.1 c < 1 := by rwa [← sq c hc h, pow_lt_one_iff two_ne_zero] at h_step_hyp_62632
    refine ⟨c1, fun _ => ?_⟩
    rw [v2, ← sq c hc h, pow_two]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr (nz hc)) c1
  refine ⟨?_, mid, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hB.polynomial_rings_ne_zero_lem_2 c0 two_pos
    exact ⟨c, fun h => h_le_hyp_2986 (by simp [h]), by rw [ComplexAnalyticNs64.mvpolyPolySuppDef, v2, map_pow, card_eq_lem_550, Nat.cast_two]⟩
  · rintro m m' ⟨c, hc, h1, h2⟩ ⟨c', hc', h_eq_hyp_8490, h2'⟩
    obtain ⟨m₀, -, hu⟩ := K.middle L Ω F t hB X b S M hM β c hc (mid c hc h1)
    exact (hu c m rfl h2).trans (hu c' m' ((pow_left_inj₀ zero_le zero_le two_ne_zero).mp
      ((sq c' hc' h_eq_hyp_8490).trans (sq c hc h1).symm)) h2').symm
  · rintro m ⟨c, hc, h1, h2, h3⟩
    refine ⟨c, hc, h1.trans ((K.coord L Ω F t hB X b S M hM β).2.2.2 hβ).2.symm, ?_, M.artin_galois_iff_lem_772 β ▸ h3⟩
    have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have x0 : M.par β ≠ 0 := fun h => h2.matrix_linear_ne_zero_lem_18 (by rw [h, zero_div])
    rw [show M.par (S.matrix_linear_eq_lem_3368 β) / algebraMap Ω F c = (c0 / c ^ 2) • (M.par β / algebraMap Ω F c)⁻¹ by
      rw [Algebra.smul_def, map_div₀, ← hxy, map_pow]
      field_simp]
    exact h2.core_arithmetic_eq_lem_90.schemes_curves_eq_lem_8 (by rw [map_div₀, map_pow, sq c hc h1, div_self (nz h_le_hyp_2986)])

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
