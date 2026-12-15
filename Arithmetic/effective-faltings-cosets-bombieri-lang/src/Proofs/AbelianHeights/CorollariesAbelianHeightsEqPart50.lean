module
public import Proofs.ArtinGalois.CorollariesFieldCoeffSum4
public import Proofs.WittSubspace.CorollariesFinrankLt70
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart10

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

theorem abelian_heights_eq_lem_2506 : IsAbsEqPred6 := by
  classical
  intro d A hA F _ _ hd S a b u v ha hb hu core_arithmetic_eq_lem_15176 huv
  set w := a * u with hw
  have hw0 : w ≠ 0 := mul_ne_zero ha hu.1
  have hw1 : w - 1 = -(b * v) := by rw [hw]; linear_combination huv
  have h_step_hyp_7718 : w ≠ 1 := by
    intro h
    have : -(b * v) = 0 := by rw [← hw1, h, sub_self]
    exact mul_ne_zero hb core_arithmetic_eq_lem_15176.1 (neg_eq_zero.mp this)
  have val_mem_lem_76 {x : F} (hx : x ≠ 0) {p : HeightOneSpectrum (𝓞 F)} (hp : p ∉ primeSpectrumFinPlaceValDef x) :
      p.valuation F x = 1 := by
    by_contra h
    exact hp ((val_iff_of_prime_spectrum_lem_14 hx).mpr h)
  set T := S ∪ primeSpectrumFinPlaceValDef a ∪ primeSpectrumFinPlaceValDef b
  have hT : ∀ p ∉ T, p.valuation F w = 1 ∧ p.valuation F (w - 1) = 1 := by
    intro p hp
    simp only [T, Finset.mem_union, not_or] at hp
    obtain ⟨⟨hpS, hpa⟩, hpb⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [hw, map_mul, val_mem_lem_76 ha hpa, hu.2 p hpS, one_mul]
    · rw [hw1, Valuation.map_neg, map_mul, val_mem_lem_76 hb hpb, core_arithmetic_eq_lem_15176.2 p hpS, one_mul]
  have h_step_hyp_15220 : logarithmicRadical w ≤ primeSpectrumIdealNormIdealDef_10 S + 2 * ht a + 2 * ht b := by
    calc logarithmicRadical w ≤ primeSpectrumIdealNormIdealDef_10 T := abelian_heights_le_of_prime_spectrum_val_lem_10 T hT
      _ ≤ primeSpectrumIdealNormIdealDef_10 (S ∪ primeSpectrumFinPlaceValDef a) + primeSpectrumIdealNormIdealDef_10 (primeSpectrumFinPlaceValDef b) :=
          witt_subspace_le_of_prime_spectrum_lem _ _
      _ ≤ primeSpectrumIdealNormIdealDef_10 S + primeSpectrumIdealNormIdealDef_10 (primeSpectrumFinPlaceValDef a) + primeSpectrumIdealNormIdealDef_10 (primeSpectrumFinPlaceValDef b) := by
          gcongr; exact witt_subspace_le_of_prime_spectrum_lem _ _
      _ ≤ primeSpectrumIdealNormIdealDef_10 S + 2 * ht a + 2 * ht b := by
          gcongr
          · exact abs_le_lem_1994 a
          · exact abs_le_lem_1994 b
  have habc := hA F hd w hw0 h_step_hyp_7718
  have hu_le : ht u ≤ ht w + ht a := by
    have : u = w / a := by rw [hw]; field_simp
    rw [this]; exact log_height_le_lem_150 w a
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h_eq_hyp_4474 := log_height_le_lem_88 a
  have h_mem_hyp_168 := log_height_le_lem_88 b
  have h_step_hyp_48054 := prime_spectrum_log_le_lem_4 S
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h_abs_lt_hyp := abs_nonneg A
  nlinarith [mul_nonneg h_abs_lt_hyp h_eq_hyp_4474, mul_nonneg h_abs_lt_hyp h_mem_hyp_168, mul_nonneg h_abs_lt_hyp h_step_hyp_48054]

end Corollaries
