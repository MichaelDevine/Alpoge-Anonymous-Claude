import Proofs.NumberField.NumberFieldPlaceMatrix6
import Proofs.Measure.MeasureNumberFieldPlace4
import Proofs.Measure.MeasureNumberFieldPlaceLe

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace aux_sym_5167.aux_sym_10058

variable {F : Type} [Field F] [NumberField F]

theorem of_finrank_lem_6 {J : FractionalIdeal (𝓞 F)⁰ F} {x : mixedSpace F} {ε : ℝ} (hε : 0 < ε)
    (hD : √|(discr F : ℝ)| ≤ (6 / ε) ^ finrank ℚ F) (hx : x ∉ placeFinrankDef J ε) : numberFieldPlaceFinrankDef_91 x ε J := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have aux_sym_989 : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨w, hw⟩ := place_finrank_le_of_number_field_lem hb aux_sym_989
    refine ⟨w, ?_⟩
    simp only [map_zero, mul_zero, add_zero, normAtPlace_apply]
    calc √|(discr F : ℝ)| * ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤ (6 / ε) ^ finrank ℚ F * w b ^ finrank ℚ F :=
          mul_le_mul hD hw (by exact_mod_cast FractionalIdeal.absNorm_nonneg J) (by positivity)
      _ = (6 * (w b / ε)) ^ finrank ℚ F := by rw [← mul_pow]; ring_nf
      _ ≤ (6 * max 0 (w b / ε)) ^ finrank ℚ F := by gcongr; exact le_max_right _ _
  · by_contra h
    push Not at h
    exact hx ⟨a, ha, ha0, b, hb, h⟩

theorem aux_lem_6123 : numberFieldDef_154 := by
  intro F _ _ I I' hI hI'
  obtain ⟨ε₁, hε₁, h₁⟩ := measure_le_lem hI
  obtain ⟨ε₂, hε₂, h₂⟩ := measure_le_lem hI'
  set s := √|(discr F : ℝ)|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set ε := min ε₁ (min ε₂ (6 / (s + 1)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hD : s ≤ (6 / ε) ^ finrank ℚ F := by
    have aux_sym_10106 : s + 1 ≤ 6 / ε := by
      rw [le_div_iff₀ hε]
      calc (s + 1) * ε ≤ (s + 1) * (6 / (s + 1)) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 6 := by field_simp
    calc s ≤ 6 / ε := by linarith
      _ ≤ (6 / ε) ^ finrank ℚ F := le_self_pow₀ (by linarith) finrank_pos.ne'
  set D := fundamentalDomain (latticeBasis F)
  have hA := h₁ ε hε (min_le_left _ _)
  have hB := h₂ ε hε ((min_le_right _ _).trans (min_le_left _ _))
  have hlt : volume ((placeFinrankDef I ε ∪ placeFinrankDef I' ε) ∩ D) < volume D := by
    have hle : volume ((placeFinrankDef I ε ∪ placeFinrankDef I' ε) ∩ D) ≤
        volume (placeFinrankDef I ε ∩ D) + volume (placeFinrankDef I' ε ∩ D) := by
      rw [Set.union_inter_distrib_right]; exact measure_union_le _ _
    refine hle.trans_lt ?_
    have h_step_21322 : volume D ≠ ⊤ := (fundamentalDomain_isBounded (latticeBasis F)).measure_lt_top.ne
    have hA' : volume (placeFinrankDef I ε ∩ D) ≠ ⊤ := ne_top_of_le_ne_top h_step_21322 (measure_mono Set.inter_subset_right)
    have hB' : volume (placeFinrankDef I' ε ∩ D) ≠ ⊤ := ne_top_of_le_ne_top h_step_21322 (measure_mono Set.inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA', hB'⟩) h_step_21322, ENNReal.toReal_add hA' hB']
    rw [← ENNReal.toReal_lt_toReal (by finiteness) h_step_21322, ENNReal.toReal_mul] at hA hB
    norm_num at hA hB
    linarith
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∉ placeFinrankDef I ε ∪ placeFinrankDef I' ε := by
    by_contra h
    push Not at h
    exact (lt_irrefl _) (hlt.trans_le (measure_mono fun y hy => ⟨h y hy, hy⟩))
  rw [Set.mem_union, not_or] at hx
  exact ⟨x, ε, hε, of_finrank_lem_6 hε hD hx.1, of_finrank_lem_6 hε hD hx.2⟩

end aux_sym_5167.aux_sym_10058
