import Proofs.NumberField.NumberFieldPlaceMatrix56
import Proofs.NumberField.NumberFieldPlaceFinrankLe91
import Proofs.Measure.MeasureNumberFieldPlace11
import Proofs.NumberField.NumberFieldMatrixFinrankEq27
import Proofs.NumberField.NumberFieldMatrixFinrankLe20
import Proofs.NumberField.NumberFieldMatrixFinrankLe22

namespace aux_sym_5167.aux_sym_10058
open InnerProductSpace Module Submodule

theorem aux_lem_1792 : auxDef_8562 := by
  intro aux_sym_8706 upper lower _ E _ _ n b ρ ρ' hb aux_sym_2099 h_step_35907
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, h_step_26873, h_step_49685⟩ := aux_sym_8706 E n b hb
  have h_step_48158 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), h_step_26873, span_span_of_tower]
  have aux_sym_10764 : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ h_step_49685 fun y hy hy0 hy' => h_step_35907 y (h_step_48158 ▸ hy) hy0 (h_step_26873 ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have h_step_53572 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi))
      (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact aux_sym_2099 _ (h_step_26873 ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have aux_sym_8976 : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ h_step_49685 ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, aux_sym_10077, h_step_40667⟩ := matrix_norm_le_of_inner_prod_lem b₁ (by positivity) aux_sym_10764 aux_sym_8976
  set L := span ℤ (Set.range b₁)
  have aux_sym_5944 : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := sum_eq_of_matrix_submodule_lem L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span aux_sym_5944) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply aux_sym_5944 i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, h_step_26873]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := aux_sym_10077 j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j,
          (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := h_step_40667 c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end aux_sym_5167.aux_sym_10058

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace aux_sym_5167.aux_sym_10058

variable {F : Type} [Field F] [NumberField F]

theorem of_finrank_lem_6 {J : FractionalIdeal (𝓞 F)⁰ F} {x : mixedSpace F} {ε : ℝ}
    (hε : 0 < ε)
    (hD : √|(discr F : ℝ)| ≤ (6 / ε) ^ finrank ℚ F) (hx : x ∉ placeFinrankDef J ε) :
        numberFieldPlaceFinrankDef_91 x ε J := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have aux_sym_989 : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨w, hw⟩ := place_finrank_le_of_number_field_lem hb aux_sym_989
    refine ⟨w, ?_⟩
    simp only [map_zero, mul_zero, add_zero, normAtPlace_apply]
    calc √|(discr F : ℝ)| * ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤
          (6 / ε) ^ finrank ℚ F * w b ^ finrank ℚ F :=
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
      calc (s + 1) * ε ≤ (s + 1) * (6 / (s + 1)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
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
    have hA' : volume (placeFinrankDef I ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top h_step_21322 (measure_mono Set.inter_subset_right)
    have hB' : volume (placeFinrankDef I' ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top h_step_21322 (measure_mono Set.inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA', hB'⟩) h_step_21322,
        ENNReal.toReal_add hA' hB']
    rw [← ENNReal.toReal_lt_toReal (by finiteness) h_step_21322, ENNReal.toReal_mul] at hA hB
    norm_num at hA hB
    linarith
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∉ placeFinrankDef I ε ∪ placeFinrankDef I' ε := by
    by_contra h
    push Not at h
    exact (lt_irrefl _) (hlt.trans_le (measure_mono fun y hy => ⟨h y hy, hy⟩))
  rw [Set.mem_union, not_or] at hx
  exact ⟨x, ε, hε, of_finrank_lem_6 hε hD hx.1,
      of_finrank_lem_6 hε hD hx.2⟩

end aux_sym_5167.aux_sym_10058

end

namespace aux_sym_5167.aux_sym_10058

theorem aux_lem_15339 : numberFieldFinrankDef_60 := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.le_of_matrix_lem_98 ℓ t X Y, fun ℓ _ _ _ t t' S n h_step_36891 hn =>
      h.eq_of_matrix_lem_174 ℓ t t' S n h_step_36891 hn,
    fun ℓ y hy => h.aux_lem_22702 ℓ y hy⟩

end aux_sym_5167.aux_sym_10058

noncomputable section
namespace aux_sym_5167.aux_sym_10058

theorem aux_lem_17261 : numberFieldFinrankDef_10 := fun _A d _F _ _ _ω e _B he aux_sym_9569 =>
  ⟨AuxNs5333.finrankFinsetDef_2 aux_sym_9569.toNumberFieldMatrixFinrankStruct e d he,
      AuxNs5333.aux_lem_28226 d aux_sym_9569 he⟩

end aux_sym_5167.aux_sym_10058

end
