import Proofs.MatrixLinear.AllDegreesFormLawsIdealFinrankLogPart2
import Proofs.MatrixLinear.AllDegreesFormNormLe1156Part2
import Proofs.WittSubspace.AllDegreesFormInfPlaceIdealPart3
import Proofs.CoreArithmetic.AllDegreesFormMatrixEq38Part2
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticLePart5
import Proofs.CoreArithmetic.AllDegreesFormLogLe1366Part2

namespace Arithmetic2.AllDegreesForm
open InnerProductSpace Module Submodule

theorem abs_eq_lem_96 : IsMatrixLinearEqPred1184 := by
  intro matrix_le_lem_204 upper lower _ E _ _ n b ρ ρ' hb artin_galois_exists_of_submodule_matrix_lem h_sum_hyp_218
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, h_mem_hyp_2074, h_step_hyp_56120⟩ := matrix_le_lem_204 E n b hb
  have h_step_hyp_54386 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), h_mem_hyp_2074, span_span_of_tower]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ h_step_hyp_56120 fun y hy hy0 hy' => h_sum_hyp_218 y (h_step_hyp_54386 ▸ hy) hy0 (h_mem_hyp_2074 ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have h_lt_hyp_2188 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi))
      (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact artin_galois_exists_of_submodule_matrix_lem _ (h_mem_hyp_2074 ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ h_step_hyp_56120 ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, artin_galois_le_lem_3434, h_step_hyp_46074⟩ := matrix_norm_abs_le_lem_4 b₁ (by positivity) mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152
  set L := span ℤ (Set.range b₁)
  have IsConvexMeasureExistsPred82 : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := sum_eq_of_lin_indep_submodule_lem_6 L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span IsConvexMeasureExistsPred82) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply IsConvexMeasureExistsPred82 i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, h_mem_hyp_2074]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := artin_galois_le_lem_3434 j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j,
          (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := h_step_hyp_46074 c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end Arithmetic2.AllDegreesForm

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace Arithmetic2.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

theorem witt_subspace_prop_of_ideal_discr_lem {J : FractionalIdeal (𝓞 F)⁰ F} {x : mixedSpace F} {ε : ℝ}
    (hε : 0 < ε)
    (hD : √|(discr F : ℝ)| ≤ (6 / ε) ^ finrank ℚ F) (hx : x ∉ IsInfPlaceIdealNormIdealIffPred J ε) :
        IsIdealPropPred26 x ε J := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have polynomial_rings_eq_lem_496 : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨w, hw⟩ := inf_place_ideal_norm_ideal_le_lem hb polynomial_rings_eq_lem_496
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

theorem witt_subspace_eq_lem_628 : IdealStruct64 := by
  intro F _ _ I I' hI hI'
  obtain ⟨ε₁, hε₁, h₁⟩ := witt_subspace_exists_of_ideal_lem hI
  obtain ⟨ε₂, hε₂, h₂⟩ := witt_subspace_exists_of_ideal_lem hI'
  set s := √|(discr F : ℝ)|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set ε := min ε₁ (min ε₂ (6 / (s + 1)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hD : s ≤ (6 / ε) ^ finrank ℚ F := by
    have core_arithmetic_eq_lem_23628 : s + 1 ≤ 6 / ε := by
      rw [le_div_iff₀ hε]
      calc (s + 1) * ε ≤ (s + 1) * (6 / (s + 1)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 6 := by field_simp
    calc s ≤ 6 / ε := by linarith
      _ ≤ (6 / ε) ^ finrank ℚ F := le_self_pow₀ (by linarith) finrank_pos.ne'
  set D := fundamentalDomain (latticeBasis F)
  have hA := h₁ ε hε (min_le_left _ _)
  have hB := h₂ ε hε ((min_le_right _ _).trans (min_le_left _ _))
  have hlt : volume ((IsInfPlaceIdealNormIdealIffPred I ε ∪ IsInfPlaceIdealNormIdealIffPred I' ε) ∩ D) < volume D := by
    have hle : volume ((IsInfPlaceIdealNormIdealIffPred I ε ∪ IsInfPlaceIdealNormIdealIffPred I' ε) ∩ D) ≤
        volume (IsInfPlaceIdealNormIdealIffPred I ε ∩ D) + volume (IsInfPlaceIdealNormIdealIffPred I' ε ∩ D) := by
      rw [Set.union_inter_distrib_right]; exact measure_union_le _ _
    refine hle.trans_lt ?_
    have h_step_hyp_24056 : volume D ≠ ⊤ := (fundamentalDomain_isBounded (latticeBasis F)).measure_lt_top.ne
    have hA' : volume (IsInfPlaceIdealNormIdealIffPred I ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top h_step_hyp_24056 (measure_mono Set.inter_subset_right)
    have hB' : volume (IsInfPlaceIdealNormIdealIffPred I' ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top h_step_hyp_24056 (measure_mono Set.inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA', hB'⟩) h_step_hyp_24056,
        ENNReal.toReal_add hA' hB']
    rw [← ENNReal.toReal_lt_toReal (by finiteness) h_step_hyp_24056, ENNReal.toReal_mul] at hA hB
    norm_num at hA hB
    linarith
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∉ IsInfPlaceIdealNormIdealIffPred I ε ∪ IsInfPlaceIdealNormIdealIffPred I' ε := by
    by_contra h
    push Not at h
    exact (lt_irrefl _) (hlt.trans_le (measure_mono fun y hy => ⟨h y hy, hy⟩))
  rw [Set.mem_union, not_or] at hx
  exact ⟨x, ε, hε, witt_subspace_prop_of_ideal_discr_lem hε hD hx.1,
      witt_subspace_prop_of_ideal_discr_lem hε hD hx.2⟩

end Arithmetic2.AllDegreesForm

end

namespace Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_11844 : IsFinrankEqPred16 := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.core_arithmetic_le_of_matrix_prime_lem_6 ℓ t X Y, fun ℓ _ _ _ t t' S n h_ne_hyp_304 hn =>
      h.core_arithmetic_eq_of_matrix_prime_lem_2 ℓ t t' S n h_ne_hyp_304 hn,
    fun ℓ y hy => h.core_arithmetic_prop_of_prime_lem_76 ℓ y hy⟩

end Arithmetic2.AllDegreesForm

noncomputable section
namespace Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_13374 : IsFinrankEqPred4 := fun _A d _F _ _ _ω e _B he tensorPower =>
  ⟨CoreArithmeticNs3104.combinatoricsGraphDef_638 tensorPower.toFinrankStruct64 e d he,
      CoreArithmeticNs3104.core_arithmetic_prop_lem_3304 d tensorPower he⟩

end Arithmetic2.AllDegreesForm

end
