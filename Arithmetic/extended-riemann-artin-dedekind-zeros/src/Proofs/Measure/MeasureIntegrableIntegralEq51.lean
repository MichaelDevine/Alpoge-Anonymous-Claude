module

public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasurableMeasureIntegrable70
public import Proofs.Measure.MeasurableMeasureIntegrable65

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : AuxNs3964 L)

theorem finset_sum_eq_of_alg_hom_lem_3 (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m) (h0 : ∀ V j, 0 ≤ σ V j)
    (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) * sumDef_210 m (E.aux_sym_8338 (E.algHomDef_114 σ F)) = ∑ V ∈ E.auxDef_252, E.auxDef_5233 * ∑ j ∈ Finset.range F, σ V j := by
  classical
  have hind : ∀ j μ, (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.aux_decl_89 j, (E.g.aux_sym_2084 t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.aux_sym_3794 j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.aux_decl_89 j, μ ∈ E.g.aux_sym_2084 t := by
        simpa [aux_sym_3794] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (Set.disjoint_left.1 (aux_sym_6503.aux_lem_23971 _ ht'.symm) hμt) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [aux_sym_3794, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.aux_decl_89 j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.fld_1473
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [aux_decl_89, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have h_step_25863 : ∀ j, IntegrableOn (fun μ : ℝ => (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => AuxNs589.integrable_indicator_lem_4 E.g t
  have h_step_19583 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ / μ = E.auxDef_5233 := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => AuxNs589.integrable_indicator_lem_4 E.g t]
    simp_rw [AuxNs589.integral_indicator_eq_lem_8]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, auxDef_5233]
  have h_step_3006 : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.aux_sym_8338 (E.algHomDef_114 σ F) τ k μ : ℝ≥0) : ℝ) / μ =
      ∑ j ∈ Finset.range E.aux_sym_7328, (E.algHomDef_114 σ F τ j k : ℝ) * E.auxDef_5233 := by
    intro τ k
    have h : (fun μ : ℝ => ((E.aux_sym_8338 (E.algHomDef_114 σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.aux_sym_7328, (E.algHomDef_114 σ F τ j k : ℝ) * ((E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      simp only [aux_sym_8338, NNReal.coe_sum, NNReal.coe_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [AuxNs589.nnreal_indicator_eq_lem, mul_div_assoc]
    rw [h, integral_finsetSum _ fun j _ => (h_step_25863 j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h_step_19583]
  have hθ : ∀ τ j k, (E.A : ℝ) * (E.algHomDef_114 σ F τ j k : ℝ) =
      if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k else 0 := by
    intro τ j k
    unfold algHomDef_114
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have h_step_48525 := h1 (τ, j) k
        rw [hA] at h_step_48525 ⊢
        rw [zero_mul]
        linarith [h0 (τ, j) k]
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.aux_sym_7328 →
      E.auxDef_12773 (E.auxDef_12773 x) = E.auxDef_12773 x ∧ (E.auxDef_12773 x).2 < E.aux_sym_7328 := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.fld_423
    have h1 := Nat.mod_add_div (E.aux_sym_7328 - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.aux_sym_7328 - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have aux_sym_6142 : (E.aux_sym_7328 - 1 - (j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - (j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - j') / E.m₁) * τ'),
          j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁ + (E.aux_sym_7328 - 1 - (j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - j') / E.m₁) * τ', j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁)
      rw [aux_sym_6142, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁ < E.aux_sym_7328
      simp only at hj'
      omega
  have h_step_52232 : E.auxDef_252 = (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = x) := by
    ext x
    simp only [auxDef_252, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold sumDef_210 integralNnrealFinsetDef_3
  simp_rw [h_step_3006]
  rw [h_step_52232, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.aux_sym_7328 := Finset.mem_range.1 hj
  by_cases ht : E.auxDef_12773 (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end aux_sym_10207.AuxNs3964

end
