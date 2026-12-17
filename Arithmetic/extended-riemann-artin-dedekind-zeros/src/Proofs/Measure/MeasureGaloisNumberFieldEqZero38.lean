module

public import Proofs.Measure.MeasurableMeasureGalois3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3630
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : AuxNs3964 L)

theorem eq_zero_of_alg_hom_finset_lem (m : ℕ) (v : AuxNs4072 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ}
    (hV : V ∉ A) : aux_sym_10827 m (E.aux_sym_8338 (algHomFinsetDef_9 E v A)) (E.aux_sym_8338 (E.algHomDef_92 v V)) = 0 := by
  classical
  have h_step_41141 : ∀ {i i' : ℕ}, i < i' → ∀ μ, μ ∈ E.g.aux_sym_2084 i → μ ∈ E.g.aux_sym_2084 i' → False := by
    intro i i' h μ hμ hμ'
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμ hμ'
    have hii : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
    have hle : ((i : ℝ) + 1) * E.g.η ≤ (i' : ℝ) * E.g.η :=
      mul_le_mul_of_nonneg_right hii E.g.fld_2681.le
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) E.g.fld_2271.le
    linarith [hμ.2, hμ'.1]
  have hdisj : ∀ {j j' : ℕ}, j ≠ j' → ∀ μ, μ ∈ E.aux_sym_3794 j → μ ∈ E.aux_sym_3794 j' → False := by
    intro j j' h_step_34372 μ hμ hμ'
    simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion] at hμ hμ'
    obtain ⟨t, ht, hμt⟩ := hμ
    obtain ⟨t', ht', h_step_39071⟩ := hμ'
    rcases lt_trichotomy t t' with h | rfl | h
    · exact h_step_41141 h μ hμt h_step_39071
    · simp only [AuxNs3964.aux_decl_89, Finset.mem_Ico] at ht ht'
      rcases Nat.lt_or_gt_of_ne h_step_34372 with h | h
      · have : (j + 1) * E.N₁ ≤ j' * E.N₁ := Nat.mul_le_mul_right _ h
        omega
      · have : (j' + 1) * E.N₁ ≤ j * E.N₁ := Nat.mul_le_mul_right _ h
        omega
    · exact h_step_41141 h μ h_step_39071 hμt
  have aux_sym_2202 : ∀ τ k μ, E.aux_sym_8338 (algHomFinsetDef_9 E v A) τ k μ * E.aux_sym_8338 (E.algHomDef_92 v V) τ k μ = 0 := by
    intro τ k μ
    simp only [AuxNs3964.aux_sym_8338, algHomFinsetDef_9, AuxNs3964.algHomDef_92]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases h_step_34372 : j = j'
    · subst h_step_34372
      by_cases hA : E.auxDef_12773 (τ, j) ∈ A
      · have aux_sym_8036 : E.auxDef_12773 (τ, j) ≠ V := fun h => hV (h ▸ hA)
        simp [aux_sym_8036]
      · simp [hA]
    · by_cases hμ : μ ∈ E.aux_sym_3794 j
      · by_cases hμ' : μ ∈ E.aux_sym_3794 j'
        · exact (hdisj h_step_34372 μ hμ hμ').elim
        · simp [Set.indicator, hμ']
      · simp [Set.indicator, hμ]
  unfold aux_sym_10827 integralNnrealFinsetDef
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun k _ => ?_
  have hz : ∀ μ : ℝ, ((E.aux_sym_8338 (algHomFinsetDef_9 E v A) τ k μ : ℝ) * (E.aux_sym_8338 (E.algHomDef_92 v V) τ k μ : ℝ)) / μ = 0 := by
    intro μ
    rw [← NNReal.coe_mul, aux_sym_2202, NNReal.coe_zero, zero_div]
  simp only [hz, MeasureTheory.integral_zero]

end aux_sym_10207.AuxNs3964.AuxNs3630

end
