module

public import Proofs.Measure.MeasureGaloisNumberField218

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_3994 {E : AuxNs3964 L} (F : E.AuxNs1635) :
    aux_sym_10827 F.m' (E.aux_sym_8338 F.v) (F.e 0) = F.γ / (E.A : ℝ) := by
  classical
  have h_step_8852 : ∀ s t : ℕ, s ≠ t → Disjoint (E.g.aux_sym_2084 s) (E.g.aux_sym_2084 t) := by
    have key : ∀ s t : ℕ, s < t → Disjoint (E.g.aux_sym_2084 s) (E.g.aux_sym_2084 t) := by
      intro s t hst
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hx hy
      have hle : E.g.β * Real.exp (((s : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        apply mul_le_mul_of_nonneg_left _ E.g.fld_2271.le
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ E.g.fld_2681.le
        exact_mod_cast hst
      linarith [hx.2, hy.1]
    intro s t hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact key s t h
    · exact (key t s h).symm
  have h_step_47339 : ∀ a b : ℕ, a ≠ b → Disjoint (E.aux_sym_3794 a) (E.aux_sym_3794 b) := by
    have key : ∀ a b : ℕ, a < b → Disjoint (E.aux_sym_3794 a) (E.aux_sym_3794 b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion] at hx hy
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨t, ht, aux_sym_5826⟩ := hy
      simp only [AuxNs3964.aux_decl_89, Finset.mem_Ico] at hs ht
      have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
      have h2 : s < t := lt_of_lt_of_le (lt_of_lt_of_le hs.2 (Nat.sub_le _ _)) (h1.trans ht.1)
      exact Set.disjoint_left.mp (h_step_8852 s t h2.ne) hxs aux_sym_5826
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h
    · exact (key b a h).symm
  have hsub : E.aux_sym_3794 F.i ⊆ Set.Ioi 0 := by
    intro μ hμ
    simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion] at hμ
    obtain ⟨t, _, ht⟩ := hμ
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at ht
    exact lt_trans (mul_pos E.g.fld_2271 (Real.exp_pos _)) ht.1
  have hmeas : MeasurableSet (E.aux_sym_3794 F.i) :=
    Finset.measurableSet_biUnion _ fun t _ => measurableSet_Ioc
  have h_step_47405 : ∀ t : ℕ, ∫ μ in E.g.aux_sym_2084 t, μ⁻¹ = E.g.η := by
    intro t
    have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.fld_2271 (Real.exp_pos _)
    have hb : 0 < E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := mul_pos E.g.fld_2271 (Real.exp_pos _)
    have hab : E.g.β * Real.exp ((t : ℝ) * E.g.η) ≤ E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := by
      apply mul_le_mul_of_nonneg_left _ E.g.fld_2271.le
      apply Real.exp_le_exp.mpr
      rw [add_mul, one_mul]
      linarith [E.g.fld_2681]
    rw [aux_sym_6503.aux_sym_2084, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb,
      mul_div_mul_left _ _ E.g.fld_2271.ne', ← Real.exp_sub, Real.log_exp]
    ring
  have h_step_15746 : ∫ μ in E.aux_sym_3794 F.i, μ⁻¹ = E.auxDef_5233 := by
    rw [AuxNs3964.aux_sym_3794, integral_biUnion_finset (s := fun t => E.g.aux_sym_2084 t) _
      (fun t _ => measurableSet_Ioc)]
    · simp only [h_step_47405, Finset.sum_const, AuxNs3964.aux_decl_89, Nat.card_Ico, nsmul_eq_mul]
      have hc : (F.i + 1) * E.N₁ - 1 - F.i * E.N₁ = E.N₁ - 1 := by
        rw [add_mul, one_mul]
        omega
      rw [hc, Nat.cast_sub (by have := E.fld_1473; omega), Nat.cast_one, AuxNs3964.auxDef_5233]
    · intro s _ t _ hst
      exact h_step_8852 s t hst
    · intro t _
      have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.fld_2271 (Real.exp_pos _)
      refine (ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono ?_)).mono_set Set.Ioc_subset_Icc_self
      intro μ hμ
      exact ne_of_gt (lt_of_lt_of_le ha hμ.1)
  have aux_sym_5024 : ∀ j, F.α (j + 1) ≤ F.α j := by
    intro j
    rcases F.aux_sym_5068 j with h | ⟨h, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg E.g.fld_2271.le (by linarith [E.sc.aux_sym_5686])
      linarith
  have hα : ∀ k, 0 ≤ F.α k := by
    intro k
    by_cases hk : F.r ≤ k
    · rw [F.fld_223 k hk]
    · have h := antitone_nat_of_succ_le aux_sym_5024 (le_of_lt (not_le.mp hk))
      rw [F.fld_223 F.r le_rfl] at h
      exact h
  have hA : (0 : ℝ) ≤ (E.A : ℝ) := NNReal.coe_nonneg _
  have hsum : ∀ k μ, μ ∈ E.aux_sym_3794 F.i → E.aux_sym_8338 F.v F.τ k μ = F.v F.τ F.i k := by
    intro k μ hμ
    simp only [AuxNs3964.aux_sym_8338]
    rw [Finset.sum_eq_single F.i]
    · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
    · intro j _ hj
      have hj' : μ ∉ E.aux_sym_3794 j := fun h => Set.disjoint_left.mp (h_step_47339 F.i j (Ne.symm hj)) hμ h
      rw [Set.indicator_of_notMem hj', mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr F.aux_sym_5094) h
  have h_step_12338 : ∀ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.aux_sym_8338 F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ
      = E.auxDef_5233 * (F.α k * (F.v F.τ F.i k : ℝ)) / (E.A : ℝ) := by
    intro k
    have aux_sym_2202 : ∀ μ, ((E.aux_sym_8338 F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ =
        (E.aux_sym_3794 F.i).indicator (fun μ => ((F.v F.τ F.i k : ℝ) * (F.α k / (E.A : ℝ))) * μ⁻¹) μ := by
      intro μ
      by_cases hμ : μ ∈ E.aux_sym_3794 F.i
      · have he : F.e 0 F.τ k μ = (F.α k / (E.A : ℝ)).toNNReal := by
          simp only [AuxNs3964.AuxNs1635.e, AuxNs3964.algHomIndicatorDef, ↓reduceIte, add_zero,
            Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        rw [Set.indicator_of_mem hμ, hsum k μ hμ, he, Real.coe_toNNReal _ (div_nonneg (hα k) hA),
          div_eq_mul_inv]
      · have he : F.e 0 F.τ k μ = 0 := by
          simp only [AuxNs3964.AuxNs1635.e, AuxNs3964.algHomIndicatorDef, ↓reduceIte,
            Set.indicator_of_notMem hμ, mul_zero]
        rw [Set.indicator_of_notMem hμ, he, NNReal.coe_zero, mul_zero, zero_div]
    rw [integral_congr_ae (ae_of_all _ aux_sym_2202), setIntegral_indicator hmeas,
      Set.inter_eq_right.mpr hsub, integral_const_mul, h_step_15746]
    ring
  have h_step_18371 : ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ) =
      ∑ k ∈ Finset.range F.m', F.α k * (F.v F.τ F.i k : ℝ) := by
    apply Finset.sum_subset (Finset.range_mono F.r_le)
    intro k _ hk
    rw [F.fld_223 k (by simpa using hk), zero_mul]
  unfold aux_sym_10827 integralNnrealFinsetDef
  rw [Finset.sum_eq_single F.τ]
  · rw [Finset.sum_congr rfl fun k _ => h_step_12338 k, ← Finset.sum_div, ← Finset.mul_sum,
      AuxNs3964.AuxNs1635.γ, h_step_18371]
  · intro τ' _ hτ'
    apply Finset.sum_eq_zero
    intro k _
    have h0 : ∀ μ, F.e 0 τ' k μ = 0 := by
      intro μ
      simp only [AuxNs3964.AuxNs1635.e, AuxNs3964.algHomIndicatorDef, hτ', ↓reduceIte]
    simp only [h0, NNReal.coe_zero, mul_zero, zero_div, integral_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206

end
