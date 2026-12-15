module

public import Proofs.ArtinGalois.ArtinGaloisNs1214CoreArithmetic1216

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_eq_lem_1864 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) :
    sumDef_634 F.m' (E.convex_measure_ne_zero_lem_166 F.v) (F.e 0) = F.γ / (E.A : ℝ) := by
  classical
  have h_step_hyp_10064 : ∀ s t : ℕ, s ≠ t → Disjoint (E.g.absDef_114 s) (E.g.absDef_114 t) := by
    have key : ∀ s t : ℕ, s < t → Disjoint (E.g.absDef_114 s) (E.g.absDef_114 t) := by
      intro s t hst
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hx hy
      have hle : E.g.β * Real.exp (((s : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        apply mul_le_mul_of_nonneg_left _ E.g.val_fld_5168.le
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ E.g.val_fld_6058.le
        exact_mod_cast hst
      linarith [hx.2, hy.1]
    intro s t hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact key s t h
    · exact (key t s h).symm
  have h_step_hyp_53468 : ∀ a b : ℕ, a ≠ b → Disjoint (E.artinGaloisDef_566 a) (E.artinGaloisDef_566 b) := by
    have key : ∀ a b : ℕ, a < b → Disjoint (E.artinGaloisDef_566 a) (E.artinGaloisDef_566 b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion] at hx hy
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨t, ht, polynomial_rings_le_lem_1006⟩ := hy
      simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at hs ht
      have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
      have h2 : s < t := lt_of_lt_of_le (lt_of_lt_of_le hs.2 (Nat.sub_le _ _)) (h1.trans ht.1)
      exact Set.disjoint_left.mp (h_step_hyp_10064 s t h2.ne) hxs polynomial_rings_le_lem_1006
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h
    · exact (key b a h).symm
  have hsub : E.artinGaloisDef_566 F.i ⊆ Set.Ioi 0 := by
    intro μ hμ
    simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion] at hμ
    obtain ⟨t, _, ht⟩ := hμ
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at ht
    exact lt_trans (mul_pos E.g.val_fld_5168 (Real.exp_pos _)) ht.1
  have hmeas : MeasurableSet (E.artinGaloisDef_566 F.i) :=
    Finset.measurableSet_biUnion _ fun t _ => measurableSet_Ioc
  have h_step_hyp_53554 : ∀ t : ℕ, ∫ μ in E.g.absDef_114 t, μ⁻¹ = E.g.η := by
    intro t
    have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.val_fld_5168 (Real.exp_pos _)
    have hb : 0 < E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := mul_pos E.g.val_fld_5168 (Real.exp_pos _)
    have hab : E.g.β * Real.exp ((t : ℝ) * E.g.η) ≤ E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := by
      apply mul_le_mul_of_nonneg_left _ E.g.val_fld_5168.le
      apply Real.exp_le_exp.mpr
      rw [add_mul, one_mul]
      linarith [E.g.val_fld_6058]
    rw [CoreArithmeticNs2422.absDef_114, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb,
      mul_div_mul_left _ _ E.g.val_fld_5168.ne', ← Real.exp_sub, Real.log_exp]
    ring
  have h_integral_hyp_18 : ∫ μ in E.artinGaloisDef_566 F.i, μ⁻¹ = E.artinGaloisDef_610 := by
    rw [SchemesCurvesNs564.artinGaloisDef_566, integral_biUnion_finset (s := fun t => E.g.absDef_114 t) _
      (fun t _ => measurableSet_Ioc)]
    · simp only [h_step_hyp_53554, Finset.sum_const, SchemesCurvesNs564.card_le_lem_4, Nat.card_Ico, nsmul_eq_mul]
      have hc : (F.i + 1) * E.N₁ - 1 - F.i * E.N₁ = E.N₁ - 1 := by
        rw [add_mul, one_mul]
        omega
      rw [hc, Nat.cast_sub (by have := E.prop_fld_1156; omega), Nat.cast_one, SchemesCurvesNs564.artinGaloisDef_610]
    · intro s _ t _ hst
      exact h_step_hyp_10064 s t hst
    · intro t _
      have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.val_fld_5168 (Real.exp_pos _)
      refine (ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono ?_)).mono_set Set.Ioc_subset_Icc_self
      intro μ hμ
      exact ne_of_gt (lt_of_lt_of_le ha hμ.1)
  have core_arithmetic_exists_lem_630 : ∀ j, F.α (j + 1) ≤ F.α j := by
    intro j
    rcases F.prop_fld_1046 j with h | ⟨h, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg E.g.val_fld_5168.le (by linarith [E.sc.artin_galois_le_lem_1846])
      linarith
  have hα : ∀ k, 0 ≤ F.α k := by
    intro k
    by_cases hk : F.r ≤ k
    · rw [F.prop_fld_196 k hk]
    · have h := antitone_nat_of_succ_le core_arithmetic_exists_lem_630 (le_of_lt (not_le.mp hk))
      rw [F.prop_fld_196 F.r le_rfl] at h
      exact h
  have hA : (0 : ℝ) ≤ (E.A : ℝ) := NNReal.coe_nonneg _
  have hsum : ∀ k μ, μ ∈ E.artinGaloisDef_566 F.i → E.convex_measure_ne_zero_lem_166 F.v F.τ k μ = F.v F.τ F.i k := by
    intro k μ hμ
    simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166]
    rw [Finset.sum_eq_single F.i]
    · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
    · intro j _ hj
      have hj' : μ ∉ E.artinGaloisDef_566 j := fun h => Set.disjoint_left.mp (h_step_hyp_53468 F.i j (Ne.symm hj)) hμ h
      rw [Set.indicator_of_notMem hj', mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr F.finrank_lt_of_prime_lem_2) h
  have h_abs_hyp_36 : ∀ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.convex_measure_ne_zero_lem_166 F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ
      = E.artinGaloisDef_610 * (F.α k * (F.v F.τ F.i k : ℝ)) / (E.A : ℝ) := by
    intro k
    have matrix_linear_exists_lem_288 : ∀ μ, ((E.convex_measure_ne_zero_lem_166 F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ =
        (E.artinGaloisDef_566 F.i).indicator (fun μ => ((F.v F.τ F.i k : ℝ) * (F.α k / (E.A : ℝ))) * μ⁻¹) μ := by
      intro μ
      by_cases hμ : μ ∈ E.artinGaloisDef_566 F.i
      · have he : F.e 0 F.τ k μ = (F.α k / (E.A : ℝ)).toNNReal := by
          simp only [SchemesCurvesNs564.ArtinGaloisNs662.e, SchemesCurvesNs564.artinGaloisDef_76, ↓reduceIte, add_zero,
            Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        rw [Set.indicator_of_mem hμ, hsum k μ hμ, he, Real.coe_toNNReal _ (div_nonneg (hα k) hA),
          div_eq_mul_inv]
      · have he : F.e 0 F.τ k μ = 0 := by
          simp only [SchemesCurvesNs564.ArtinGaloisNs662.e, SchemesCurvesNs564.artinGaloisDef_76, ↓reduceIte,
            Set.indicator_of_notMem hμ, mul_zero]
        rw [Set.indicator_of_notMem hμ, he, NNReal.coe_zero, mul_zero, zero_div]
    rw [integral_congr_ae (ae_of_all _ matrix_linear_exists_lem_288), setIntegral_indicator hmeas,
      Set.inter_eq_right.mpr hsub, integral_const_mul, h_integral_hyp_18]
    ring
  have h_sum_hyp_94 : ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ) =
      ∑ k ∈ Finset.range F.m', F.α k * (F.v F.τ F.i k : ℝ) := by
    apply Finset.sum_subset (Finset.range_mono F.r_le)
    intro k _ hk
    rw [F.prop_fld_196 k (by simpa using hk), zero_mul]
  unfold sumDef_634 sumIntegralDef
  rw [Finset.sum_eq_single F.τ]
  · rw [Finset.sum_congr rfl fun k _ => h_abs_hyp_36 k, ← Finset.sum_div, ← Finset.mul_sum,
      SchemesCurvesNs564.ArtinGaloisNs662.γ, h_sum_hyp_94]
  · intro τ' _ hτ'
    apply Finset.sum_eq_zero
    intro k _
    have h0 : ∀ μ, F.e 0 τ' k μ = 0 := by
      intro μ
      simp only [SchemesCurvesNs564.ArtinGaloisNs662.e, SchemesCurvesNs564.artinGaloisDef_76, hτ', ↓reduceIte]
    simp only [h0, NNReal.coe_zero, mul_zero, zero_div, integral_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370

end
