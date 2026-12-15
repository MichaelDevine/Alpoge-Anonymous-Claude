module
public import Proofs.ArtinGalois.ArtinGaloisNs66SumLe4
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpLe84

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_2224 {c : ℕ} {w : CombinatoricsGraphNs232 L} {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p)
    (hS : IsArtinGaloisLePred134 c w S) : IsCardLePred112 c w S := by
  intro sc g hR hp σ₀ σ₁ _ _ _ _ j hcard τ PolynomialRingsNs1658 hφ hf l Lw core_arithmetic_prop_lem_2620 hout hL h_ne_hyp_92 N _ h_step_hyp_47426 h_step_hyp_44734 _ _ _ _ X T₀ T₁ h_mem_hyp_3464 h_exp_card_le_hyp_4
    h_lt_hyp_20 AlgebraicNumbers _ U hU hU₀ hU₁ hQb hE hN hN' u u' hu hu' h_log_height_hyp_38 h_step_hyp_20226 V₀ V₀' h_step_hyp_53970 h_step_hyp_17568 hq hq' x x' hx hx'
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_6406 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have h_lin_indep_not_hyp : ∀ i, (PolynomialRingsNs1658 (some (.inr j), τ)).f i ≤ (PolynomialRingsNs1658 (none, τ)).f i ∧
      (PolynomialRingsNs1658 (none, τ)).f i ≤ (PolynomialRingsNs1658 (some (.inr j), τ)).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + Lw
    · rw [core_arithmetic_prop_lem_2620 i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have h_exp_hyp_76 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) :=
    AnalyticZeroFree.exp_le_lem_84 g (by omega)
  have hhi : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := AnalyticZeroFree.exp_le_lem_84 g (show min (l + Lw) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have matrix_linear_eq_lem_9940 : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have h_eq_hyp_4880 : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      ((p.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + Lw) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + Lw := by
      exact_mod_cast (show min (l + Lw) g.K ≤ min l g.K + Lw by omega)
    linarith
  have h_exists_hyp_82 : ∀ m μ, (PolynomialRingsNs1658 (some (.inr j), τ)).convex_measure_eq_lem_2594 m μ ≤ (PolynomialRingsNs1658 (none, τ)).convex_measure_eq_lem_2594 m μ ∧
      (PolynomialRingsNs1658 (none, τ)).convex_measure_eq_lem_2594 (m + 1) μ ≤ (PolynomialRingsNs1658 (some (.inr j), τ)).convex_measure_eq_lem_2594 m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.absDef_114 i
    · obtain ⟨i, hi, h_step_hyp_31552⟩ := hμ
      have key : ∀ (s : WittSubspaceNs8 g) (m : ℕ), s.convex_measure_eq_lem_2594 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => AnalyticZeroFree.convex_measure_lt_lem_264 s hi h_step_hyp_31552 m
      simp only [key, hφ]
      exact ⟨AnalyticZeroFree.convex_measure_le_lem_2464 (h_lin_indep_not_hyp i).1, AnalyticZeroFree.convex_measure_le_lem_1182 (h_lin_indep_not_hyp i).2⟩
    · push_neg at hμ
      simp only [AnalyticZeroFree.convex_measure_eq_zero_lem_210 _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((PolynomialRingsNs1658 (none, τ)).convex_measure_eq_lem_2594 m μ : ℝ) - (PolynomialRingsNs1658 (some (.inr j), τ)).convex_measure_eq_lem_2594 m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((PolynomialRingsNs1658 (none, τ)).convex_measure_eq_lem_2594 m μ : ℝ) - (PolynomialRingsNs1658 (some (.inr j), τ)).convex_measure_eq_lem_2594 m μ) ∧
        g.β * (((PolynomialRingsNs1658 (none, τ)).convex_measure_eq_lem_2594 m μ : ℝ) - (PolynomialRingsNs1658 (some (.inr j), τ)).convex_measure_eq_lem_2594 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.absDef_114 i
    · obtain ⟨i, hi, h_step_hyp_31552⟩ := hμ
      have key : ∀ (s : WittSubspaceNs8 g) (m : ℕ), s.convex_measure_eq_lem_2594 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => AnalyticZeroFree.convex_measure_lt_lem_264 s hi h_step_hyp_31552 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + Lw
      · have hfi := core_arithmetic_prop_lem_2620 i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (PolynomialRingsNs1658 (some (.inr j), τ)).f i := by
          by_contra coeff_ne_zero_of_val_lem
          rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h1 | h1
          · simp [h1, show m < (PolynomialRingsNs1658 (some (.inr j), τ)).f i + 1 by omega] at hd
          · simp [show ¬ m < (PolynomialRingsNs1658 (some (.inr j), τ)).f i + 1 by omega,
              show ¬ m < (PolynomialRingsNs1658 (some (.inr j), τ)).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((PolynomialRingsNs1658 (some (.inr j), τ)).f i)), if_neg (lt_irrefl ((PolynomialRingsNs1658 (some (.inr j), τ)).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_step_hyp_31552.1
        have h_le_hyp_15306 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_hyp_31552.2
        have e1 := AnalyticZeroFree.exp_le_lem_84 g (show min l g.K ≤ i by omega)
        have e2 := AnalyticZeroFree.exp_le_lem_84 g (show i + 1 ≤ min (l + Lw) g.K by omega)
        rw [Nat.cast_succ] at e2
        have matrix_linear_eq_lem_9940 : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le val_fld_6406, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [AnalyticZeroFree.convex_measure_eq_zero_lem_210 _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  have heq : ∀ τ', τ' ≠ τ → (PolynomialRingsNs1658 (none, τ')).convex_measure_eq_lem_2594 = (PolynomialRingsNs1658 (some (.inr j), τ')).convex_measure_eq_lem_2594 := by
    intro τ' hτ'
    funext m μ
    unfold WittSubspaceNs8.convex_measure_eq_lem_2594
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ (none, τ') i, hφ (some (.inr j), τ') i, h_ne_hyp_92 τ' hτ' i]
  let MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers :=
    { j := j, τ := τ, card := hcard, a := fun α => (PolynomialRingsNs1658 α).convex_measure_eq_lem_2594,
      convex_measure_eq_lem_2594 := fun α => AnalyticZeroFree.measurable_sum_lt_lem (PolynomialRingsNs1658 α) (hf α), prop_fld_2110 := fun α => AnalyticZeroFree.convex_measure_le_lem_2290 (PolynomialRingsNs1658 α),
      le_one := fun α => AnalyticZeroFree.convex_measure_exists_lem_256 (PolynomialRingsNs1658 α), MatrixLinearNs298 := g.β, prop_fld_398 := le_rfl,
      prop_fld_672 := le_mul_of_one_le_right hβ.le val_fld_6406, int := h_exists_hyp_82, abelian_heights_eq_lem_3072 := fun m μ hd => (hdiff m μ hd).2,
      eq := heq, X := X, T₀ := T₀, T₁ := T₁, val_fld_4334 := h_mem_hyp_3464, card_le_fld_22 := h_exp_card_le_hyp_4, deriv_norm_eventually_lem := h_lt_hyp_20, U := U, prop_fld_380 := hU,
      prop_fld_1116 := hU₀, prop_fld_922 := hU₁, prop_fld_1736 := hQb, h_mem_hyp_1340 := hE, val_fld_5894 := ⟨hN, hN'⟩ }
  exact hS sc g hR hp σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers MatrixLinearNs2022 _ _ hlo h_exp_hyp_76 hhi h_eq_hyp_4880 (fun m μ hd => (hdiff m μ hd).1)
    u u' hu hu' h_log_height_hyp_38 h_step_hyp_20226 V₀ V₀' h_step_hyp_53970 h_step_hyp_17568 hq hq' x x' hx hx'

theorem artin_galois_prop_lem_2686 (hH : IsExpGaloisExistsPred L) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (cp : ArtinGaloisStruct10 w.toExt) (p : CoreArithmeticNs226 L) (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p), IsCardLePred112 c w S := by
  obtain ⟨c, hc⟩ := artin_galois_prop_lem_2790 hH
  exact ⟨c, fun w cp p S => artin_galois_prop_lem_2224 S (hc w cp p S)⟩

end ArtinDedekindLSeries.ArtinGaloisNs66
