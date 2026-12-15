module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs770LogExpExistsPart2

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ} {j n : ℕ}
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}

theorem convex_measure_le_lem_1934 {Y Y' : ConvexMeasureNs106 matrixDef_658} (h : Y ≤ Y') : logDef_70 Y' I j ≤ logDef_70 Y I j := by
  cases isEmpty_or_nonempty (CMFieldProperties I j)
  · simp [logDef_70]
  unfold logDef_70
  have hf : (CMFieldProperties.convexMeasureDef_462 Y' : CMFieldProperties I j → ConvexMeasureNs544 I j).FactorsThrough (CMFieldProperties.convexMeasureDef_462 Y) :=
    fun _ _ => CMFieldProperties.combinatorics_graph_eq_lem_3966 h
  refine Real.log_le_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))) (Nat.cast_le.2 ?_)
  refine card_le_card_of_surjOn (Function.extend (CMFieldProperties.convexMeasureDef_462 Y) (CMFieldProperties.convexMeasureDef_462 Y') id) fun _ hb => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hb
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrable_eq_lem_100 {x : ConvexMeasureNs406 matrixDef_658} (hx : x.ConvexMeasureNs1992 I) (j : ℕ) :
    IntegrableOn (fun t => logDef_70 (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => logDef_70 (x t) I j := fun _ _ h => convex_measure_le_lem_1934 (hx.mono h)
  refine ((hanti.antitoneOn _).integrableOn_isCompact (isCompact_Icc (a := 0) (b := t₀)))
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  rw [top_unique (ht₀.symm.le.trans (hx.mono (not_le.1 fun h => ht.2 ⟨le_of_lt ht.1, h⟩).le)),
    combinatorics_graph_eq_zero_lem_554]

theorem log_sum_mem_lem_20 (x : ConvexMeasureNs406 matrixDef_658) (I : Finset matrixDef_658) (j : ℕ) :
    integralDef_22 x I j = (∫ t in Set.Ioi (0 : ℝ), logDef_70 (x (t * (absDef_16 j)⁻¹)) I j) / 2 := by
  have h := integral_comp_mul_right_Ioi (fun t => logDef_70 (x t) I j) 0 (inv_pos.2 (sqrt_lt_lem_10 j))
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  rw [h, integralDef_22]
  ring

theorem log_card_sum_le_lem_6 (hx : ∀ c, (s.x c).ConvexMeasureNs1992 I) {M : ℝ} (prop_fld_1538 : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M)
    (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    IsIntegralLePred8 (coreArithmeticDef_476 s I E j n τ) (fun e : E => e * absDef_16 j) ≤
      ∑ c, coreArithmeticDef_958 τ c * integralDef_22 (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := sqrt_lt_lem_10 j
  have hL : 0 ≤ (n : ℝ) * Real.log (Fintype.card κ) :=
    mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ,
      A = (Set.Ioc 0 (M * absDef_16 j)).indicator fun _ => n * Real.log (Fintype.card κ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : κ → ℝ → ℝ,
      B = fun c t => coreArithmeticDef_958 τ c * logDef_70 (s.x c (t * (absDef_16 j)⁻¹)) I j := ⟨_, rfl⟩
  have hBi (c : κ) : IntegrableOn (B c) (Set.Ioi 0) := by
    subst hB
    exact ((integrableOn_Ioi_comp_mul_right_iff (fun t => logDef_70 (s.x c t) I j) 0
      (inv_pos.2 hw)).2 (by simpa using integrable_eq_lem_100 (hx c) j)).const_mul _
  have h_submodule_hyp_62 : IntegrableOn A (Set.Ioi 0) := by
    subst hA
    exact ((integrableOn_const (μ := volume) (s := Set.Ioc 0 (M * absDef_16 j))
      measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have hR (t : ℝ) : 0 ≤ A t + ∑ c, B c t := by
    subst hA hB
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => hL) _)
      (sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hS := integrable_finsetSum univ fun c _ => hBi c
  have key : IsIntegralLePred8 (coreArithmeticDef_476 s I E j n τ) (fun e : E => e * absDef_16 j) * 2 ≤
      ∫ t in Set.Ioi 0, (A t + ∑ c, B c t) := by
    rw [IsIntegralLePred8, div_mul_cancel₀ _ two_ne_zero]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_) (h_submodule_hyp_62.add hS)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.iSup_le (fun e => ?_) (hR t))
    · split_ifs
      exacts [log_exp_exists_lem_4 _ _, le_rfl]
    · split_ifs with hte
      · have h_step_hyp_11592 : t * (absDef_16 j)⁻¹ ≤ e := by
          simpa [hw.ne'] using mul_le_mul_of_nonneg_right hte (inv_nonneg.2 hw.le)
        subst hA hB
        dsimp only
        rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (M * absDef_16 j) from
          ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩)]
        exact (log_card_sum_le_lem_12 hn h e).trans (add_le_add le_rfl (sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (convex_measure_le_lem_1934 ((hx c).mono h_step_hyp_11592)) (Nat.cast_nonneg _)))
      · exact hR t
  have hAint : ∫ t in Set.Ioi 0, A t = M * absDef_16 j * (n * Real.log (Fintype.card κ)) := by
    rw [hA, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
      setIntegral_const, Real.volume_real_Ioc_of_le (mul_nonneg prop_fld_1538 hw.le), smul_eq_mul, sub_zero]
  have hBint (c : κ) : ∫ t in Set.Ioi 0, B c t = 2 * (coreArithmeticDef_958 τ c * integralDef_22 (s.x c) I j) := by
    subst hB
    rw [integral_const_mul, log_sum_mem_lem_20]
    ring
  rw [integral_add h_submodule_hyp_62 hS, integral_finsetSum univ fun c _ => hBi c] at key
  simp only [hAint, hBint, ← mul_sum] at key
  nlinarith [core_arithmetic_le_lem_3084 j, mul_nonneg prop_fld_1538 hL]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
