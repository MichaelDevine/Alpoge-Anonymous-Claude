module
public import Proofs.CoreArithmetic.CoreArithmeticNs2212SumMemSupp

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2212
open NumberField Module TopologicalSpace SchemesCurvesPointsNs

private theorem sum_le_of_supp_lem_6 {α : Type*} {l n : α → ℝ} (hl : l.support.Finite)
    (hn : ∀ w, 0 ≤ n w) (p q : α → Prop) (hpq : ∀ w, q w ↔ ¬ p w) :
    ∃ T₁ T : Finset α, (∀ w ∈ T₁, p w) ∧
      ∑ᶠ w, l w - ∑ᶠ (w : α) (_ : q w), min (l w) (n w) ≤
        ∑ w ∈ T, (l w - n w) + ∑ w ∈ T₁, n w := by
  classical
  set s := hl.toFinset with hs
  refine ⟨s.filter p, s.filter (fun w => p w ∨ n w < l w),
    fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  have h₁ : ∑ᶠ w, l w = ∑ w ∈ s, l w :=
    finsum_eq_sum_of_support_subset l hl.coe_toFinset.superset
  have h₂ : ∑ᶠ (w : α) (_ : q w), min (l w) (n w) =
      ∑ w ∈ s, if q w then min (l w) (n w) else 0 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact finsum_congr fun w => finsum_eq_if
    · intro w hw
      rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hw
      simp [h0, min_eq_left (hn w)]
  rw [h₁, h₂, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hp : p w
  · have hq : ¬ q w := fun h => (hpq w).1 h hp
    simp only [hp, hq, true_or, ite_true, ite_false]
    linarith
  · have hq : q w := (hpq w).2 hp
    by_cases hlt : n w < l w
    · simp only [hp, hq, hlt, or_true, ite_true, ite_false, min_eq_right hlt.le]
      linarith
    · simp only [hp, hq, hlt, or_false, ite_true, ite_false, min_eq_left (not_lt.1 hlt)]
      linarith

theorem core_arithmetic_prop_lem_3850 (hW : SuppStruct16) (hU : SchemesCurvesNs120) (hS : WittSubspaceNs834)
    (h : CoreArithmeticStruct320) : FinrankStruct38 := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, h_le_hyp_14048, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_33430, val_fld_5042⟩ := core_arithmetic_ne_lem_24 hU D Z₀ h_le_hyp_14048
  refine ⟨Z, IsConvexMeasureExistsPred82, fun S h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 h_eq_hyp_1922 h_le_hyp_15032 h_step_hyp_25724 => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H h_step_hyp_62784 abelianHeightsDef_64 (fun _ => discrLogAbsDef_6) h_eq_hyp_1922 h_step_hyp_25724 (fun _ => h_le_hyp_15032)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hr P hP => ?_⟩
  have hfin := hW k V D discrLogAbsDef_6 h_le_hyp_15032 F P fun hx => hP (val_fld_5042 hx)
  obtain ⟨T₁, T, hT₁, hle⟩ :=
    sum_le_of_supp_lem_6 (n := fun w : Place F => w.logNorm) hfin log_ne_zero_lem_22
      (fun w => ∃ v ∈ S, w.LiesOver2 v) (fun w => ∀ v ∈ S, ¬ w.LiesOver2 v) fun w => by simp
  have hT := hC₀ F hr P (fun hx => hP (h_step_hyp_33430 hx)) T fun _ => 0
  simp only [Finset.sum_coe_sort T (fun w => discrLogAbsDef_6 F P w - w.logNorm)] at hT
  have h_eq_hyp_6502 := hC F T₁ hT₁
  have hd : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
  have hsub := div_le_div_of_nonneg_right hle hd
  rw [sub_div, add_div] at hsub
  have h_tendsto_hyp_138 : (∑ w ∈ T₁, w.logNorm) / finrank k F ≤ max C 0 :=
    div_le_of_le_mul₀ hd (le_max_right _ _)
      (h_eq_hyp_6502.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd))
  change h_step_hyp_62784.height_2 P + (∑ᶠ w, discrLogAbsDef_6 F P w) / finrank k F ≤
    (∑ᶠ (w : Place F) (_ : ∀ v ∈ S, ¬ w.LiesOver2 v), min (discrLogAbsDef_6 F P w) w.logNorm) / finrank k F +
      discrFinrankLogDef_2 k F + ε * abelianHeightsDef_64.height_2 P + (C₀ + max C 0)
  linarith

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2212
