module
public import Proofs.NumberField.NumberFieldFinsetSumEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs3769
open NumberField Module TopologicalSpace AuxNs4790

private theorem finset_sum_le_lem_91 {α : Type*} {l n : α → ℝ} (hl : l.support.Finite)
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

theorem aux_lem_32600 (hW : numberFieldDef_145) (hU : AuxNs965) (hS : AuxNs4785)
    (h : numberFieldFinrankFinsetDef_19) : numberFieldFinrankFinsetDef_11 := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, h_step_50784, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, aux_sym_5944, h_step_29434, aux_sym_8274⟩ := aux_le_lem_801 hU D Z₀ h_step_50784
  refine ⟨Z, aux_sym_5944, fun S h_step_55577 aux_sym_7133 aux_sym_966 h_step_10913 h_step_54600 h_step_22731 => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H h_step_55577 aux_sym_966 (fun _ => aux_sym_7133) h_step_10913 h_step_22731 (fun _ => h_step_54600)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hr P hP => ?_⟩
  have hfin := hW k V D aux_sym_7133 h_step_54600 F P fun hx => hP (aux_sym_8274 hx)
  obtain ⟨T₁, T, hT₁, hle⟩ :=
    finset_sum_le_lem_91 (n := fun w : aux_sym_9762 F => w.aux_sym_4393) hfin aux_le_lem_7951
      (fun w => ∃ v ∈ S, w.auxDef_100 v) (fun w => ∀ v ∈ S, ¬ w.auxDef_100 v) fun w => by simp
  have hT := hC₀ F hr P (fun hx => hP (h_step_29434 hx)) T fun _ => 0
  simp only [Finset.sum_coe_sort T (fun w => aux_sym_7133 F P w - w.aux_sym_4393)] at hT
  have h_step_37418 := hC F T₁ hT₁
  have hd : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
  have hsub := div_le_div_of_nonneg_right hle hd
  rw [sub_div, add_div] at hsub
  have h_step_51986 : (∑ w ∈ T₁, w.aux_sym_4393) / finrank k F ≤ max C 0 :=
    div_le_of_le_mul₀ hd (le_max_right _ _)
      (h_step_37418.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd))
  change h_step_55577.aux_decl_136 P + (∑ᶠ w, aux_sym_7133 F P w) / finrank k F ≤
    (∑ᶠ (w : aux_sym_9762 F) (_ : ∀ v ∈ S, ¬ w.auxDef_100 v), min (aux_sym_7133 F P w) w.aux_sym_4393) / finrank k F +
      numberFieldFinrankLogDef_100 k F + ε * aux_sym_966.aux_decl_136 P + (C₀ + max C 0)
  linarith

end aux_sym_5167.AuxNs416.AuxNs3769
