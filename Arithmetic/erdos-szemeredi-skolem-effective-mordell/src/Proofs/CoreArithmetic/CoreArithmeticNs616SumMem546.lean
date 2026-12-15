module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs616
open Finset Real
open scoped Classical

variable {Ω Ω' Ω₁ Ω₂ h_step_hyp_16796 α β : Type}

theorem sum_mem_lem_546 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) {s : Finset α} (hs : μ.supp.image X ⊆ s) :
    μ.artinGaloisDef_934 X = ∑ x ∈ s, negMulLog (μ.normDef_24 fun ω => X ω = x) := by
  unfold CoreArithmeticNs1810.artinGaloisDef_934
  refine sum_subset hs fun x _ hx => ?_
  have hempty : μ.supp.filter (fun ω => X ω = x) = ∅ := by
    refine filter_eq_empty_iff.2 fun ω hω hX => hx ?_
    exact mem_image.2 ⟨ω, hω, hX⟩
  simp [CoreArithmeticNs1810.normDef_24, hempty]

theorem core_arithmetic_eq_lem_23146 (μ : CoreArithmeticNs1810 Ω) (ν : CoreArithmeticNs1810 Ω') (X : Ω → α) (Y : Ω' → α)
    (h : ∀ E : α → Prop, (μ.normDef_24 fun ω => E (X ω)) = ν.normDef_24 fun ω => E (Y ω)) : μ.artinGaloisDef_934 X = ν.artinGaloisDef_934 Y := by
  rw [sum_mem_lem_546 μ X (subset_union_left (s₂ := ν.supp.image Y)),
    sum_mem_lem_546 ν Y (subset_union_right (s₁ := μ.supp.image X))]
  exact sum_congr rfl fun x _ => by rw [h (· = x)]

theorem core_arithmetic_eq_lem_7692 (μ : CoreArithmeticNs1810 Ω) (ν : CoreArithmeticNs1810 Ω') (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (h : ∀ E : α × β → Prop, (μ.normDef_24 fun ω => E (X ω, Y ω)) = ν.normDef_24 fun ω => E (X' ω, Y' ω)) :
    μ.abelianHeightsDef_846 X Y = ν.abelianHeightsDef_846 X' Y' := by
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  rw [core_arithmetic_eq_lem_23146 μ ν _ _ fun E => h E, core_arithmetic_eq_lem_23146 μ ν Y Y' fun E => h fun p => E p.2]

theorem combinatorics_graph_eq_lem_4428 (s : Finset Ω) (E : Ω → Prop) :
    (CoreArithmeticNs1810.ncard_eq_lem s).normDef_24 E = #(s.filter E) / #s := by
  simp [CoreArithmeticNs1810.normDef_24, CoreArithmeticNs1810.ncard_eq_lem, div_eq_mul_inv]

theorem core_arithmetic_eq_lem_9452 (A : Finset Ω₁) (B : Finset Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    ((CoreArithmeticNs1810.ncard_eq_lem A).sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs1810.ncard_eq_lem B)).normDef_24 E = #((A ×ˢ B).filter E) / (#A * #B) := by
  simp [CoreArithmeticNs1810.normDef_24, CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem, CoreArithmeticNs1810.ncard_eq_lem, div_eq_mul_inv, mul_comm]

theorem core_arithmetic_eq_lem_3674 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset h_step_hyp_16796) (hC : C.Nonempty)
    (E : Ω₁ × Ω₂ → Prop) :
    (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).normDef_24 (fun ω => E (ω.1, ω.2.1)) = ((CoreArithmeticNs1810.ncard_eq_lem A).sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs1810.ncard_eq_lem B)).normDef_24 E := by
  rw [combinatorics_graph_eq_lem_4428, core_arithmetic_eq_lem_9452]
  have hcard : #((A ×ˢ B ×ˢ C).filter fun ω => E (ω.1, ω.2.1)) = #((A ×ˢ B).filter E) * #C := by
    simp only [card_filter, sum_product, sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have val_fld_5594 : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  rw [hcard, card_product, card_product]
  push_cast
  rw [← mul_assoc, mul_div_mul_right _ _ val_fld_5594]

theorem core_arithmetic_eq_lem_17022 {γ : Type} (μ : CoreArithmeticNs1810 Ω) (W : Ω → γ) (hμ : μ.IsSumLePred20) (E : Ω → Prop) :
    ((μ.IsSumEqPred W).normDef_24 fun x => E x.1) = μ.normDef_24 E := by
  unfold CoreArithmeticNs1810.normDef_24 CoreArithmeticNs1810.IsSumEqPred
  simp only
  rw [filter_filter, sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun ω₁ h₁ => ?_
  by_cases hE : E ω₁
  · simp only [hE, and_true, ite_true]
    set p := μ.normDef_24 fun ω => W ω = W ω₁ with h_step_hyp_13888
    have hp : p = ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
      rw [h_step_hyp_13888, CoreArithmeticNs1810.normDef_24, sum_filter]
      exact sum_congr rfl fun y _ => by simp only [eq_comm]
    have hle : μ.w ω₁ ≤ p :=
      single_le_sum (f := μ.w) (fun ω _ => hμ.1 ω) (mem_filter.2 ⟨h₁, rfl⟩)
    calc (∑ y ∈ μ.supp, if W ω₁ = W y then μ.w ω₁ * μ.w y / μ.normDef_24 (fun ω => W ω = W ω₁) else 0)
        = μ.w ω₁ / p * ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          split_ifs
          · rw [h_step_hyp_13888]
            ring
          · ring
      _ = μ.w ω₁ := by
          rw [← hp]
          by_cases hp0 : p = 0
          · rw [hp0, mul_zero]
            linarith [hμ.1 ω₁]
          · rw [div_mul_cancel₀ _ hp0]
  · simp [hE]

theorem core_arithmetic_eq_lem_12308 {γ : Type} (μ : CoreArithmeticNs1810 Ω) (W : Ω → γ) (hμ : μ.IsSumLePred20) (E : Ω → Prop) :
    ((μ.IsSumEqPred W).normDef_24 fun x => E x.2) = μ.normDef_24 E := by
  rw [← core_arithmetic_eq_lem_17022 μ W hμ E]
  unfold CoreArithmeticNs1810.normDef_24 CoreArithmeticNs1810.IsSumEqPred
  simp only
  rw [filter_filter, filter_filter]
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter] at hx
    simp only [Prod.fst_swap, Prod.snd_swap, hx.2.1]
    ring

end Corollaries.SumProduct.CoreArithmeticNs616
