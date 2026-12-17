module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.FinsetSumNs2
open Finset Real
open scoped Classical

variable {Ω Ω' Ω₁ Ω₂ h_step_14797 α β : Type}

theorem sum_eq_of_finset_lem_40 (μ : aux_sym_4778 Ω) (X : Ω → α) {s : Finset α} (hs : μ.supp.image X ⊆ s) :
    μ.aux_sym_6188 X = ∑ x ∈ s, negMulLog (μ.aux_sym_10912 fun ω => X ω = x) := by
  unfold aux_sym_4778.aux_sym_6188
  refine sum_subset hs fun x _ hx => ?_
  have hempty : μ.supp.filter (fun ω => X ω = x) = ∅ := by
    refine filter_eq_empty_iff.2 fun ω hω hX => hx ?_
    exact mem_image.2 ⟨ω, hω, hX⟩
  simp [aux_sym_4778.aux_sym_10912, hempty]

theorem aux_eq_lem_14939 (μ : aux_sym_4778 Ω) (ν : aux_sym_4778 Ω') (X : Ω → α) (Y : Ω' → α)
    (h : ∀ E : α → Prop, (μ.aux_sym_10912 fun ω => E (X ω)) = ν.aux_sym_10912 fun ω => E (Y ω)) : μ.aux_sym_6188 X = ν.aux_sym_6188 Y := by
  rw [sum_eq_of_finset_lem_40 μ X (subset_union_left (s₂ := ν.supp.image Y)),
    sum_eq_of_finset_lem_40 ν Y (subset_union_right (s₁ := μ.supp.image X))]
  exact sum_congr rfl fun x _ => by rw [h (· = x)]

theorem aux_eq_lem_4977 (μ : aux_sym_4778 Ω) (ν : aux_sym_4778 Ω') (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (h : ∀ E : α × β → Prop, (μ.aux_sym_10912 fun ω => E (X ω, Y ω)) = ν.aux_sym_10912 fun ω => E (X' ω, Y' ω)) :
    μ.auxDef_13926 X Y = ν.auxDef_13926 X' Y' := by
  unfold aux_sym_4778.auxDef_13926
  rw [aux_eq_lem_14939 μ ν _ _ fun E => h E, aux_eq_lem_14939 μ ν Y Y' fun E => h fun p => E p.2]

theorem eq_of_finset_lem_306 (s : Finset Ω) (E : Ω → Prop) :
    (aux_sym_4778.aux_sym_250 s).aux_sym_10912 E = #(s.filter E) / #s := by
  simp [aux_sym_4778.aux_sym_10912, aux_sym_4778.aux_sym_250, div_eq_mul_inv]

theorem eq_of_finset_lem_168 (A : Finset Ω₁) (B : Finset Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    ((aux_sym_4778.aux_sym_250 A).aux_decl_100 (aux_sym_4778.aux_sym_250 B)).aux_sym_10912 E = #((A ×ˢ B).filter E) / (#A * #B) := by
  simp [aux_sym_4778.aux_sym_10912, aux_sym_4778.aux_decl_100, aux_sym_4778.aux_sym_250, div_eq_mul_inv, mul_comm]

theorem eq_of_finset_lem_66 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset h_step_14797) (hC : C.Nonempty)
    (E : Ω₁ × Ω₂ → Prop) :
    (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).aux_sym_10912 (fun ω => E (ω.1, ω.2.1)) = ((aux_sym_4778.aux_sym_250 A).aux_decl_100 (aux_sym_4778.aux_sym_250 B)).aux_sym_10912 E := by
  rw [eq_of_finset_lem_306, eq_of_finset_lem_168]
  have hcard : #((A ×ˢ B ×ˢ C).filter fun ω => E (ω.1, ω.2.1)) = #((A ×ˢ B).filter E) * #C := by
    simp only [card_filter, sum_product, sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have aux_sym_9176 : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  rw [hcard, card_product, card_product]
  push_cast
  rw [← mul_assoc, mul_div_mul_right _ _ aux_sym_9176]

theorem aux_eq_lem_10979 {γ : Type} (μ : aux_sym_4778 Ω) (W : Ω → γ) (hμ : μ.sumDef_69) (E : Ω → Prop) :
    ((μ.aux_decl_2 W).aux_sym_10912 fun x => E x.1) = μ.aux_sym_10912 E := by
  unfold aux_sym_4778.aux_sym_10912 aux_sym_4778.aux_decl_2
  simp only
  rw [filter_filter, sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun ω₁ h₁ => ?_
  by_cases hE : E ω₁
  · simp only [hE, and_true, ite_true]
    set p := μ.aux_sym_10912 fun ω => W ω = W ω₁ with h_step_12248
    have hp : p = ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
      rw [h_step_12248, aux_sym_4778.aux_sym_10912, sum_filter]
      exact sum_congr rfl fun y _ => by simp only [eq_comm]
    have hle : μ.w ω₁ ≤ p :=
      single_le_sum (f := μ.w) (fun ω _ => hμ.1 ω) (mem_filter.2 ⟨h₁, rfl⟩)
    calc (∑ y ∈ μ.supp, if W ω₁ = W y then μ.w ω₁ * μ.w y / μ.aux_sym_10912 (fun ω => W ω = W ω₁) else 0)
        = μ.w ω₁ / p * ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          split_ifs
          · rw [h_step_12248]
            ring
          · ring
      _ = μ.w ω₁ := by
          rw [← hp]
          by_cases hp0 : p = 0
          · rw [hp0, mul_zero]
            linarith [hμ.1 ω₁]
          · rw [div_mul_cancel₀ _ hp0]
  · simp [hE]

theorem aux_eq_lem_7922 {γ : Type} (μ : aux_sym_4778 Ω) (W : Ω → γ) (hμ : μ.sumDef_69) (E : Ω → Prop) :
    ((μ.aux_decl_2 W).aux_sym_10912 fun x => E x.2) = μ.aux_sym_10912 E := by
  rw [← aux_eq_lem_10979 μ W hμ E]
  unfold aux_sym_4778.aux_sym_10912 aux_sym_4778.aux_decl_2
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

end AuxNs3019.AuxNs6261.FinsetSumNs2
