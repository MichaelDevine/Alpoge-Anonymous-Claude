import Proofs.IntermediateField.IntermediateFieldValuationMatrix11

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem aux_sym_6419 : auxDef_5194 := by
  intro k hF hP hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Z aux_sym_5944
  have hC := k.aux_sym_5632
  have := ht.aux_lem_595
  obtain ⟨Φ, hs⟩ := aux_lem_18817 hs0
  obtain ⟨-, -, -, aux_sym_9157, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨Z₁, a1, a2⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l₁, h₁⟩ := hP L ι (Z ∪ Z₁) (by simp [aux_sym_5944, a1])
  obtain ⟨⟨n₁, -⟩, -⟩ := a2 l₁ fun z hz => h₁ z (Finset.mem_union_right _ hz)
  obtain ⟨Z₂, aux_sym_8407, aux_sym_6691⟩ := hG L Ω F t ht ι s hs0 Φ (aux_sym_1389 Ω s (aux_decl_730 Ω s l₁)).support hs
  obtain ⟨l₂, h₂⟩ := hP L ι Z₂ aux_sym_8407
  obtain ⟨⟨n₂, m₂, -⟩, hd⟩ := aux_sym_6691 l₂ h₂
  have p₂ := (aux_sym_9157 _ n₂).2.1 m₂
  by_cases h0 : aux_sym_1389 Ω s (aux_decl_730 Ω s l₁) = 0
  · exact ⟨l₁, fun z hz => h₁ z (Finset.mem_union_left _ hz), n₁, fun y => by simp [h0]⟩
  have hu0 := div_ne_zero n₁ n₂
  have hu : ∀ y : aux_sym_9762 Ω F, y.aux_sym_61 (aux_decl_730 Ω s l₁ / aux_decl_730 Ω s l₂) =
      aux_sym_1389 Ω s (aux_decl_730 Ω s l₁) y - aux_sym_1389 Ω s (aux_decl_730 Ω s l₂) y := fun y => by
    simp [aux_sym_1389, y.aux_eq_lem_10546 hC.aux_sym_7194 n₁ n₂, aux_sym_171 hC.fld_2726 n₁, aux_sym_171 hC.fld_2726 n₂]
  have hc0 : ∀ (y : aux_sym_9762 Ω F) (c : Ω), y.aux_sym_61 (algebraMap Ω F c) = 0 := fun y c => by
    rcases eq_or_ne c 0 with rfl | h
    · rw [map_zero, y.aux_sym_210]
    · exact hC.fld_124 Ω F y c h
  have hnc : ∀ c, aux_decl_730 Ω s l₁ / aux_decl_730 Ω s l₂ ≠ algebraMap Ω F c := fun c h => h0 (Finsupp.ext fun y => by
    by_contra hy
    have := hu y
    rw [h, hc0, hd y (Finsupp.mem_support_iff.2 hy), sub_zero] at this
    exact hy this.symm)
  obtain ⟨D, hD⟩ := hC.aux_sym_4124 Ω F _ hnc
  let X : Frame Ω F := ⟨_, D, hD⟩
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((Z.image fun z => l₁ ⬝ᵥ z / l₂ ⬝ᵥ z) ∪
    (X.K.support.image fun y => y.val X.x).preimage (algebraMap L Ω) (algebraMap L Ω).injective.injOn)
  have e : aux_decl_730 Ω s (l₁ - c • l₂) = (X.x - aux_sym_2745 Ω c) * aux_decl_730 Ω s l₂ := by
    rw [sub_mul, div_mul_cancel₀ _ n₂]
    simp [aux_decl_730, aux_sym_2745, sub_mul, Finset.mul_sum, mul_assoc]
  have hx := sub_ne_zero.2 (hnc (algebraMap L Ω c))
  refine ⟨l₁ - c • l₂, fun z hz h => hc (Finset.mem_union_left _ (Finset.mem_image.2 ⟨z, hz, ?_⟩)),
    e ▸ mul_ne_zero hx n₂, fun y => ?_⟩
  · rw [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at h
    have := h₁ z (Finset.mem_union_left _ hz)
    rw [h] at this ⊢
    exact mul_div_cancel_right₀ _ (right_ne_zero_of_mul this)
  have e1 : aux_sym_1389 Ω s (aux_decl_730 Ω s (l₁ - c • l₂)) y = y.aux_sym_61 (X.x - aux_sym_2745 Ω c) + aux_sym_1389 Ω s (aux_decl_730 Ω s l₂) y := by
    rw [e, aux_sym_1389, aux_sym_1389, Finsupp.add_apply, Finsupp.add_apply, aux_sym_171 hC.fld_2726 (mul_ne_zero hx n₂),
      aux_sym_171 hC.fld_2726 n₂, hC.aux_sym_7194 Ω F y _ _ hx n₂, add_assoc]
  rw [e1]
  rcases (show (0 : ℤ) ≤ _ from p₂ y).eq_or_lt with h | h
  · by_contra h1
    have h2 := (k.fld_2115 Ω F X y).2.2 1 (-algebraMap L Ω c) one_ne_zero
    rw [one_smul, map_neg, ← sub_eq_add_neg] at h2
    refine hc (Finset.mem_union_right _ (Finset.mem_preimage.2 (Finset.mem_image.2 ⟨y, Finsupp.mem_support_iff.2 ?_,
      y.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (Or.inr ?_)⟩)))
    · unfold aux_sym_2745 at h1
      omega
    · unfold aux_sym_2745 at h1
      omega
  · have h1 : aux_sym_1389 Ω s (aux_decl_730 Ω s l₁) y = 0 := by_contra fun h' => h.ne' (hd y (Finsupp.mem_support_iff.2 h'))
    have h2 := hu y
    rw [sub_eq_add_neg, aux_sym_2745, ← map_neg, y.aux_lem_25731 hC hu0 (by rw [hc0]; omega)]
    omega

end aux_sym_5167.AuxNs6225.Inter
