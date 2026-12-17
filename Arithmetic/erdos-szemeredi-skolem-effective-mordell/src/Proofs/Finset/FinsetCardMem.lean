module
public import Proofs.WittVector.WittNumberFieldPlace9

public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

variable {ι L : Type} [Field L] {v : AbsoluteValue L ℝ} {a : ι → L}

private theorem aux_mem_lem_117 (ha : Function.Injective a) {κ : ℝ} {i j k l : ι}
    (aux_sym_8910 : k ≠ l) (h : v (a i - a j) ≤ κ * v (a k - a l)) : (i, j, k, l) ∈ auxDef_4990 v a κ := by
  have hpos : 0 < v (a k - a l) := v.pos (sub_ne_zero.2 (ha.ne aux_sym_8910))
  refine ⟨aux_sym_8910, ?_⟩
  rw [auxDef_3910, map_div₀, div_le_iff₀ hpos]
  exact h

private theorem le_of_finset_lem_130 [DecidableEq ι] (ha : Function.Injective a) {aux_sym_6518 κ : ℝ} (hκ : aux_sym_6518 ≤ κ)
    (aux_sym_2720 : finsetCardDef_27 v a aux_sym_6518) (h_step_35581 : ∀ x y : L, v y ≤ aux_sym_6518 * v x → v (x + y) ≤ κ * v x)
    (T : Finset ι) :
    (∀ l₁ ∈ T, ∀ l₂ ∈ T, ∀ l₃ ∈ T, ∀ l ∉ T, v (a l₁ - a l₂) ≤ aux_sym_6518 * v (a l - a l₃)) →
      ∀ i ∈ T, AuxNs5212 (auxDef_4990 v a κ) T i := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hT i hi
  rcases lt_or_ge T.card 2 with hc | hc
  · obtain rfl : T = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun x hx => Finset.card_le_one.1 (by omega) x hx i hi⟩
    exact AuxNs5212.leaf i
  obtain ⟨A, h_step_4202, hA, h_step_8167, hsplit⟩ := aux_sym_2720 T hc
  obtain ⟨A', h_step_26657, h_step_18117, ⟨j, h_step_28200⟩, h_step_9400⟩ : ∃ A' ⊆ T, i ∉ A' ∧ A'.Nonempty ∧
      ∀ l ∈ A', ∀ l' ∈ T \ A', ∀ m ∈ T, ∀ m' ∈ T, v (a m - a m') ≤ aux_sym_6518 * v (a l - a l') := by
    by_cases h_step_2835 : i ∈ A
    · refine ⟨T \ A, Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 h).2 h_step_2835, h_step_8167, ?_⟩
      rw [Finset.sdiff_sdiff_eq_self h_step_4202]
      intro l hl l' hl' m hm m' hm'
      rw [v.map_sub (a l)]
      exact hsplit l' hl' l hl m hm m' hm'
    · exact ⟨A, h_step_4202, h_step_2835, hA, hsplit⟩
  have h_step_23378 := h_step_26657 h_step_28200
  have h_step_704 : i ∈ T \ A' := Finset.mem_sdiff.2 ⟨hi, h_step_18117⟩
  have mem {x y z w : ι} (hzw : z ≠ w) (h : v (a x - a y) ≤ aux_sym_6518 * v (a z - a w)) :
      (x, y, z, w) ∈ auxDef_4990 v a κ :=
    aux_mem_lem_117 ha hzw (h.trans (mul_le_mul_of_nonneg_right hκ (v.nonneg _)))
  refine AuxNs5212.node h_step_26657 h_step_18117 h_step_28200
    ⟨fun h => h_step_18117 (h ▸ h_step_28200), hi, h_step_23378, fun l hl => ?_, fun l hl => ?_⟩
    (fun l hl => ⟨fun l' hl' => ?_, fun l' hl' => ?_⟩)
    (ih _ (Finset.sdiff_ssubset h_step_26657 ⟨j, h_step_28200⟩) ?_ i h_step_704)
    (ih _ ((Finset.ssubset_iff_of_subset h_step_26657).2 ⟨i, hi, h_step_18117⟩) ?_ j h_step_28200)
  · exact mem (fun h => h_step_18117 (h ▸ h_step_28200)) (h_step_9400 j h_step_28200 i h_step_704 l hl i hi)
  · exact mem (fun h => hl (h ▸ hi)) (hT j h_step_23378 i hi i hi l hl)
  · exact mem (fun h => (Finset.mem_sdiff.1 hl').2 (h ▸ hl)) (h_step_9400 l hl l' hl' j h_step_23378 i hi)
  · have h_step_10141 := h_step_26657 hl
    refine aux_mem_lem_117 ha (fun h => hl' (h ▸ h_step_10141)) ?_
    have h := h_step_35581 (a l' - a l) (a l - a i) (hT l h_step_10141 i hi l h_step_10141 l' hl')
    rwa [sub_add_sub_cancel] at h
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases h_step_10141 : l ∈ T
    · have h_step_55396 : l ∈ A' := by
        by_contra h
        exact hl (Finset.mem_sdiff.2 ⟨h_step_10141, h⟩)
      exact h_step_9400 l h_step_55396 l₃ h₃ l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1
    · exact hT l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1 l₃
        (Finset.mem_sdiff.1 h₃).1 l h_step_10141
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases h_step_10141 : l ∈ T
    · rw [v.map_sub (a l)]
      exact h_step_9400 l₃ h₃ l (Finset.mem_sdiff.2 ⟨h_step_10141, hl⟩) l₁ (h_step_26657 h₁) l₂ (h_step_26657 h₂)
    · exact hT l₁ (h_step_26657 h₁) l₂ (h_step_26657 h₂) l₃ (h_step_26657 h₃) l h_step_10141

theorem aux_lem_9413 : finsetDef_105 := by
  intro ι _ _ L _ v a aux_sym_6518 κ ha hκ aux_sym_2720 h_step_35581 i
  exact le_of_finset_lem_130 ha hκ aux_sym_2720 h_step_35581 Finset.univ
    (fun _ _ _ _ _ _ l hl => absurd (Finset.mem_univ l) hl) i (Finset.mem_univ i)

end aux_sym_5167.aux_sym_3096.AuxNs150
