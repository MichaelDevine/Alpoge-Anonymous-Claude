module
public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

variable {ι L : Type} [Field L] {v : AbsoluteValue L ℝ} {a : ι → L}

private theorem combinatorics_graph_mem_of_inj_lem (ha : Function.Injective a) {κ : ℝ} {i j k l : ι}
    (artin_galois_exists_lem_838 : k ≠ l) (h : v (a i - a j) ≤ κ * v (a k - a l)) : (i, j, k, l) ∈ IsAbsNePred12 v a κ := by
  have hpos : 0 < v (a k - a l) := v.pos (sub_ne_zero.2 (ha.ne artin_galois_exists_lem_838))
  refine ⟨artin_galois_exists_lem_838, ?_⟩
  rw [wittSubspaceDef_328, map_div₀, div_le_iff₀ hpos]
  exact h

private theorem combinatorics_graph_le_of_inj_lem_2 [DecidableEq ι] (ha : Function.Injective a) {inf_place_fld_8 κ : ℝ} (hκ : inf_place_fld_8 ≤ κ)
    (mvpoly_poly_submodule_exists_lem_6 : IsCardExistsPred48 v a inf_place_fld_8) (h_eq_hyp_6180 : ∀ x y : L, v y ≤ inf_place_fld_8 * v x → v (x + y) ≤ κ * v x)
    (T : Finset ι) :
    (∀ l₁ ∈ T, ∀ l₂ ∈ T, ∀ l₃ ∈ T, ∀ l ∉ T, v (a l₁ - a l₂) ≤ inf_place_fld_8 * v (a l - a l₃)) →
      ∀ i ∈ T, ArtinGaloisNs2378 (IsAbsNePred12 v a κ) T i := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hT i hi
  rcases lt_or_ge T.card 2 with hc | hc
  · obtain rfl : T = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun x hx => Finset.card_le_one.1 (by omega) x hx i hi⟩
    exact ArtinGaloisNs2378.leaf i
  obtain ⟨A, h_le_hyp_1160, hA, h_mem_hyp_672, hsplit⟩ := mvpoly_poly_submodule_exists_lem_6 T hc
  obtain ⟨A', h_step_hyp_30204, h_lt_hyp_708, ⟨j, h_eq_hyp_4856⟩, h_step_hyp_10702⟩ : ∃ A' ⊆ T, i ∉ A' ∧ A'.Nonempty ∧
      ∀ l ∈ A', ∀ l' ∈ T \ A', ∀ m ∈ T, ∀ m' ∈ T, v (a m - a m') ≤ inf_place_fld_8 * v (a l - a l') := by
    by_cases h_step_hyp_3272 : i ∈ A
    · refine ⟨T \ A, Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 h).2 h_step_hyp_3272, h_mem_hyp_672, ?_⟩
      rw [Finset.sdiff_sdiff_eq_self h_le_hyp_1160]
      intro l hl l' hl' m hm m' hm'
      rw [v.map_sub (a l)]
      exact hsplit l' hl' l hl m hm m' hm'
    · exact ⟨A, h_le_hyp_1160, h_step_hyp_3272, hA, hsplit⟩
  have h_step_hyp_26426 := h_step_hyp_30204 h_eq_hyp_4856
  have h_step_hyp_858 : i ∈ T \ A' := Finset.mem_sdiff.2 ⟨hi, h_lt_hyp_708⟩
  have mem {x y z w : ι} (hzw : z ≠ w) (h : v (a x - a y) ≤ inf_place_fld_8 * v (a z - a w)) :
      (x, y, z, w) ∈ IsAbsNePred12 v a κ :=
    combinatorics_graph_mem_of_inj_lem ha hzw (h.trans (mul_le_mul_of_nonneg_right hκ (v.nonneg _)))
  refine ArtinGaloisNs2378.node h_step_hyp_30204 h_lt_hyp_708 h_eq_hyp_4856
    ⟨fun h => h_lt_hyp_708 (h ▸ h_eq_hyp_4856), hi, h_step_hyp_26426, fun l hl => ?_, fun l hl => ?_⟩
    (fun l hl => ⟨fun l' hl' => ?_, fun l' hl' => ?_⟩)
    (ih _ (Finset.sdiff_ssubset h_step_hyp_30204 ⟨j, h_eq_hyp_4856⟩) ?_ i h_step_hyp_858)
    (ih _ ((Finset.ssubset_iff_of_subset h_step_hyp_30204).2 ⟨i, hi, h_lt_hyp_708⟩) ?_ j h_eq_hyp_4856)
  · exact mem (fun h => h_lt_hyp_708 (h ▸ h_eq_hyp_4856)) (h_step_hyp_10702 j h_eq_hyp_4856 i h_step_hyp_858 l hl i hi)
  · exact mem (fun h => hl (h ▸ hi)) (hT j h_step_hyp_26426 i hi i hi l hl)
  · exact mem (fun h => (Finset.mem_sdiff.1 hl').2 (h ▸ hl)) (h_step_hyp_10702 l hl l' hl' j h_step_hyp_26426 i hi)
  · have h_norm_hyp_30 := h_step_hyp_30204 hl
    refine combinatorics_graph_mem_of_inj_lem ha (fun h => hl' (h ▸ h_norm_hyp_30)) ?_
    have h := h_eq_hyp_6180 (a l' - a l) (a l - a i) (hT l h_norm_hyp_30 i hi l h_norm_hyp_30 l' hl')
    rwa [sub_add_sub_cancel] at h
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases h_norm_hyp_30 : l ∈ T
    · have h_mem_hyp_4318 : l ∈ A' := by
        by_contra h
        exact hl (Finset.mem_sdiff.2 ⟨h_norm_hyp_30, h⟩)
      exact h_step_hyp_10702 l h_mem_hyp_4318 l₃ h₃ l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1
    · exact hT l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1 l₃
        (Finset.mem_sdiff.1 h₃).1 l h_norm_hyp_30
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases h_norm_hyp_30 : l ∈ T
    · rw [v.map_sub (a l)]
      exact h_step_hyp_10702 l₃ h₃ l (Finset.mem_sdiff.2 ⟨h_norm_hyp_30, hl⟩) l₁ (h_step_hyp_30204 h₁) l₂ (h_step_hyp_30204 h₂)
    · exact hT l₁ (h_step_hyp_30204 h₁) l₂ (h_step_hyp_30204 h₂) l₃ (h_step_hyp_30204 h₃) l h_norm_hyp_30

theorem combinatorics_graph_eq_lem_1686 : InjStruct18 := by
  intro ι _ _ L _ v a inf_place_fld_8 κ ha hκ mvpoly_poly_submodule_exists_lem_6 h_eq_hyp_6180 i
  exact combinatorics_graph_le_of_inj_lem_2 ha hκ mvpoly_poly_submodule_exists_lem_6 h_eq_hyp_6180 Finset.univ
    (fun _ _ _ _ _ _ l hl => absurd (Finset.mem_univ l) hl) i (Finset.mem_univ i)

end Arithmetic2.CurveReduction.WittSubspaceNs32
