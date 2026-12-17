import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_1054 : auxDef_6191 := by
  intro T hV aux_sym_5952 L _ S γ n hB hn
  have hC := T.aux_sym_6199.aux_sym_5632
  obtain ⟨hd, -, hgen, h_step_54295, h_step_20114, h_step_6366, -⟩ := T.aux_sym_6199.model.skel L S
  have sec := fun (y : ∀ i, S.K i) => h_step_6366 n 0 y (fun _ _ => rfl)
  have h_step_14132 : ∀ β ∈ S.aux_sym_1207, ∃ y ∈ S.aux_sym_4509 n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    have h_step_29713 : β ∈ S.aux_decl_114 := (Finset.mem_filter.mp hβ).1
    obtain ⟨h2, -⟩ := (h_step_20114 hB β h_step_29713).2 hβ
    obtain ⟨-, aux_sym_8036, -⟩ := h_step_54295 β h_step_29713 h2
    obtain ⟨y, hy, aux_sym_6589⟩ := hV L S {β} n (fun _ => 1) hB (by simpa using hβ)
      (by simpa using aux_sym_8036) (by omega)
    exact ⟨y, hy, by rw [aux_sym_6589 β (Finset.mem_singleton_self β)]; exact one_ne_zero⟩
  have h_step_8537 : ∀ β ∈ S.aux_decl_114, ∃ y ∈ S.aux_sym_4509 n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    by_cases hpos : 0 < S.d β.1
    · exact h_step_14132 β (Finset.mem_filter.mpr ⟨hβ, hpos⟩)
    · have h0 : S.d β.1 = 0 := le_antisymm (not_lt.mp hpos) (hB.1 β.1).1
      have aux_sym_9255 : S.aux_sym_2786 β ∈ S.aux_sym_1207 :=
        Finset.mem_filter.mpr ⟨S.aux_sym_1375.mpr hβ, (hB.2 β hβ).mp h0⟩
      obtain ⟨y, hy, aux_sym_6589⟩ := h_step_14132 _ aux_sym_9255
      refine ⟨y, hy, ?_⟩
      rw [((sec y).mp hy).2 β hβ]
      exact mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) aux_sym_6589
  obtain ⟨j, Q⟩ := γ
  by_cases hγ : (⟨j, Q⟩ : S.aux_sym_10325) ∈ S.aux_decl_114
  · exact h_step_8537 _ hγ
  by_cases hpos : 0 < S.d j
  · exact (aux_sym_5952 L S ⟨j, Q⟩ n hpos).1 hn hγ
  have h0 : S.d j = 0 := le_antisymm (not_lt.mp hpos) (hB.1 j).1
  have hg : aux_sym_2928 L (S.K j) = 0 := (hB.1 j).2 h0
  have aux_sym_1515 : 0 < S.val j := by
    have := hd j
    rw [h0, hg] at this
    omega
  obtain ⟨⟨i, P⟩, hP⟩ := Finset.card_pos.mp aux_sym_1515
  obtain ⟨h_step_43576, rfl⟩ := Finset.mem_filter.mp hP
  obtain ⟨y, hy, aux_sym_6589⟩ := h_step_8537 _ h_step_43576
  refine ⟨y, hy, ?_⟩
  have hy0 : y i ≠ 0 := by
    intro h
    apply aux_sym_6589
    change P.val (y i * S.gen ⟨i, P⟩ ^ n) = 0
    rw [h, zero_mul]
    exact (P.aux_iff_lem_8 hC (P.aux_sym_10205 0)).mpr (P.aux_sym_10205 1)
  have hR := (hC.aux_sym_3971 L (S.K i) _ (y i)).mp (((sec y).mp hy).1 i)
  set D : AuxNs84 L (S.K i) := aux_decl_448 L (y i) + (n • (S.X i).K + n • S.aux_sym_5043 i) with hD
  have h_step_42762 : ∀ R : aux_sym_9762 L (S.K i), D R = R.aux_sym_61 (y i) + (n * (S.X i).K R + n * S.aux_sym_5043 i R) := by
    intro R
    simp [hD, aux_sym_171 hC.fld_2726 hy0]
  have h_step_46850 : ∀ R : aux_sym_9762 L (S.K i), 0 ≤ D R := by
    intro R
    have := (R.aux_iff_lem_967 hy0).mp (hR R)
    simp at this
    rw [h_step_42762]
    linarith
  have h_step_44953 : D.aux_sym_377 = 0 := by
    rw [hD, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, AuxNs84.aux_lem_9692,
      hC.fld_2902 L (S.K i) (y i) hy0]
    have : S.d i = ((S.X i).K + S.aux_sym_5043 i).aux_sym_377 := rfl
    rw [AuxNs84.aux_lem_25787] at this
    rw [← mul_add, ← this, h0]
    ring
  have h_step_36950 : D Q = 0 := by
    by_cases hQ : Q ∈ D.support
    · unfold AuxNs84.aux_sym_377 Finsupp.sum at h_step_44953
      exact (Finset.sum_eq_zero_iff_of_nonneg fun R _ => h_step_46850 R).mp h_step_44953 Q hQ
    · exact Finsupp.notMem_support_iff.mp hQ
  obtain ⟨hg0, h_step_46016⟩ := hgen ⟨i, Q⟩
  have h_step_1915 : y i * S.gen ⟨i, Q⟩ ^ n ≠ 0 := mul_ne_zero hy0 (zpow_ne_zero _ hg0)
  have h_step_26621 : Q.aux_sym_61 (y i * S.gen ⟨i, Q⟩ ^ n) = 0 := by
    rw [hC.aux_sym_7194 L (S.K i) Q _ _ hy0 (zpow_ne_zero _ hg0), Q.aux_eq_lem_11419 hC.aux_sym_7194 hg0]
    change Q.aux_sym_61 (y i) + n * Q.aux_sym_61 (S.gen ⟨i, Q⟩) = 0
    rw [h_step_46016]
    rw [h_step_42762] at h_step_36950
    change Q.aux_sym_61 (y i) + n * ((S.X i).K Q + S.aux_sym_5043 i Q) = 0
    linarith
  exact (Q.aux_iff_lem_31 hC h_step_1915 ((Q.aux_iff_lem_967 h_step_1915).mpr h_step_26621.ge)).mpr h_step_26621

end aux_sym_5167.AuxNs6225.Loc
