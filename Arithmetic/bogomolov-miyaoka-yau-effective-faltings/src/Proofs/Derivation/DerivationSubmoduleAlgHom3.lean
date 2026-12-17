import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Derivation.DerivationSubmoduleAlgHom4

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module
open scoped Classical

theorem aux_lem_7362 : auxDef_4377 := by
  intro hL k F _ _ _ _ U E E₀ hU hdim
  have : IsAlgClosed k := AuxNs699.fld_78 (k := k) (F := F)
  have hbot : ¬ U ≤ ⊥ := by
    intro h
    rw [le_bot_iff] at h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨s', h_step_16330, h_step_44136, h_step_3073⟩ := DerivationSubmoduleNs4.aux_lem_9777 hL hU E.support ⊥ hbot
  rw [Submodule.mem_bot] at h_step_44136
  have hTfin : {P : aux_sym_9762 k F | P.aux_sym_61 s' ≠ -E P}.Finite := by
    apply ((hL.fld_2726 k F s' h_step_44136).union E.support.finite_toSet).subset
    intro P hP
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h hP
    exact hP (by rw [h.1, h.2, neg_zero])
  have h_step_26873 : ¬ U ≤ Submodule.span k {s'} := by
    intro h
    have h1 := Submodule.finrank_mono h
    rw [finrank_span_singleton h_step_44136] at h1
    omega
  obtain ⟨s₀, h_step_3516, hs₀s, h_step_11893⟩ := DerivationSubmoduleNs4.aux_lem_9777 hL hU hTfin.toFinset _ h_step_26873
  have h_step_36843 : s₀ ≠ 0 := fun h => hs₀s (h ▸ Submodule.zero_mem _)
  obtain ⟨f, hf⟩ : ∃ f, f = s₀ / s' := ⟨_, rfl⟩
  have hnc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    apply hs₀s
    have h_step_38263 : s₀ = c • s' := by rw [Algebra.smul_def, ← hc, hf, div_mul_cancel₀ _ h_step_44136]
    rw [h_step_38263]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self s')
  obtain ⟨D, hD⟩ := hL.aux_sym_4124 k F f hnc
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Frame k F, Φ.D = D := ⟨⟨f, D, hD⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := k)).exists_notMem_finset
    ((E.support ∪ E₀.support ∪ Φ.K.support).image fun P => P.val f)
  obtain ⟨s, hs⟩ : ∃ s, s = s₀ - c • s' := ⟨_, rfl⟩
  have h_step_20893 : f - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hss : s = s' * (f - algebraMap k F c) := by
    rw [hs, hf, Algebra.smul_def]
    field_simp
  have hs0 : s ≠ 0 := by
    rw [hss]
    exact mul_ne_zero h_step_44136 h_step_20893
  have aux_sym_2202 : ∀ P : aux_sym_9762 k F, P.aux_sym_61 s + E P = 0 ∨
      (P.aux_sym_61 s + E P = 1 ∧ E P = 0 ∧ E₀ P = 0 ∧ P.aux_sym_61 s' = 0) := by
    intro P
    have h_step_40500 : P.aux_decl_218 (-E P) s' := (hL.aux_sym_3971 k F E s').1 (hU.1 h_step_16330) P
    have h_step_2970 : P.aux_decl_218 (-E P) s₀ := (hL.aux_sym_3971 k F E s₀).1 (hU.1 h_step_3516) P
    by_cases hT : P.aux_sym_61 s' = -E P
    · have hinv : P.aux_decl_218 (E P) s'⁻¹ :=
        Or.inr (by rw [P.aux_eq_lem_15486 hL.aux_sym_7194 h_step_44136, hT, neg_neg])
      have hfge : P.aux_decl_218 0 f := by
        have h := P.aux_sym_1014 hL.aux_sym_7194 h_step_2970 hinv
        rw [hf, div_eq_mul_inv]
        simpa using h
      have h_step_27976 : P.aux_sym_61 s = -E P + P.aux_sym_61 (f - algebraMap k F c) := by
        rw [hss, hL.aux_sym_7194 k F P _ _ h_step_44136 h_step_20893, hT]
      by_cases h_step_8070 : P.val f = c
      · right
        have hnot : P ∉ E.support ∪ E₀.support ∪ Φ.K.support :=
          fun hm => hc (Finset.mem_image.mpr ⟨P, hm, h_step_8070⟩)
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        obtain ⟨⟨hE, h_step_35869⟩, hK⟩ := hnot
        have h1 : 1 ≤ P.aux_sym_61 (f - algebraMap k F c) := by
          rcases P.aux_sym_1310 hL.aux_sym_7926 hfge with h | h
          · rw [h_step_8070] at h
            exact absurd h h_step_20893
          · rwa [h_step_8070] at h
        have hD1 : Φ.D (f - algebraMap k F c) = 1 := by
          rw [hΦ, map_sub, hD, Derivation.map_algebraMap, sub_zero]
        have h2 := DerivationSubmoduleNs4.aux_eq_lem_8775 hL Φ P h_step_20893 hD1 h1 hK
        exact ⟨by omega, hE, h_step_35869, by omega⟩
      · left
        have hsplit : f - algebraMap k F c =
            algebraMap k F (P.val f - c) + (f - algebraMap k F (P.val f)) := by
          rw [map_sub]
          ring
        have h_step_4310 : P.val f - c ≠ 0 := sub_ne_zero.mpr h_step_8070
        have h2 := (DerivationSubmoduleNs4.aux_ne_zero_lem_689 hL P (n := 0) ((map_ne_zero _).mpr h_step_4310)
          (hL.fld_124 k F P _ h_step_4310) (by simpa using P.aux_sym_1310 hL.aux_sym_7926 hfge)).2
        rw [← hsplit] at h2
        omega
    · left
      have hP : P ∈ hTfin.toFinset := by simpa using hT
      have h0 := h_step_11893 P hP
      have h' : P.aux_decl_218 (-E P + 1) s' := by
        rcases h_step_40500 with h | h
        · exact absurd h h_step_44136
        · exact Or.inr (by omega)
      have hgt : P.aux_decl_218 (-E P + 1) (-(c • s')) := by
        apply P.aux_sym_7075 hL.aux_sym_7194
        rw [Algebra.smul_def]
        simpa using P.aux_sym_1014 hL.aux_sym_7194 (P.aux_sym_1816 hL.fld_124 c) h'
      have h2 := (DerivationSubmoduleNs4.aux_ne_zero_lem_689 hL P h_step_36843 h0 hgt).2
      rw [hs, sub_eq_add_neg, h2]
      omega
  have aux_sym_2075 : ∀ P, aux_decl_448 k s P = P.aux_sym_61 s := aux_sym_171 hL.fld_2726 hs0
  refine ⟨s, ?_, s', h_step_16330, (aux_decl_448 k s + E).support, hs0, h_step_44136, ?_, ?_⟩
  · rw [hs]
    exact U.sub_mem h_step_3516 (U.smul_mem c h_step_16330)
  · have aux_sym_8921 : (aux_decl_448 k s + E).aux_sym_377 = E.aux_sym_377 := by
      rw [AuxNs84.aux_lem_25787, hL.fld_2902 k F s hs0, zero_add]
    rw [← aux_sym_8921, AuxNs84.aux_sym_377, Finsupp.sum, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, aux_sym_2075] at hP
    simp only [Pi.add_apply, aux_sym_2075]
    rcases aux_sym_2202 P with h | h
    · exact absurd h hP
    · exact h.1.symm
  · intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, aux_sym_2075] at hP
    rcases aux_sym_2202 P with h | h
    · exact absurd h hP
    · exact ⟨h.2.2.1, by omega, h.2.2.2⟩

end aux_sym_5167.AuxNs6291.Pair
