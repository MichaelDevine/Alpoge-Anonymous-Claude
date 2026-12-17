import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule10
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs395

open Module IntermediateField
open scoped Classical

theorem aux_lem_5977 : auxDef_8409 := by
  intro aux_sym_6199 k F E _ _ _ _ _ _ _ j t ht
  have hC := aux_sym_6199.aux_sym_5632
  letI : Algebra F E := (j : F →+* E).toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (j.commutes c).symm)
  have aux_sym_7634 : FiniteDimensional F E := by
    let L : IntermediateField k E := j.fieldRange
    have hL : L ≠ ⊥ := by
      intro hbot
      obtain ⟨x1, hx1, -⟩ := AuxNs699.aux_sym_1031 (k := k) (F := F)
      have hm : j x1 ∈ L := ⟨x1, rfl⟩
      rw [hbot] at hm
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hm
      have h1 : j x1 = j (algebraMap k F c) := by rw [j.commutes, hc]
      have h2 : x1 = algebraMap k F c := (RingHom.injective (j : F →+* E)) h1
      exact hx1 (h2 ▸ isAlgebraic_algebraMap c)
    obtain ⟨-, hfin⟩ := hC.fld_1821 k E L hL
    let e : F ≃ₐ[k] L := AlgEquiv.ofInjectiveField j
    letI : Algebra F L := ((e : F ≃+* L) : F →+* L).toAlgebra
    have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq (fun f => rfl)
    have : Module.Finite F L := Module.Finite.of_surjective (Algebra.linearMap F L) e.surjective
    exact Module.Finite.trans L E
  have hM := hC.aux_sym_7194
  have hA := hC.aux_sym_3120
  have hK0 := hC.fld_124
  have aux_sym_5944 := hC.fld_2726
  have hV := hC.aux_sym_7926
  have aux_sym_9449 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have h_step_50232 : ∀ c : k, t ≠ algebraMap k E c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  have := hC.fld_2430 k F
  obtain ⟨P0, hP0⟩ := Infinite.exists_notMem_finset
    (((aux_sym_5944 k E t aux_sym_9449).toFinset).image (fun Q : aux_sym_9762 k E => Q.aux_sym_277 F))
  have hreg : ∀ Q : aux_sym_9762 k E, Q.aux_sym_277 F = P0 → Q.aux_decl_218 0 t := by
    intro Q hQ
    have h1 : Q.aux_sym_61 t = 0 := by
      by_contra h2
      exact hP0 (Finset.mem_image.2 ⟨Q, (Set.Finite.mem_toFinset _).2 h2, hQ⟩)
    exact Or.inr h1.symm.le
  obtain ⟨S0, hS0, hsum⟩ := hC.fld_2777 k F E P0
  have aux_sym_8036 : ∑ Q ∈ S0, Q.aux_sym_5212 F ≠ 0 := by rw [hsum]; exact Module.finrank_pos.ne'
  obtain ⟨aux_sym_9284, h_step_17208⟩ := Finset.nonempty_of_sum_ne_zero aux_sym_8036
  have h_step_51494 : aux_sym_9284.aux_sym_277 F = P0 := (hS0 aux_sym_9284).2 h_step_17208
  set c := aux_sym_9284.val t with h_step_47321
  set t' := t - algebraMap k E c with h_step_30283
  have h_step_42759 : t' ≠ 0 := fun h => h_step_50232 c (sub_eq_zero.1 h)
  have h_step_55616 : ∀ c' : k, t' ≠ algebraMap k E c' := by
    intro c' h
    apply h_step_50232 (c' + c)
    rw [map_add, ← h, sub_add_cancel]
  have h_step_11378 : ∀ Q : aux_sym_9762 k E, Q.aux_sym_277 F = P0 → Q.aux_decl_218 0 t' :=
    fun Q hQ => Q.aux_sym_3675 hM hA (hreg Q hQ) (Q.aux_sym_1816 hK0 c)
  have h_step_1055 : aux_sym_9284.aux_decl_218 1 t' := aux_sym_9284.aux_sym_1310 hV (hreg aux_sym_9284 h_step_51494)
  set x := Algebra.norm F t' with h_step_5469
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.2 h_step_42759
  choose S hS h_step_26621 using fun P : aux_sym_9762 k F => hC.fld_606 k F E P t' h_step_42759
  have hpos : 1 ≤ P0.aux_sym_61 x := by
    rw [h_step_26621 P0]
    have hnn : ∀ Q ∈ S P0, 0 ≤ Q.aux_sym_61 t' :=
      fun Q hQ => (Q.aux_iff_lem_967 h_step_42759).1 (h_step_11378 Q ((hS P0 Q).2 hQ))
    have h_step_12676 : aux_sym_9284 ∈ S P0 := (hS P0 aux_sym_9284).1 h_step_51494
    calc (1 : ℤ) ≤ aux_sym_9284.aux_sym_61 t' := (aux_sym_9284.aux_iff_lem_967 h_step_42759).1 h_step_1055
      _ ≤ ∑ Q ∈ S P0, Q.aux_sym_61 t' := Finset.single_le_sum hnn h_step_12676
  have h_step_1724 : ∀ c' : k, x ≠ algebraMap k F c' := by
    intro c' h
    by_cases hc' : c' = 0
    · exact hx0 (by rw [h, hc', map_zero])
    · have h1 := hK0 k F P0 c' hc'
      rw [← h] at h1
      omega
  obtain ⟨D, hD⟩ := hC.aux_sym_4124 k F x h_step_1724
  refine ⟨⟨x, D, hD⟩, ?_⟩
  show finrank k⟮x⟯ F ≤ finrank k⟮t⟯ E
  obtain ⟨-, hpx⟩ := hC.aux_sym_5160 k F x h_step_1724
  obtain ⟨-, aux_sym_2202⟩ := hC.aux_sym_5160 k E t' h_step_55616
  have hadj : (k⟮t'⟯ : IntermediateField k E) = k⟮t⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ c)
    · rw [adjoin_simple_le_iff]
      have h1 := add_mem (mem_adjoin_simple_self k t') (IntermediateField.algebraMap_mem k⟮t'⟯ c)
      rwa [h_step_30283, sub_add_cancel] at h1
  have key : (aux_decl_448 k x).aux_sym_5160 ≤ (aux_decl_448 k t').aux_sym_5160 := by
    simp only [AuxNs84.aux_sym_5160, Finsupp.sum]
    have aux_sym_6716 : ∑ P ∈ (aux_decl_448 k x).support, max 0 (-(aux_decl_448 k x P)) ≤
        ∑ P ∈ (aux_decl_448 k x).support, ∑ Q ∈ S P, max 0 (-Q.aux_sym_61 t') := by
      apply Finset.sum_le_sum
      intro P _
      rw [aux_sym_171 aux_sym_5944 hx0 P, h_step_26621 P]
      apply max_le
      · exact Finset.sum_nonneg (fun Q _ => le_max_left _ _)
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun Q _ => le_max_right _ _)
    have hdisj : ((aux_decl_448 k x).support : Set (aux_sym_9762 k F)).PairwiseDisjoint S := by
      intro P _ P' _ aux_sym_8036
      rw [Function.onFun, Finset.disjoint_left]
      intro Q hQ hQ'
      exact aux_sym_8036 (((hS P Q).2 hQ).symm.trans ((hS P' Q).2 hQ'))
    rw [← Finset.sum_biUnion hdisj] at aux_sym_6716
    refine aux_sym_6716.trans ?_
    have h_step_5932 := Finset.sum_filter_of_ne (s := (aux_decl_448 k x).support.biUnion S)
      (f := fun Q => max 0 (-Q.aux_sym_61 t')) (p := fun Q => Q ∈ (aux_decl_448 k t').support) (by
        intro Q _ hQ
        rw [Finsupp.mem_support_iff, aux_sym_171 aux_sym_5944 h_step_42759 Q]
        intro h0
        rw [h0] at hQ
        simp at hQ)
    rw [← h_step_5932]
    calc _ ≤ ∑ Q ∈ (aux_decl_448 k t').support, max 0 (-Q.aux_sym_61 t') :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => (Finset.mem_filter.1 hQ).2)
            (fun Q _ _ => le_max_left _ _)
      _ = ∑ Q ∈ (aux_decl_448 k t').support, max 0 (-(aux_decl_448 k t' Q)) :=
          Finset.sum_congr rfl (fun Q _ => by rw [aux_sym_171 aux_sym_5944 h_step_42759 Q])
  rw [← hadj]
  have h := key
  rw [hpx, aux_sym_2202] at h
  exact_mod_cast h

end aux_sym_5167.AuxNs6291.AuxNs395
