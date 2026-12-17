import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open scoped Classical NNReal

theorem aux_lem_26540 : auxDef_10226 := by
  intro AuxStruct114 K L Ω F _ _ _ _ _ _ t ht X b S M hP s G E hs hG
  have cl := AuxStruct114.aux_sym_5632
  have hM := K.fill L Ω F t ht X b S M hP
  choose pt aux_sym_2202 using hM.aux_sym_6565
  have v1 : ∀ β ∈ S.aux_decl_114, M.v β.1 ((s β.1)⁻¹ • G β) = 1 := fun β hβ => by
    rw [hM.toAuxStruct159.aux_eq_lem_1998, (hG β hβ).2.1, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
  have aux_sym_4746 : ∀ β ∈ S.aux_decl_114, G β ≠ 0 := fun β hβ h => by simpa [h] using v1 β hβ
  obtain ⟨D, hD⟩ : ∃ D : AuxNs84 Ω F, ∀ x, D x = if M.sp x ∈ S.aux_decl_114 then x.aux_sym_61 (G (M.sp x)) else
      if x = pt (M.sp x) then E (M.sp x).1 (M.sp x).2 else 0 := by
    refine ⟨_, AuxNs84.aux_eq_lem_7444 _ (((S.aux_decl_114.finite_toSet.biUnion fun β hβ => cl.fld_2726 Ω F _ (aux_sym_4746 β hβ)).union
      ((Finset.univ.sigma fun i => (E i).support).finite_toSet.image pt)).subset fun x hx => ?_)⟩
    rw [Function.mem_support] at hx
    split_ifs at hx with c1 c2
    exacts [Or.inl (Set.mem_biUnion (Finset.mem_coe.2 c1) hx), Or.inr ⟨M.sp x, by simpa using hx, c2.symm⟩,
      (hx rfl).elim]
  have aux_sym_6153 : ∀ β ∈ S.aux_decl_114, ∀ x, M.Over x β → D x = x.aux_sym_61 (G β) := fun β hβ x hx => by
    rcases hx with h | h <;> rw [hD, h]
    exacts [if_pos hβ, by rw [if_pos (S.aux_sym_1375.2 hβ), (hG β hβ).1]]
  have aux_sym_4101 : ∀ β ∉ S.aux_decl_114, M.aux_sym_347 β D = E β.1 β.2 := fun β hβ => by
    have aux_sym_7136 : ∀ x, M.Over x β → M.sp x = β := fun x h => h.elim id fun h => h.trans (S.aux_iff_lem_272.1 hβ)
    have := M.sum_eq_lem_873 D β
    rw [if_neg hβ, add_zero, finsum_eq_single (fun x => ∑ᶠ _ : M.Over x β, D x) (pt β) fun x hx =>
      finsum_eq_if.trans (ite_eq_right_iff.2 fun h => by rw [hD, aux_sym_7136 x h, if_neg hβ, if_neg hx]),
      finsum_eq_if, if_pos (aux_sym_2202 β), hD, aux_sym_7136 _ (aux_sym_2202 β), if_neg hβ,
      if_pos rfl] at this
    exact this.symm
  refine ⟨D, ?_, aux_sym_6153, fun x h h' => by rw [hD, if_neg h, h', ite_self], fun a ha aux_sym_6589 => ?_⟩
  · have sub : S.aux_decl_114 ⊆ S.aux_decl_114 ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support) :=
      Finset.subset_union_left
    rw [M.sum_eq_of_finset_lem_56 D _ fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hx)), S.sum_eq_of_finset_lem_35 E
      (S.aux_decl_114 ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)) fun i P h => by simp [h],
      ← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub,
      Finset.sum_congr rfl fun β h => aux_sym_4101 β (Finset.mem_sdiff.1 h).2, add_right_inj]
    have : ∑ β ∈ S.aux_decl_114, (M.aux_sym_347 β D + M.aux_sym_347 (S.aux_sym_2786 β) D) = ∑ β ∈ S.aux_decl_114, (E β.1 β.2 + E (S.aux_sym_2786 β).1 (S.aux_sym_2786 β).2) :=
      Finset.sum_congr rfl fun β hβ => by
        have hβ' := S.aux_sym_1375.2 hβ
        have e1 := M.sum_eq_lem_873 D β
        have e2 := hM.slope β (G β) _ _ (v1 β hβ) ((hG β hβ).1 ▸ v1 _ hβ')
        rw [if_pos hβ] at e1 e2
        rw [← e1, finsum_congr fun x => finsum_congr (aux_sym_6153 β hβ x), e2, ← (hG β hβ).2.2, ← (hG _ hβ').2.2, AuxStruct121.aux_sym_2528,
          AuxStruct121.aux_sym_2528, (hG β hβ).1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, S.sum_eq_lem_145 fun β => M.aux_sym_347 β D,
      S.sum_eq_lem_145 fun β => E β.1 β.2] at this
    omega
  · rw [cl.aux_sym_3971] at ha
    have red : ∀ β ∈ S.aux_decl_114, M.v β.1 (a * G β) ≤ 1 ∧
        M.red β.1 (a * G β) = M.red β.1 (s β.1 • a) * M.aux_sym_2528 s G β := fun β hβ => by
      rw [show a * G β = (s β.1 • a) * ((s β.1)⁻¹ • G β) by rw [smul_mul_smul_comm, mul_inv_cancel₀ (hs _), one_smul]]
      exact ⟨hM.toAuxStruct159.aux_le_lem_6363 (aux_sym_6589 _) (v1 β hβ).le, hM.aux_sym_6601 _ _ _ (aux_sym_6589 _) (v1 β hβ).le⟩
    have mem : ∀ β ∈ S.aux_decl_114, a * G β ∈ M.AuxStruct4 β := fun β hβ =>
      ⟨fun x hx => by simpa using x.aux_sym_1014 cl.aux_sym_7194 (ha x) (Or.inr (aux_sym_6153 β hβ x hx).le), (red β hβ).1,
        (hG β hβ).1 ▸ (red _ (S.aux_sym_1375.2 hβ)).1⟩
    refine ⟨fun i => (cl.aux_sym_3971 _ _ _ _).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
    · by_cases hβ : (⟨i, P⟩ : S.aux_sym_10325) ∈ S.aux_decl_114
      · have aux_sym_3389 : M.aux_sym_2528 s G ⟨i, P⟩ ≠ 0 := (hM.toAuxStruct159.aux_iff_lem_2068 (v1 _ hβ).le).1 (v1 _ hβ)
        have := (hM.value _ _ (mem _ hβ)).1
        rw [(red _ hβ).2, aux_sym_9762.aux_iff_lem_967 _ (mul_ne_zero h0 aux_sym_3389), cl.aux_sym_7194 _ _ _ _ _ h0 aux_sym_3389, (hG _ hβ).2.2] at this
        exact neg_le_iff_add_nonneg.2 this
      · have u1 := (hM.toAuxStruct159.aux_iff_lem_2068 (aux_sym_6589 i)).2 h0
        have a0 : a ≠ 0 := fun h => by simp [h] at u1
        have e1 := hM.slope ⟨i, P⟩ a _ (s i) u1 (by rwa [S.aux_iff_lem_272.1 hβ])
        have e2 := M.sum_eq_lem_873 (aux_decl_448 Ω a) ⟨i, P⟩
        simp only [if_neg hβ, add_zero, aux_sym_171 cl.fld_2726 a0] at e1 e2
        have aux_sym_7858 : M.aux_sym_347 ⟨i, P⟩ (aux_decl_448 Ω a + D) = M.aux_sym_347 ⟨i, P⟩ (aux_decl_448 Ω a) + M.aux_sym_347 ⟨i, P⟩ D :=
          Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
        rw [neg_le_iff_add_nonneg, ← e1, e2, ← aux_sym_4101 _ hβ, ← aux_sym_7858]
        refine Finset.sum_nonneg fun x _ => ?_
        have := (x.aux_iff_lem_967 a0).1 (ha x)
        simp only [Finsupp.add_apply, aux_sym_171 cl.fld_2726 a0]
        split_ifs <;> omega
    · rw [one_mul, ← (red β hβ).2, ← (red _ (S.aux_sym_1375.2 hβ)).2, (hG β hβ).1]
      exact hM.eq_of_valuation_alg_hom_lem_11 b.2.1 (mem β hβ)

end aux_sym_5167.AuxNs6291.AuxNs6143
