import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_lem_257 : auxDef_5283 := by
  intro G hS hG h_step_23409 hO L Ω F _ _ _ _ _ _ t hB X b S M hM
  have cl := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
  have hz : ∀ i, X.D (M.z i) ^ (-1 : ℤ) ≠ 0 := fun i => zpow_ne_zero _ (h1 _ _ (h2 S _ hV i).1).1
  choose c _ hc using fun i => hV.aux_lem_4866 (h2 S _ hV i).2.1 (hz i)
  have h0 : ∀ i, M.red i (c i • X.D (M.z i) ^ (-1 : ℤ)) ≠ 0 := fun i => (hV.aux_iff_lem_2068 (hc i).le).1 (hc i)
  let E : ∀ i, AuxNs84 L (S.K i) := fun i => aux_decl_448 L (M.red i (c i • X.D (M.z i) ^ (-1 : ℤ))) + ((S.X i).K + S.aux_sym_5043 i)
  have key : ∀ β : S.aux_sym_10325, M.v β.1 (c β.1 • M.gen X β) = 1 ∧ β.2.aux_sym_61 (M.red β.1 (c β.1 • M.gen X β)) = E β.1 β.2 := by
    intro β
    obtain ⟨-, g1, -, g2⟩ := h_step_23409 L Ω F t hB X b S M hM β
    obtain ⟨aux_sym_8244, aux_sym_10718⟩ := (hS L S).2.2.1 β
    have e : c β.1 • M.gen X β = c β.1 • X.D (M.z β.1) ^ (-1 : ℤ) * (M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ)) := by
      rw [smul_mul_assoc, mul_div_cancel₀ _ (hz _)]
    have aux_sym_1654 : M.aux_sym_8801 X (-1) (M.gen X β) β.1 ≠ 0 := (hV.aux_iff_lem_2068 g1.le).1 g1
    rw [β.2.aux_eq_lem_10546 cl.aux_sym_7194 aux_sym_1654 aux_sym_8244, sub_eq_zero] at g2
    refine ⟨by rw [e, map_mul, hc, one_mul]; exact g1, ?_⟩
    rw [e, hV.aux_sym_6601 _ _ _ (hc _).le g1.le, Finsupp.add_apply, Finsupp.add_apply, aux_sym_171 cl.fld_2726 (h0 _),
      ← aux_sym_10718, ← g2]
    exact cl.aux_sym_7194 _ _ _ _ _ (h0 _) aux_sym_1654
  let φ : S.aux_sym_10325 → ℤ := fun β => M.aux_sym_347 β X.K - E β.1 β.2
  have up : ∀ β, ∑ᶠ (x) (_ : M.Over x β), x.aux_sym_61 (M.gen X β) =
      M.aux_sym_347 β X.K + if β ∈ S.aux_decl_114 then M.aux_sym_347 (S.aux_sym_2786 β) X.K else 0 := fun β => by
    rw [← M.sum_eq_lem_873]
    exact finsum_congr fun x => finsum_congr fun hx => (h_step_23409 L Ω F t hB X b S M hM β).1 x hx
  have smooth : ∀ β ∉ S.aux_decl_114, φ β = 0 := fun β hβ => by
    have := hM.slope β _ _ (c β.1) (key β).1 (by rw [S.aux_iff_lem_272.1 hβ]; exact (key β).1)
    rw [up, if_neg hβ, if_neg hβ, (key β).2] at this
    simp only [φ]
    omega
  have node : ∀ β ∈ S.aux_decl_114, φ β + φ (S.aux_sym_2786 β) = 0 := fun β hβ => by
    have e : -c (S.aux_sym_2786 β).1 • M.gen X β = c (S.aux_sym_2786 β).1 • M.gen X (S.aux_sym_2786 β) := by
      rw [(hO L Ω F t hB X b S M hM β hβ).1, neg_smul, smul_neg]
    have := hM.slope β _ _ (-c (S.aux_sym_2786 β).1) (key β).1 (e ▸ (key _).1)
    rw [up, if_pos hβ, if_pos hβ, (key β).2, e, (key _).2] at this
    simp only [φ]
    omega
  let T : Finset S.aux_sym_10325 := S.aux_decl_114 ∪ (X.K.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)
  have s1 := M.sum_eq_of_finset_lem_56 X.K T fun x hx =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have s2 := S.sum_eq_of_finset_lem_35 E T fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩))
  have aux_sym_7098 : ∑ β ∈ S.aux_decl_114, φ β = ∑ β ∈ T, φ β := Finset.sum_subset Finset.subset_union_left fun β _ h => smooth β h
  have aux_sym_9858 := Finset.sum_eq_zero node
  rw [Finset.sum_add_distrib, S.sum_eq_lem_145, aux_sym_7098, Finset.sum_sub_distrib, ← s1, ← s2, cl.fld_1093] at aux_sym_9858
  have aux_sym_4813 : ∑ i, (E i).aux_sym_377 = ∑ i, S.d i := Finset.sum_congr rfl fun i _ => by
    rw [AuxNs84.aux_lem_25787, cl.fld_2902 _ _ _ (h0 i), zero_add]
    rfl
  change ∑ i, S.d i = 2 * aux_sym_2928 Ω F - 2
  omega

end aux_sym_5167.AuxNs6291.aux_sym_141
