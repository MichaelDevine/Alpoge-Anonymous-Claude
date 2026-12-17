import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_sym_8727 : AuxNs2592 := by
  intro G h_step_46992 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  obtain ⟨aux_sym_7160, aux_sym_7853, h_step_27447, -⟩ := h_step_46992 L Ω F t hB X b S M hM β
  have A : ∀ ξ, M.aux_sym_7899 b.1 β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 := fun ξ h => by
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hV.ext, h_step_27447]; exact h.1), h_step_27447]
  refine ⟨fun ξ h => ⟨A ξ h, (hV.aux_iff_lem_1135 (A ξ h).le h_step_27447.le).mpr ?_, fun hβ => ?_⟩, fun hβ x hx => ?_, fun a ha => ?_⟩
  · rw [sub_sub_cancel_left, Valuation.map_neg, hV.ext]
    exact h.1
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hV.ext]; exact h.2 hβ), hV.ext]
  · refine (x.aux_iff_lem_31 hC (fun h => by simp [h] at h_step_27447) ((hM.par β).1.1 x hx)).mp fun h => ?_
    simpa [h] using (aux_sym_7160 x hx).1.2 hβ
  let Z := (hC.fld_2726 Ω F a ha).toFinset.filter (M.Over · β)
  let m : Ω →₀ ℤ := ∑ y ∈ Z, Finsupp.single (y.val (M.par β)) (y.aux_sym_61 a)
  have m1 : ∀ ξ ∈ m.support, M.aux_sym_7899 b.1 β ξ := fun ξ hξ => by
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hξ)
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset h) ▸ (aux_sym_7160 y (Finset.mem_filter.mp hy).2).1
  refine ⟨m, m1, fun x hx => ?_⟩
  have aux_sym_1112 : x.aux_sym_61 a = m (x.val (M.par β)) := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x, Finsupp.single_eq_same]
    · exact fun y hy aux_sym_8036 => Finsupp.single_eq_of_ne fun h =>
        aux_sym_8036 ((aux_sym_7853 _ (aux_sym_7160 x hx).1).unique ⟨(Finset.mem_filter.mp hy).2, h.symm⟩ ⟨hx, rfl⟩)
    · intro h
      rw [Finsupp.single_eq_same]
      simpa [Z, hx] using h
  have B : ∀ s ⊆ m.support, x.aux_sym_61 (∏ ξ ∈ s, (M.par β - algebraMap Ω F ξ) ^ m ξ) =
      ∑ ξ ∈ s, if x.val (M.par β) = ξ then m ξ else 0 := by
    have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by simpa [h] using A ξ (m1 ξ hξ)
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using x.aux_lem_603 hC.aux_sym_7194
    | insert ξ s hξ ih =>
      have hs' := (Finset.subset_insert ξ s).trans hs
      have d1 := d0 ξ (hs (Finset.mem_insert_self ξ s))
      rw [Finset.prod_insert hξ, Finset.sum_insert hξ, hC.aux_sym_7194 _ _ x _ _ (zpow_ne_zero _ d1)
        (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero _ (d0 η (hs' hη))), ih hs', x.aux_eq_lem_11419 hC.aux_sym_7194 d1]
      congr 1
      split_ifs with h
      · rw [← h, (aux_sym_7160 x hx).2, mul_one]
      · have r1 := (hM.par β).1.1 x hx
        have r2 := x.aux_sym_1816 hC.fld_124 ξ
        rw [(x.aux_iff_lem_31 hC d1 (x.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 r1 r2)).mp, mul_zero]
        rwa [x.aux_lem_432 hC r1 r2, x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926, sub_ne_zero]
  refine ⟨aux_sym_1112, (B _ subset_rfl).trans ?_⟩
  rw [Finset.sum_ite_eq, aux_sym_1112]
  split_ifs with h
  exacts [rfl, (Finsupp.notMem_support_iff.mp h).symm]

end aux_sym_5167.AuxNs6291.aux_sym_141
