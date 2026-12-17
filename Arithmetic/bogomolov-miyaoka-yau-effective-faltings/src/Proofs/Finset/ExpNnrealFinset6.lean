import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_13805 : auxDef_12409 := by
  intro G K hI h_step_21720 h_step_52087 hD L Ω F _ _ _ _ _ _ t hB X b S M hM hS β hβ η hη
  have n1 := (Finset.mem_filter.mp hβ).1
  have d1 := (Finset.mem_filter.mp hβ).2
  have sk := K.skel L S
  obtain ⟨v2, e2⟩ := (sk.2.2.2.2.1 hS β n1).2 hβ
  obtain ⟨f1, f2, -, aux_sym_9157⟩ := sk.2.2.2.1 β n1 v2
  have aux_sym_9003 := (sk.2.2.2.2.1 hS β n1).1.mp hβ
  have d0 : S.d (S.aux_sym_2786 β).1 = 0 := (hS.2 _ (S.aux_sym_1375.mpr n1)).mpr (by rwa [S.aux_sym_5386])
  have tt := (aux_sym_9157 _ (S.aux_sym_1375.mpr f1)).mpr (.inr rfl)
  obtain ⟨-, -, x1, aux_sym_9368⟩ := K.coord L Ω F t hB X b S M hM (S.aux_sym_3399 β)
  have x0 : M.v (S.aux_sym_2786 (S.aux_sym_3399 β)).1 (M.par (S.aux_sym_3399 β)) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have aux_sym_6612 : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : aux_sym_6360 r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  obtain ⟨c, c0, c1, c2⟩ := aux_sym_3292.aux_lem_375 hB b
    (max_lt ((iff_of_nnreal_lem_11 x0).mp (aux_sym_9368 f1).1) ((iff_of_nnreal_lem_11 aux_sym_6612).mp (r1 ▸ hη)))
  have aux_sym_3044 : b.1 c ≠ 0 := (map_ne_zero _).mpr c0
  have mid : M.aux_sym_7899 b.1 (S.aux_sym_3399 β) c := ⟨c2, fun _ => (le_max_left _ _).trans_lt c1⟩
  have hE : S.finsetDef_220 {S.aux_sym_3399 β} := fun γ hγ => by
    rw [Finset.mem_singleton.mp hγ]
    exact ⟨f1, fun h => S.aux_iff_lem_1779.mp f1 (Finset.mem_singleton.mp h)⟩
  have aux_sym_5495 := Finset.mem_singleton_self (S.aux_sym_3399 β)
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := h_step_21720 L Ω F t hB X b S M hM {S.aux_sym_3399 β} (fun _ => c) hE fun γ hγ =>
    Finset.mem_singleton.mp hγ ▸ mid
  have aux_sym_5336 : S₁.aux_sym_2786 (e.up β) = e.up (S.aux_sym_2786 β) := R.keep β (fun h => f2 (Finset.mem_singleton.mp h).symm)
    fun h => aux_sym_9003 (Finset.mem_singleton.mp h ▸ e2)
  have aux_sym_5555 := (R.cut _ aux_sym_5495).2
  have m1 := (R.nodes β).mpr n1
  have aux_sym_1112 := (R.nodes _).mpr (S.aux_sym_1375.mpr f1)
  have aux_sym_2416 : S₁.val (S₁.aux_sym_2786 (e.up β)).1 = 2 := by rw [aux_sym_5336, e.fst, R.val, v2]
  obtain ⟨g1, g2, aux_sym_8244, aux_sym_10718⟩ := (K.skel L S₁).2.2.2.1 _ m1 aux_sym_2416
  have aux_sym_3657 : S₁.aux_sym_3399 (e.up β) = S₁.aux_sym_2786 (e.up (S.aux_sym_2786 (S.aux_sym_3399 β))) := by
    rcases (aux_sym_10718 _ aux_sym_1112).mp (by rw [aux_sym_5336, e.fst, e.fst, tt]) with h | h
    · exact (f2 (S.aux_sym_9172 (e.up.injective (h.trans aux_sym_5336)))).elim
    · rw [h, S₁.aux_sym_5386]
  have aux_sym_9236 : (S₁.aux_sym_3399 (e.up β)).1 ≠ (e.up β).1 := by
    rw [aux_sym_3657, aux_sym_5555, e.fst]
    exact ((R.aux_sym_2695 _ aux_sym_5495).1 _).symm
  have hL : S₁.AuxStruct234 {(S₁.aux_sym_2786 (e.up β)).1} := by
    refine ⟨?_, fun γ hγ h1 h2 => S₁.other γ (S₁.aux_iff_lem_1779.mp hγ) (h2.trans h1.symm), fun γ hγ h _ => ?_⟩
    · rintro _ rfl
      refine ⟨?_, .inr aux_sym_2416⟩
      rw [aux_sym_5336, e.fst, e.aux_sym_2928]
      exact (hS.1 _).2 d0
    · rcases (aux_sym_10718 _ (S₁.aux_sym_1375.mpr hγ)).mp h with h | h <;> rw [S₁.aux_sym_9172 h]
      · exact aux_sym_9236
      · rw [aux_sym_8244]
        exact aux_sym_9236.symm
  obtain ⟨S₂, M₂, e', h₂, p1, -, p2, aux_sym_838⟩ := hD L Ω F t hB X b S₁ M₁ h₁ _ hL
  obtain ⟨i', hi'⟩ := (p1 (e.up β).1).mp (S₁.other _ (S₁.aux_iff_lem_1779.mp m1)).symm
  obtain ⟨β', hβ'⟩ := e'.aux_sym_1139 _ _ hi'.symm
  have aux_sym_9946 : β' ∈ S₂.aux_decl_114 := S₂.aux_iff_lem_1779.mpr fun h => by
    have := p2 β'
    rw [h, hβ', AuxNs5357.next, if_pos (Set.mem_singleton _)] at this
    exact g2 this.symm
  have len : M₂.aux_sym_272 β' = M.aux_decl_49 β - aux_sym_6360 (b.1 c) := by
    rw [aux_sym_838 β' aux_sym_9946, hβ', if_pos (Set.mem_singleton _), AuxStruct121.aux_decl_49, aux_sym_3657,
      ((K.coord L Ω F t hB X b S₁ M₁ h₁ _).2.2.2 aux_sym_1112).2, AuxStruct121.aux_sym_272, AuxStruct121.aux_sym_272, aux_sym_5336, aux_sym_5555, e.fst, e.v, R.par, R.par,
      (hI L Ω F t hB X b S M hM _ c _ c0 mid (hm _ aux_sym_5495)).2.2.2 f1, AuxStruct121.aux_decl_49, add_sub_assoc]
    rfl
  refine ⟨S₂, M₂, h₂, β', aux_sym_9946, ?_, fun a => ?_, ?_, ?_⟩
  · rw [← e'.v, ← e'.fst, hβ', e.fst, e.v]
  · rw [← e'.ord, hβ', e.ord]
  · have := (iff_of_nnreal_lem_7 aux_sym_3044 aux_sym_6612).mpr ((le_max_right _ _).trans c1.le)
    linarith
  · have := (iff_of_nnreal_lem_11 aux_sym_3044).mpr c2
    linarith

end aux_sym_5167.AuxNs6291.AuxNs2339
