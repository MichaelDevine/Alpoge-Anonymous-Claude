import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_22220 : auxDef_13594 := by
  intro T hD L Ω F _ _ _ _ _ _ t hB X b S M hM U μ aux_sym_3731 μ1 h
  obtain ⟨S', M', e, h', p1, -, p2, aux_sym_838⟩ := T.drop L Ω F t hB X b S M hM U h.fld_1738
  have out : ∀ i, e.ι i ∉ U := fun i => (p1 _).mpr ⟨i, rfl⟩
  obtain ⟨nd, dg⟩ := hD L Ω F S S' M M' e U h.two p2 out
  have sk := T.loc.skel L S
  have h_step_51149 := T.loc.skel L S'
  have ou : ∀ β, (e.up β).1 ∉ U := fun β => e.fst β ▸ out _
  have aux_sym_4684 : ∀ β : S'.aux_sym_10325, S'.d β.1 = S.d (e.up β).1 := fun β => by rw [e.fst, dg]
  have hS : S'.auxDef_3918 := ⟨fun i => by rw [dg, ← e.aux_sym_2928]; exact h.aux_sym_1933 _, fun β hβ => by
    rw [aux_sym_4684, aux_sym_4684, p2]
    exact h.alt _ ((nd β).mp hβ) (ou β)⟩
  have aux_sym_2220 : ∀ β ∈ S'.aux_decl_114, (S.aux_sym_2786 (e.up (S'.aux_sym_2786 β))).1 ∈ U ↔ (S.aux_sym_2786 (e.up β)).1 ∈ U := fun β hβ => by
    rw [p2, AuxNs5357.next]
    split_ifs with h1
    · obtain ⟨f1, -, -, aux_sym_9157⟩ := sk.2.2.2.1 _ ((nd β).mp hβ) (h.two _ h1)
      rw [(aux_sym_9157 _ (S.aux_sym_1375.mpr f1)).mpr (.inr rfl)]
    · rw [S.aux_sym_5386]
      exact iff_of_false (ou β) h1
  have en : ∀ β ∈ S'.aux_sym_1207, e.up β ∈ S.aux_sym_1207 := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    exact Finset.mem_filter.mpr ⟨(nd β).mp a1, aux_sym_4684 β ▸ a2⟩
  have ha : ∀ β ∈ S'.aux_sym_1207, S'.aux_sym_3399 β ∈ S'.aux_sym_1207 ∧
      ((S.aux_sym_2786 (e.up β)).1 ∈ U ↔ (S.aux_sym_2786 (e.up (S'.aux_sym_3399 β))).1 ∉ U) := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨v2, e2⟩ := (h_step_51149.2.2.2.2.1 hS β a1).2 hβ
    obtain ⟨f1, f2, -, aux_sym_9157⟩ := h_step_51149.2.2.2.1 β a1 v2
    have aux_sym_9003 := S'.aux_sym_1375.mpr a1
    have aux_sym_6212 := S'.aux_sym_1375.mpr f1
    refine ⟨e2, ?_⟩
    rw [← aux_sym_2220 β a1, ← aux_sym_2220 _ f1]
    refine h.one _ ((nd _).mp aux_sym_9003) _ ((nd _).mp aux_sym_6212) (fun h1 => f2 (S'.aux_sym_9172 (e.up.injective h1)).symm)
      (by rw [e.fst, e.fst, (aux_sym_9157 _ aux_sym_6212).mpr (.inr rfl)]) (ou _) ?_
    rw [← aux_sym_4684]
    exact (hS.2 _ aux_sym_9003).mpr (by rwa [S'.aux_sym_5386])
  refine ⟨S', M', S'.aux_sym_1207.filter fun β => (S.aux_sym_2786 (e.up β)).1 ∈ U, h', hS, ⟨Finset.filter_subset _ _, fun β hβ => ?_⟩,
    ⟨aux_sym_3731, μ1⟩, fun β hβ => ?_⟩
  · simp only [Finset.mem_filter (s := S'.aux_sym_1207), hβ, (ha β hβ).1, true_and]
    exact (ha β hβ).2
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    have a3 := (ha β a1).2.mp a2
    have l1 := h.len _ (en β a1)
    have aux_sym_1247 := h.len _ (en _ (ha β a1).1)
    have n1 := (Finset.mem_filter.mp a1).1
    rw [if_pos a2] at l1
    rw [if_neg a3] at aux_sym_1247
    rw [aux_sym_838 _ (Finset.mem_filter.mp (ha β a1).1).1, if_neg a3, aux_sym_838 β n1, if_pos a2, AuxStruct121.aux_decl_49]
    have := ((T.loc.coord L Ω F t hB X b S M hM _).2.2.2 (sk.2.2.2.1 _ ((nd β).mp n1) (h.two _ a2)).1).1
    exact ⟨aux_sym_1247, by linarith⟩

end aux_sym_5167.AuxNs6225.Loc
