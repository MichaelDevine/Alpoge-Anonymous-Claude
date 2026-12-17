import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom5

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_18190 : auxDef_10876 := by
  intro hC hK h_step_24630 hF hS aux_sym_5944 h_step_54327 L Ω F _ _ _ _ _ _ b S V hb hV f β hf hβ a ha h1
  have ch := h_step_24630 L Ω F b S V hb hV f hf
  have := hb.aux_lem_595
  have aux_sym_6612 := fun i => (hV.aux_iff_lem_2068 (h1 i).le).1 (h1 i)
  have a0 : a ≠ 0 := fun h => by simpa [h] using h1 β.1
  have fin : {γ : S.aux_sym_10325 | V.aux_sym_8954 f γ ∧ V.ev γ a = 0}.Finite := by
    refine (Set.finite_iUnion fun i => (hC.fld_2726 L (S.K i) _ (aux_sym_6612 i)).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h2, h3⟩
    exact Set.mem_iUnion.2 ⟨i, P, fun h => (P.aux_iff_lem_31 hC (aux_sym_6612 i) (ch.reg a ha _ h2)).2 h h3, rfl⟩
  obtain ⟨g, hg, sep⟩ := hS L Ω F b S V hb hV f (insert β fin.toFinset) hf fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    exacts [hβ, (fin.mem_toFinset.1 hγ).1]
  obtain ⟨n, hn⟩ := h_step_54327 L Ω F b S V hb hV f hf g hg
  obtain ⟨ν, hν⟩ := Infinite.exists_notMem_finset
    (fin.toFinset.image fun γ => (V.ev γ (f ^ n) - V.ev β (f ^ n)) / (V.ev β g - V.ev γ g))
  obtain ⟨hf', p1, p2⟩ := hn ν
  obtain ⟨R, hR⟩ := ch.ring
  have cm := ch.const _ (hb.aux_le_lem_15 ν)
  have m1 : f ^ n ∈ V.A Ω f := hR.le (R.pow_mem (hR.ge ch.self) n)
  have aux_sym_1112 : aux_sym_2745 Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge cm) (hR.ge hg))
  have aux_sym_8265 : ∀ γ, V.aux_sym_8954 f γ → V.ev γ a = 0 → V.ev γ (f ^ n + aux_sym_2745 Ω ν * g) = V.ev β (f ^ n + aux_sym_2745 Ω ν * g) →
      V.AuxNs6868 Ω f β γ := fun γ h2 h3 h4 => by
    have hγ := fin.mem_toFinset.2 ⟨h2, h3⟩
    refine sep β (Finset.mem_insert_self _ _) γ (Finset.mem_insert_of_mem hγ) (by_contra fun h5 => hν ?_)
    rw [ch.aux_sym_3258 _ h2 _ m1 _ aux_sym_1112, ch.aux_sym_3258 _ hβ _ m1 _ aux_sym_1112, ch.aux_sym_3137 _ h2 _ cm _ hg, ch.aux_sym_3137 _ hβ _ cm _ hg,
      ch.aux_sym_904 γ _ ν (by simp), ch.aux_sym_904 β _ ν (by simp)] at h4
    exact Finset.mem_image.2 ⟨γ, hγ, by rw [div_eq_iff (sub_ne_zero.2 h5)]; linear_combination h4⟩
  have aux_sym_9946 : f ^ n + aux_sym_2745 Ω ν * g ∈ V.A Ω f := hR.le (R.add_mem (hR.ge m1) (hR.ge aux_sym_1112))
  generalize f ^ n + aux_sym_2745 Ω ν * g = f' at *
  have eA : V.A Ω f' = V.A Ω f := by simp only [AuxStruct285.A, p1]
  refine (sum_eq_lem_378 (fun x hx => ⟨fun h => ⟨(p1 x).2 h.2.1, h.2.2 f' aux_sym_9946⟩, fun h => ?_⟩)
    fun _ _ _ => rfl).trans ((hF L Ω F b S V hb hV f' a (V.ev β f') hf' h1).trans (sum_eq_lem_378
      (fun γ hγ => ⟨fun h => ?_, fun h => ⟨(p2 γ).2 h.2.1, (h.2.2 f' aux_sym_9946).symm⟩⟩) fun _ _ _ => rfl))
  · obtain ⟨γ, hγ⟩ := (aux_sym_5944 L Ω F b S V hb hV f' hf').1 x h.1 (hb.aux_le_lem_1249 h.2)
    have c1 : V.aux_sym_995 b f γ x := ⟨(p2 γ).1 hγ.1, (p1 x).1 h.1, eA ▸ hγ.2.2⟩
    have h2 : x.val a = 0 := by_contra fun h2 => (or_self_iff.1 hx) ((x.aux_iff_lem_31 hC a0 (ha.1 x c1.2.1)).1 h2)
    exact (ch.aux_sym_9434 γ β x c1).2 (aux_lem_13780 (aux_sym_8265 γ c1.1 (hb.aux_eq_lem_8815 (c1.2.2 a ha) (by simp [h2]))
      (hb.aux_eq_lem_8815 (c1.2.2 f' aux_sym_9946) h.2)))
  · have h2 := (p2 γ).1 h.1
    exact aux_sym_8265 γ h2 (by_contra fun h3 => (or_self_iff.1 hγ) ((γ.2.aux_iff_lem_31 hC (aux_sym_6612 _) (ch.reg a ha _ h2)).1 h3)) h.2

end aux_sym_5167.AuxNs6291.AuxNs6813
