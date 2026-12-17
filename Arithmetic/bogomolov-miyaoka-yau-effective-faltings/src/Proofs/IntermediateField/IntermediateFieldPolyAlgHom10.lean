import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom5

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_4497 : auxDef_572 := by
  intro hC hG hK h_step_24630 L Ω F _ _ _ _ _ _ b S V hb hV f l hf
  have k := hK L Ω F b S V hb hV
  have ch := h_step_24630 L Ω F b S V hb hV f hf
  have sh : ∀ w, AuxNs4021 b w (f - aux_sym_2745 Ω l) ↔ AuxNs4021 b w f := fun w =>
    ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.aux_le_lem_15 l), fun h => by
      simpa [sub_eq_add_neg] using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.aux_le_lem_15 (-l))⟩
  have hf' : auxDef_269 b V.v (f - aux_sym_2745 Ω l)⁻¹ := fun w => by
    rw [← hf w, ← sh]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := h_step_24630 L Ω F b S V hb hV _ hf'
  have u1 : ∀ i, V.v i (f - aux_sym_2745 Ω l) = 1 := fun i => ((hG L Ω F b hb _ _).2 ((sh _).2 (ch.aux_sym_3533 i))).1
  have r1 : ∀ i, V.red i (f - aux_sym_2745 Ω l) = V.red i f - algebraMap L _ l := fun i => by
    rw [hV.aux_eq_lem_5028 (ch.self.2 i) (by rw [hV.ext]; exact hb.aux_le_lem_15 l), hV.aux_sym_4371]
  have aux_sym_6612 : ∀ i, V.red i f - algebraMap L _ l ≠ 0 := fun i => sub_ne_zero.2 (((k.aux_sym_3533 i f).1 (ch.aux_sym_3533 i)).2 l)
  have p1 : ∀ β, V.aux_sym_8954 (f - aux_sym_2745 Ω l)⁻¹ β ↔ ¬(V.aux_sym_8954 f β ∧ V.ev β f = l) := fun β => by
    unfold AuxStruct285.aux_sym_8954 AuxStruct285.ev
    rw [hV.aux_eq_lem_11444 (u1 _), r1, ← aux_iff_lem_631 hC, ← aux_iff_lem_105 hC _ (aux_sym_6612 _), not_not]
  refine ⟨hf', fun β => ⟨p1 β, ?_⟩, fun β β' h hl => ?_⟩
  · unfold AuxStruct285.aux_sym_8954 AuxStruct285.ev
    rw [← aux_iff_lem_631 hC, map_zero, sub_zero, hV.aux_eq_lem_11444 (u1 _), r1, ← aux_iff_lem_105 hC _ (inv_ne_zero (aux_sym_6612 _)), inv_inv,
      alg_hom_iff_lem_3 hC]
  · have hl' : V.ev β' f ≠ l := h.2.2 f ch.self ▸ hl
    refine ⟨(p1 β).2 fun hh => hl hh.2, (p1 β').2 fun hh => hl' hh.2, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := aux_exists_lem_39 hC (sub_ne_zero.2 (ch.aux_sym_1074 _)) ha.1
    have hp : ∀ i, V.v i ((f - aux_sym_2745 Ω l) ^ n) ≤ 1 := fun i => by simp [u1]
    have e : ∀ γ, V.aux_sym_8954 f γ → V.ev γ f ≠ l → V.ev γ (a * (f - aux_sym_2745 Ω l) ^ n) = V.ev γ a * (V.ev γ f - l) ^ n :=
      fun γ h1 h2 => by
        have h3 := (alg_hom_iff_lem_3 hC γ.2 _ l).2 h1
        unfold AuxStruct285.ev
        rw [hV.aux_sym_6601 _ _ _ (ha.2 _) (hp _), hV.aux_eq_lem_5221 (u1 _).le, r1, γ.2.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124
          hC.aux_sym_7926 (ch'.reg a ha γ ((p1 γ).2 fun hh => h2 hh.2)) (γ.2.aux_lem_14900 hC h3 n), γ.2.aux_lem_531 hC h3,
          γ.2.aux_lem_432 hC h1 (γ.2.aux_sym_1816 hC.fld_124 l), γ.2.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
    have := h.2.2 _ ⟨fun x hx => hn x ((alg_hom_iff_lem_3 hC x f _).2 hx), fun i => hV.aux_le_lem_6363 (ha.2 i) (hp i)⟩
    rw [e β h.1 hl, e β' h.2.1 hl', h.2.2 f ch.self] at this
    exact mul_right_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 hl')) this

end aux_sym_5167.AuxNs6291.AuxNs6813
