import Proofs.Finset.FinsetOptionEq
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open scoped Classical

theorem aux_lem_21970 : auxDef_11571 := by
  intro G K hMI h_step_27643 L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_step_5210 h_step_21720
  have h_step_19063 : ∀ e : E, S.aux_sym_2786 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (h_step_5210 e).aux_sym_6549.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have aux_sym_3 := fun e : E => hMI L Ω F t hB X b S M hM e.1 (c e.1) (C e).m (hc e) (h_step_5210 e).aux_sym_6549 (h_step_5210 e).mid
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (i | e) c0
    · exact hM.ext i c0
    · exact (h_step_5210 e).verts.ext () c0
  · rintro (i | e) (i' | e') h
    · exact congrArg Sum.inl (hM.inj h)
    · exact absurd h.symm ((aux_sym_3 e').2.1 i)
    · exact absurd h ((aux_sym_3 e).2.1 i')
    · have h2 : M.valuationAlgHomNnrealDef_18 b.1 e'.1 (c e'.1) (C e).m := by
        have := (h_step_5210 e').mid
        change (C e).m = (C e').m at h
        rw [h]
        exact this
      rcases (aux_sym_3 e).2.2.1 e'.1 (c e'.1) (hc e') (h_step_5210 e').aux_sym_6549 h2 with h3 | h3
      · exact congrArg Sum.inr (Subtype.ext h3.symm)
      · exact absurd (h3 ▸ e'.2) (h_step_19063 e)
  · rintro (i | e)
    · exact hM.aux_sym_3771 i
    · exact (h_step_5210 e).verts.aux_sym_3771 ()
  · rintro (i | e)
    · exact hM.aux_sym_6601 i
    · exact (h_step_5210 e).verts.aux_sym_6601 ()
  · rintro (i | e)
    · exact hM.aux_sym_4371 i
    · exact (h_step_5210 e).verts.aux_sym_4371 ()
  · rintro (i | e)
    · exact hM.aux_sym_2057 i
    · exact (h_step_5210 e).verts.aux_sym_2057 ()
  · rintro (i | e)
    · exact hM.fld_1338 i
    · exact (h_step_5210 e).verts.fld_1338 ()
  · rintro (i | e)
    · exact hM.frame i
    · exact (h_step_5210 e).verts.frame ()
  · intro w hw
    obtain ⟨β, hβ⟩ := hM.centre w hw
    have edge : ∀ e : E, (∀ a ∈ M.AuxStruct4 e.1, w a ≤ 1) → ∃ β' : I.auxDef_223.aux_sym_10325, ∀ a ∈ (M.aux_sym_374 I sp p).AuxStruct4 β', w a ≤ 1 := by
      intro e he
      obtain ⟨l, hl⟩ := h_step_27643 L Ω F t hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (C e) (h_step_5210 e) w hw he
      refine ⟨S.aux_decl_74 C e l, fun a ha => hl a (fun x hx hτ => ha.1 x ((h_step_21720.cut e l x).2 ⟨hx, hτ⟩)) ha.2.1 ?_ ?_⟩
      · rintro rfl
        have k : I.auxDef_223.aux_sym_2786 (S.aux_decl_74 C e none) = S.aux_sym_6542 C e.1 := by
          show I.aux_sym_2786 (S.aux_decl_74 C e none) = S.aux_sym_6542 C e.1
          rw [← I.head e, I.aux_sym_5386]
        have := ha.2.2
        rw [k] at this
        exact this
      · rintro rfl
        have k : I.auxDef_223.aux_sym_2786 (S.aux_decl_74 C e (some 0)) = S.aux_sym_6542 C (S.aux_sym_2786 e.1) := by
          show I.aux_sym_2786 (S.aux_decl_74 C e (some 0)) = S.aux_sym_6542 C (S.aux_sym_2786 e.1)
          rw [← I.tail e, I.aux_sym_5386]
        have := ha.2.2
        rw [k] at this
        exact this
    by_cases h1 : β ∈ E
    · exact edge ⟨β, h1⟩ hβ
    · by_cases h2 : S.aux_sym_2786 β ∈ E
      · exact edge ⟨S.aux_sym_2786 β, h2⟩ (by rw [M.aux_lem_29337]; exact hβ)
      · refine ⟨S.aux_sym_6542 C β, fun a ha => hβ a ⟨fun x hx => ha.1 x ((h_step_21720.keep β h1 h2 x).2 hx), ha.2.1, ?_⟩⟩
        have k : I.auxDef_223.aux_sym_2786 (S.aux_sym_6542 C β) = S.aux_sym_6542 C (S.aux_sym_2786 β) := I.keep β h1 h2
        have := ha.2.2
        rw [k] at this
        exact this

end aux_sym_5167.AuxNs6291.AuxNs2339
