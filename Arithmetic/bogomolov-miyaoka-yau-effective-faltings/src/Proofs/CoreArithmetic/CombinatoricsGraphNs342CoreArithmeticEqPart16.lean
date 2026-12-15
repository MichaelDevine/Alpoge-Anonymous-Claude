import Proofs.CoreArithmetic.CombinatoricsGraphNs342AbsAbs24
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open scoped Classical

theorem core_arithmetic_eq_lem_16932 : IsArtinGaloisEqPred1818 := by
  intro G K hMI h_step_hyp_31332 L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_step_hyp_5954 h_step_hyp_24530
  have h_eq_hyp_3362 : ∀ e : E, S.matrix_linear_eq_lem_3368 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (h_step_hyp_5954 e).sum_mem_of_ideal_lem_10.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have polynomial_rings_eq_lem := fun e : E => hMI L Ω F t hB X b S M hM e.1 (c e.1) (C e).m (hc e) (h_step_hyp_5954 e).sum_mem_of_ideal_lem_10 (h_step_hyp_5954 e).mid
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (i | e) c0
    · exact hM.ext i c0
    · exact (h_step_hyp_5954 e).verts.ext () c0
  · rintro (i | e) (i' | e') h
    · exact congrArg Sum.inl (hM.inj h)
    · exact absurd h.symm ((polynomial_rings_eq_lem e').2.1 i)
    · exact absurd h ((polynomial_rings_eq_lem e).2.1 i')
    · have h2 : M.IsCoreArithmeticLePred340 b.1 e'.1 (c e'.1) (C e).m := by
        have := (h_step_hyp_5954 e').mid
        change (C e).m = (C e').m at h
        rw [h]
        exact this
      rcases (polynomial_rings_eq_lem e).2.2.1 e'.1 (c e'.1) (hc e') (h_step_hyp_5954 e').sum_mem_of_ideal_lem_10 h2 with h3 | h3
      · exact congrArg Sum.inr (Subtype.ext h3.symm)
      · exact absurd (h3 ▸ e'.2) (h_eq_hyp_3362 e)
  · rintro (i | e)
    · exact hM.zmod_le_lem_42 i
    · exact (h_step_hyp_5954 e).verts.zmod_le_lem_42 ()
  · rintro (i | e)
    · exact hM.zmod_le_lem_74 i
    · exact (h_step_hyp_5954 e).verts.zmod_le_lem_74 ()
  · rintro (i | e)
    · exact hM.val_iff_lem_208 i
    · exact (h_step_hyp_5954 e).verts.val_iff_lem_208 ()
  · rintro (i | e)
    · exact hM.core_arithmetic_eq_zero_lem_196 i
    · exact (h_step_hyp_5954 e).verts.core_arithmetic_eq_zero_lem_196 ()
  · rintro (i | e)
    · exact hM.prop_fld_1048 i
    · exact (h_step_hyp_5954 e).verts.prop_fld_1048 ()
  · rintro (i | e)
    · exact hM.frame i
    · exact (h_step_hyp_5954 e).verts.frame ()
  · intro w hw
    obtain ⟨β, hβ⟩ := hM.centre w hw
    have edge : ∀ e : E, (∀ a ∈ M.CoreArithmeticNs16 e.1, w a ≤ 1) → ∃ β' : I.coreArithmeticDef_86.CoreArithmeticNs3758, ∀ a ∈ (M.matrix_linear_eq_lem_220 I sp p).CoreArithmeticNs16 β', w a ≤ 1 := by
      intro e he
      obtain ⟨l, hl⟩ := h_step_hyp_31332 L Ω F t hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (C e) (h_step_hyp_5954 e) w hw he
      refine ⟨S.coreArithmeticDef_18 C e l, fun a ha => hl a (fun x hx hτ => ha.1 x ((h_step_hyp_24530.cut e l x).2 ⟨hx, hτ⟩)) ha.2.1 ?_ ?_⟩
      · rintro rfl
        have k : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e none) = S.core_arithmetic_eq_lem_15082 C e.1 := by
          show I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e none) = S.core_arithmetic_eq_lem_15082 C e.1
          rw [← I.head e, I.prop_fld_1118]
        have := ha.2.2
        rw [k] at this
        exact this
      · rintro rfl
        have k : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e (some 0)) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e.1) := by
          show I.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e (some 0)) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e.1)
          rw [← I.tail e, I.prop_fld_1118]
        have := ha.2.2
        rw [k] at this
        exact this
    by_cases h1 : β ∈ E
    · exact edge ⟨β, h1⟩ hβ
    · by_cases h2 : S.matrix_linear_eq_lem_3368 β ∈ E
      · exact edge ⟨S.matrix_linear_eq_lem_3368 β, h2⟩ (by rw [M.artin_galois_iff_lem_772]; exact hβ)
      · refine ⟨S.core_arithmetic_eq_lem_15082 C β, fun a ha => hβ a ⟨fun x hx => ha.1 x ((h_step_hyp_24530.keep β h1 h2 x).2 hx), ha.2.1, ?_⟩⟩
        have k : I.coreArithmeticDef_86.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 β) := I.keep β h1 h2
        have := ha.2.2
        rw [k] at this
        exact this

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
