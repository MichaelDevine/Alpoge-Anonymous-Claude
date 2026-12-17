import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_1731 : auxDef_2041 := by
  intro T hb h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM P c hP hE hm
  choose C hc using fun e : P => T.fld_448 L Ω F t₀ hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (hm _ e.2)
  obtain ⟨I⟩ := T.aux_sym_9069 L Ω F S P C hE
  obtain ⟨sp, p, hs⟩ := T.fld_2421 L Ω F S P C hE I M
  have a1 := T.fld_1100 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs
  have hM' : AuxNs4937 b.1 (M.aux_sym_374 I sp p) := ⟨a1.1, T.fld_1148 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs,
    T.aux_sym_8959 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs, a1.2⟩
  obtain ⟨g1, g2⟩ := h1 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs hM'
  have aux_sym_3452 := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have inj : ∀ β β', S.aux_sym_6542 C β = S.aux_sym_6542 C β' → β = β' := by
    rintro ⟨i, Q⟩ ⟨j, Q'⟩ h
    obtain ⟨h3, h4⟩ := Sigma.mk.inj h
    obtain rfl := Sum.inl.inj h3
    obtain rfl := eq_of_heq h4
    rfl
  refine ⟨I.auxDef_223, M.aux_sym_374 I sp p, P.image (S.aux_sym_6542 C), ⟨T.loc.fill L Ω F t₀ hB X b _ _ hM', ?_, fun β => ?_, ?_⟩,
    fun φ => ?_⟩
  · exact Finset.forall_mem_image.mpr fun β h => (hs.nodes.1 β).mpr (hP.sub h)
  · rcases hs.cases β with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · rw [g1]
      exact hP.gen β
    · obtain ⟨s, s1, s2, aux_sym_7098⟩ := hP.gen e.1
      exact ⟨s, s1, s2, h2 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs e l 3 s ((aux_sym_3452 3 s).mp ⟨s1, s2⟩ _) aux_sym_7098⟩
  · refine Finset.forall_mem_image.mpr fun β h => ?_
    obtain ⟨s, s1, s2, aux_sym_7098⟩ := hP.free β h
    refine ⟨s, s1, s2, Finset.forall_mem_image.mpr fun β' h' => ?_⟩
    rw [g1]
    refine (aux_sym_7098 β' h').trans ?_
    by_cases h3 : β' = β
    · exact (if_pos h3).trans (if_pos (congrArg (S.aux_sym_6542 C) h3)).symm
    · exact (if_neg h3).trans (if_neg (mt (inj _ _) h3)).symm
  · rw [iff_of_finset_lem_3]
    refine and_congr_right fun h => Finset.forall_mem_image.trans (forall₂_congr fun β hβ => ?_)
    rw [g1]
    exact g2 ⟨β, hβ⟩ _ ((aux_sym_3452 2 φ).mp h β)

end aux_sym_5167.AuxNs6225.Loc
