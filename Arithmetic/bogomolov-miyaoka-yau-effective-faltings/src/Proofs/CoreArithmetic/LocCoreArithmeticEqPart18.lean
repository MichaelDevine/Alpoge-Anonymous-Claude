import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_1210 : IsMatrixLinearEqPred240 := by
  intro T hb h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM P c hP hE hm
  choose C hc using fun e : P => T.val_fld_968 L Ω F t₀ hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (hm _ e.2)
  obtain ⟨I⟩ := T.absAbsDef_24 L Ω F S P C hE
  obtain ⟨sp, p, hs⟩ := T.val_fld_5496 L Ω F S P C hE I M
  have a1 := T.val_fld_2468 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs
  have hM' : CoreArithmeticNs2878 b.1 (M.matrix_linear_eq_lem_220 I sp p) := ⟨a1.1, T.val_fld_2584 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs,
    T.absDef_474 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs, a1.2⟩
  obtain ⟨g1, g2⟩ := h1 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs hM'
  have matrixLinearDef_486 := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have inj : ∀ β β', S.core_arithmetic_eq_lem_15082 C β = S.core_arithmetic_eq_lem_15082 C β' → β = β' := by
    rintro ⟨i, Q⟩ ⟨j, Q'⟩ h
    obtain ⟨h3, h4⟩ := Sigma.mk.inj h
    obtain rfl := Sum.inl.inj h3
    obtain rfl := eq_of_heq h4
    rfl
  refine ⟨I.coreArithmeticDef_86, M.matrix_linear_eq_lem_220 I sp p, P.image (S.core_arithmetic_eq_lem_15082 C), ⟨T.loc.fill L Ω F t₀ hB X b _ _ hM', ?_, fun β => ?_, ?_⟩,
    fun φ => ?_⟩
  · exact Finset.forall_mem_image.mpr fun β h => (hs.nodes.1 β).mpr (hP.sub h)
  · rcases hs.cases β with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · rw [g1]
      exact hP.gen β
    · obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := hP.gen e.1
      exact ⟨s, s1, s2, h2 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs e l 3 s ((matrixLinearDef_486 3 s).mp ⟨s1, s2⟩ _) witt_subspace_eq_lem_2272⟩
  · refine Finset.forall_mem_image.mpr fun β h => ?_
    obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := hP.free β h
    refine ⟨s, s1, s2, Finset.forall_mem_image.mpr fun β' h' => ?_⟩
    rw [g1]
    refine (witt_subspace_eq_lem_2272 β' h').trans ?_
    by_cases h3 : β' = β
    · exact (if_pos h3).trans (if_pos (congrArg (S.core_arithmetic_eq_lem_15082 C) h3)).symm
    · exact (if_neg h3).trans (if_neg (mt (inj _ _) h3)).symm
  · rw [matrix_linear_iff_lem_74]
    refine and_congr_right fun h => Finset.forall_mem_image.trans (forall₂_congr fun β hβ => ?_)
    rw [g1]
    exact g2 ⟨β, hβ⟩ _ ((matrixLinearDef_486 2 φ).mp h β)

end Arithmetic2.Parshin.Loc
