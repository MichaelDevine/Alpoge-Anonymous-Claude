import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

theorem schemes_curves_eq_lem_3596 : IsCoreArithmeticEqPred936 := open CategoryTheory AlgebraicGeometry in by
  intro h_step_hyp_24732 val_fld_1746 h_eq_hyp_7470 val_fld_1900 h_step_hyp_43588 h_step_hyp_41150 h_step_hyp_46506 h_eq_hyp_2758 h_le_hyp_14450 val_fld_656 h_step_hyp_36606 F _ _ C w O hO
  have : IsDiscreteValuationRing O := (h_step_hyp_24732 F C.field w O ∅ C.genus hO).1.1
  have hgen : IsFinrankEventuallyPred F C.field C.genus := (h_step_hyp_36606 F C).2.2.1
  constructor
  · rintro ⟨𝒳, t, i, hs, hp, hpb⟩
    obtain ⟨-, hint, e, he⟩ := val_fld_1900 F C O 𝒳 t i hs hpb
    have := hint
    have := hp
    have : SmoothOfRelativeDimension 1 t := h_step_hyp_43588 F C O 𝒳 t i hs hpb
    obtain ⟨𝒜, h𝒜⟩ := h_eq_hyp_7470 O C.field 𝒳 t e (fun a => by rw [he a]; rfl)
    exact (h_step_hyp_24732 F C.field w O 𝒜 C.genus hO).2 h𝒜 hgen
  · intro hw
    obtain ⟨φ, hφ, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := val_fld_1746 F C.field w O C.genus hO hgen hw
    have h_ne_zero_hyp_34 : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
    obtain ⟨G⟩ := h_step_hyp_46506 O C.field φ h_ne_zero_hyp_34
    obtain ⟨h_step_hyp_2004, hsmooth⟩ := h_eq_hyp_2758 O C.field φ G h_ne_zero_hyp_34
    obtain ⟨G', i', h_step_hyp_62988⟩ := h_le_hyp_14450 F C.field O φ G h_ne_zero_hyp_34
    obtain ⟨C', e, he, ⟨f⟩, -⟩ := val_fld_656 F C.field φ G' (h_step_hyp_36606 F C).1 hφ
    obtain ⟨e2, matrix_linear_eq_lem_6442⟩ := (h_step_hyp_41150 F C C').2 ⟨f.symm⟩
    refine ⟨G.X, G.t, CategoryStruct.comp e2.hom (CategoryStruct.comp e.hom i'),
      hsmooth (fun ψ hψ => (polynomial_rings_eq_of_mvpoly_poly_lem_560 ψ hψ).1), h_step_hyp_2004 (fun ψ hψ => (polynomial_rings_eq_of_mvpoly_poly_lem_560 ψ hψ).2), ?_⟩
    have sq : IsPullback (CategoryStruct.comp e2.hom e.hom) C.hom G'.t (CategoryStruct.id _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc, he, matrix_linear_eq_lem_6442]⟩
    simpa using sq.paste_horiz h_step_hyp_62988

end Arithmetic2.SmoothCurve
