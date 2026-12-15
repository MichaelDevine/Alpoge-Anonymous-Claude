import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace SchemesCurvesNs490

open CategoryTheory AlgebraicGeometry IsLocalRing

lemma matrix_linear_mem_lem_1694 {L : Type} [Field L] (O : ValuationSubring L) (hO : ∀ n : ℕ, (n : L)⁻¹ ∈ O)
    (φ : ℚ →+* L) (q : ℚ) : φ q ∈ O := by
  rw [eq_ratCast, Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem O q.num) (hO q.den)

lemma schemes_curves_eq_lem_2740 {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) {y : X} (hy : y ∈ U)
    (hg : genericPoint X ∈ U) (a : Γ(X, U)) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy a) =
      X.presheaf.germ U _ hg a := by
  change (X.presheaf.germ U y hy ≫ X.presheaf.stalkSpecializes _) a = _
  rw [TopCat.Presheaf.germ_stalkSpecializes]

end SchemesCurvesNs490

open CategoryTheory AlgebraicGeometry IsLocalRing

theorem SchemesCurvesNs490 : IsCoreArithmeticEqPred2064 := by
  intro _ _ hV hS X _ b _ L _ p O hO
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = p ≫ b := ⟨_, Spec.map_preimage _⟩
  let c : ℚ →+* O := φ.hom.codRestrict O (SchemesCurvesNs490.matrix_linear_mem_lem_1694 O hO φ.hom)
  have hc : (algebraMap O L).comp c = φ.hom := rfl
  let S : ValuativeCommSq b :=
    { R := O, K := L, i₁ := p, i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, CommRingCat.ofHom_hom, hφ]⟩ }
  have h_step_hyp_10878 : ValuativeCriterion b := by
    have h :
        (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) b := by
      rw [← IsProper.eq_valuativeCriterion]; infer_instance
    exact h.1.1.1
  obtain ⟨u⟩ := h_step_hyp_10878 S
  let M : S.commSq.LiftStruct := default
  have hp : Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ M.l = p := M.fac_left
  have mvpoly_poly_submodule_exists_lem_6 : sum_eq_lem_44 p ⤳ M.l (closedPoint O) := by
    rw [← hp]
    exact (specializes_closedPoint _).map M.l.continuous
  refine ⟨M.l (closedPoint O), mvpoly_poly_submodule_exists_lem_6, ?_⟩
  rintro _ ⟨s, rfl⟩
  obtain ⟨U, hyU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  have hg : genericPoint X ∈ U :=
    ((genericPoint_spec X).specializes (Set.mem_univ _)).mem_open U.2 hyU
  have hpU : sum_eq_lem_44 p ∈ U := mvpoly_poly_submodule_exists_lem_6.mem_open U.2 hyU
  have htop : (⊤ : (Spec (.of O)).Opens) ≤ M.l ⁻¹ᵁ U :=
    (Scheme.preimage_eq_top_of_closedPoint_mem M.l hyU).ge
  refine ⟨((Scheme.ΓSpecIso (.of O)).hom (M.l.appLE U ⊤ htop a) : L), Subtype.property _, ?_⟩
  rw [SchemesCurvesNs490.schemes_curves_eq_lem_2740 U hyU hg a, (hV X L p).2.1 U hg a _ hpU, ← hp,
    ← ((hS (Spec (.of O)) ⊤ L).1 _).2.2 X M.l U htop a _ trivial]
  refine ⟨trivial, ?_⟩
  have e := congrArg (fun k => k.hom (M.l.appLE U ⊤ htop a))
    (Scheme.germ_stalkClosedPointTo_Spec (R := .of O) (S := .of L)
      (CommRingCat.ofHom (algebraMap O L)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
  exact e

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
