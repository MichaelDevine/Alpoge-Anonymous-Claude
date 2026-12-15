import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

namespace SchemesCurvesNs778

theorem lift {X T : Scheme.{0}} (π : X ⟶ T) [IsProper π] {L : Type} [Field L] (O : ValuationSubring L)
    (p : Spec (.of L) ⟶ X) (t : Spec (.of O) ⟶ T) (h : p ≫ π = spec (algebraMap O L) ≫ t) :
    ∃ l : Spec (.of O) ⟶ X, spec (algebraMap O L) ≫ l = p ∧ l ≫ π = t := by
  let S : ValuativeCommSq π := { R := O, K := L, i₁ := p, i₂ := t, commSq := ⟨h⟩ }
  have h_step_hyp_10878 : ValuativeCriterion π := by
    have h : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) π := by
      rw [← IsProper.eq_valuativeCriterion]; infer_instance
    exact h.1.1.1
  obtain ⟨u⟩ := h_step_hyp_10878 S
  let M : S.commSq.LiftStruct := default
  exact ⟨M.l, M.fac_left, M.fac_right⟩

theorem sum_ne_zero_of_abs_lem {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (O : ValuationSubring L)
    (l : Spec (.of O) ⟶ X) : MatrixLinearExpansionNs (spec (algebraMap O L) ≫ l) O (l (closedPoint O)) := by
  have mvpoly_poly_submodule_exists_lem_6 : sum_eq_lem_44 (spec (algebraMap O L) ≫ l) ⤳ l (closedPoint O) := (specializes_closedPoint _).map l.continuous
  refine ⟨mvpoly_poly_submodule_exists_lem_6, ?_⟩
  rintro _ ⟨s, rfl⟩
  obtain ⟨U, hyU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  have hg : genericPoint X ∈ U := ((genericPoint_spec X).specializes (Set.mem_univ _)).mem_open U.2 hyU
  have hpU := mvpoly_poly_submodule_exists_lem_6.mem_open U.2 hyU
  have htop : (⊤ : (Spec (.of O)).Opens) ≤ l ⁻¹ᵁ U := (Scheme.preimage_eq_top_of_closedPoint_mem l hyU).ge
  refine ⟨((Scheme.ΓSpecIso (.of O)).hom (l.appLE U ⊤ htop a) : L), Subtype.property _, ?_⟩
  rw [SchemesCurvesNs490.schemes_curves_eq_lem_2740 U hyU hg a, (core_arithmetic_eq_lem_13762.val_fld_1774 X L _).2.1 U hg a _ hpU,
    ← ((core_arithmetic_eq_lem_13762.val_fld_4532 (Spec (.of O)) ⊤ L).1 _).2.2 X l U htop a _ trivial]
  refine ⟨trivial, ?_⟩
  have e := congrArg (fun k => k.hom (l.appLE U ⊤ htop a))
    (Scheme.germ_stalkClosedPointTo_Spec (R := .of O) (S := .of L) (CommRingCat.ofHom (algebraMap O L)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
  exact e

end SchemesCurvesNs778

theorem schemes_curves_exists_lem_22 (_h : SchemesCurvesStruct90) : CoreArithmeticNs2600 := by
  intro K L _ _ _ _ Φ d S W hW
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = (S.p ≫ Φ.π) ≫ Φ.b := ⟨_, Spec.map_preimage _⟩
  let c : ℚ →+* W := φ.hom.codRestrict W fun q => by rw [eq_ratCast]; exact hW q
  have hc : (algebraMap W K).comp c = φ.hom := rfl
  obtain ⟨t, ht, -⟩ := SchemesCurvesNs778.lift Φ.b W (S.p ≫ Φ.π) (spec c) (by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, CommRingCat.ofHom_hom, hφ])
  refine ⟨t (closedPoint W), fun U hU => ?_⟩
  let i : W →+* U := ((algebraMap K L).comp W.subtype).codRestrict U fun a => hU a a.2
  have hi : (algebraMap U L).comp i = (algebraMap K L).comp (algebraMap W K) := rfl
  obtain ⟨l, hl, hπ⟩ := SchemesCurvesNs778.lift Φ.π U S.q (spec i ≫ t) (by
    rw [S.base, ← ht, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hi])
  have e : Φ.π (l (closedPoint U)) = t (spec i (closedPoint U)) :=
    (Scheme.Hom.comp_apply l Φ.π _).symm.trans (hπ ▸ Scheme.Hom.comp_apply (spec i) t _)
  refine ⟨l (closedPoint U), hl ▸ SchemesCurvesNs778.sum_ne_zero_of_abs_lem U l, ?_, fun matrixLinearDef_184 => ?_⟩
  · rw [e]
    exact (specializes_closedPoint _).map t.continuous
  · have : IsLocalHom (CommRingCat.ofHom i).hom := ⟨fun a h => by
      obtain ⟨u, hu⟩ := h.exists_right_inv
      have e : algebraMap K L a * u = 1 := congrArg Subtype.val hu
      have a0 : (a : K) ≠ 0 := fun z => by simp [z] at e
      have : algebraMap K L (a : K)⁻¹ ∈ U := by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]; exact u.2
      exact .of_mul_eq_one ⟨_, (matrixLinearDef_184 _).1 this⟩ (Subtype.ext (mul_inv_cancel₀ a0))⟩
    exact e.trans (congrArg t Spec_closedPoint)

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
