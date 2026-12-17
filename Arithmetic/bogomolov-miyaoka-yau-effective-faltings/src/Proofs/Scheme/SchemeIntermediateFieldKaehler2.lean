import Proofs.Scheme.SchemeIntermediateFieldNumberField34

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

namespace SchemeIntermediateFieldNs8

theorem lift {X T : Scheme.{0}} (π : X ⟶ T) [IsProper π] {L : Type} [Field L] (O : ValuationSubring L)
    (p : Spec (.of L) ⟶ X) (t : Spec (.of O) ⟶ T) (h : p ≫ π = spec (algebraMap O L) ≫ t) :
    ∃ l : Spec (.of O) ⟶ X, spec (algebraMap O L) ≫ l = p ∧ l ≫ π = t := by
  let S : ValuativeCommSq π := { R := O, K := L, i₁ := p, i₂ := t, commSq := ⟨h⟩ }
  have h_step_9551 : ValuativeCriterion π := by
    have h : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) π := by
      rw [← IsProper.eq_valuativeCriterion]; infer_instance
    exact h.1.1.1
  obtain ⟨u⟩ := h_step_9551 S
  let M : S.commSq.LiftStruct := default
  exact ⟨M.l, M.fac_left, M.fac_right⟩

theorem aux_sym_3679 {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (O : ValuationSubring L)
    (l : Spec (.of O) ⟶ X) : aux_sym_7087 (spec (algebraMap O L) ≫ l) O (l (closedPoint O)) := by
  have aux_sym_2720 : aux_sym_234 (spec (algebraMap O L) ≫ l) ⤳ l (closedPoint O) := (specializes_closedPoint _).map l.continuous
  refine ⟨aux_sym_2720, ?_⟩
  rintro _ ⟨s, rfl⟩
  obtain ⟨U, hyU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  have hg : genericPoint X ∈ U := ((genericPoint_spec X).specializes (Set.mem_univ _)).mem_open U.2 hyU
  have hpU := aux_sym_2720.mem_open U.2 hyU
  have htop : (⊤ : (Spec (.of O)).Opens) ≤ l ⁻¹ᵁ U := (Scheme.preimage_eq_top_of_closedPoint_mem l hyU).ge
  refine ⟨((Scheme.ΓSpecIso (.of O)).hom (l.appLE U ⊤ htop a) : L), Subtype.property _, ?_⟩
  rw [AuxNs3434.alg_hom_lem_148 U hyU hg a, (aux_sym_6007.fld_782 X L _).2.1 U hg a _ hpU,
    ← ((aux_sym_6007.fld_1992 (Spec (.of O)) ⊤ L).1 _).2.2 X l U htop a _ trivial]
  refine ⟨trivial, ?_⟩
  have e := congrArg (fun k => k.hom (l.appLE U ⊤ htop a))
    (Scheme.germ_stalkClosedPointTo_Spec (R := .of O) (S := .of L) (CommRingCat.ofHom (algebraMap O L)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
  exact e

end SchemeIntermediateFieldNs8

theorem aux_lem_2207 (_h : AuxStruct126) : AuxNs4442 := by
  intro K L _ _ _ _ Φ d S W hW
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = (S.p ≫ Φ.π) ≫ Φ.b := ⟨_, Spec.map_preimage _⟩
  let c : ℚ →+* W := φ.hom.codRestrict W fun q => by rw [eq_ratCast]; exact hW q
  have hc : (algebraMap W K).comp c = φ.hom := rfl
  obtain ⟨t, ht, -⟩ := SchemeIntermediateFieldNs8.lift Φ.b W (S.p ≫ Φ.π) (spec c) (by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, CommRingCat.ofHom_hom, hφ])
  refine ⟨t (closedPoint W), fun U hU => ?_⟩
  let i : W →+* U := ((algebraMap K L).comp W.subtype).codRestrict U fun a => hU a a.2
  have hi : (algebraMap U L).comp i = (algebraMap K L).comp (algebraMap W K) := rfl
  obtain ⟨l, hl, hπ⟩ := SchemeIntermediateFieldNs8.lift Φ.π U S.q (spec i ≫ t) (by
    rw [S.base, ← ht, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hi])
  have e : Φ.π (l (closedPoint U)) = t (spec i (closedPoint U)) :=
    (Scheme.Hom.comp_apply l Φ.π _).symm.trans (hπ ▸ Scheme.Hom.comp_apply (spec i) t _)
  refine ⟨l (closedPoint U), hl ▸ SchemeIntermediateFieldNs8.aux_sym_3679 U l, ?_, fun aux_sym_1303 => ?_⟩
  · rw [e]
    exact (specializes_closedPoint _).map t.continuous
  · have : IsLocalHom (CommRingCat.ofHom i).hom := ⟨fun a h => by
      obtain ⟨u, hu⟩ := h.exists_right_inv
      have e : algebraMap K L a * u = 1 := congrArg Subtype.val hu
      have a0 : (a : K) ≠ 0 := fun z => by simp [z] at e
      have : algebraMap K L (a : K)⁻¹ ∈ U := by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]; exact u.2
      exact .of_mul_eq_one ⟨_, (aux_sym_1303 _).1 this⟩ (Subtype.ext (mul_inv_cancel₀ a0))⟩
    exact e.trans (congrArg t Spec_closedPoint)

end aux_sym_5167.AuxNs99.aux_sym_5586
