import Proofs.Scheme.SchemeIntermediateFieldNumberField34

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

namespace SchemeIntermediateFieldNs2

theorem aux_eq_lem_8915 {K : Type} [Field K] {C : AuxNs2369 K} {x y : C.AuxStruct13} (h : x.aux_decl_415 = y.aux_decl_415) : x = y := by
  obtain ⟨e, he⟩ := aux_sym_6007.aux_sym_10606 K C
  refine e.injective (Subtype.ext (ValuationSubring.toSubring_injective ?_))
  rw [he, he, h]

theorem aux_decl_226 {X : Scheme.{0}} [IsIntegral X] {E K : Type} [Field E] [Field K] (σ : E →+* K) {n : ℕ}
    {q : Spec (.of E) ⟶ X} {s : Fin n → X.functionField} {a : Fin n → E} (h : auxDef_197 q s a) :
    auxDef_197 (spec σ ≫ q) s (σ ∘ a) := by
  obtain ⟨a0, u, hu⟩ := h
  refine ⟨fun e => a0 (funext fun i => σ.injective ((congrFun e i).trans (map_zero σ).symm)), u, fun i => ?_⟩
  exact (((aux_sym_6007.fld_782 X E q).2.2 K σ).2 _ _).2 ⟨_, hu i, rfl⟩

end SchemeIntermediateFieldNs2
open SchemeIntermediateFieldNs2

theorem aux_lem_31103 (_h : AuxStruct149) : AuxNs95 := by
  intro Φ m F K _ _ _ _ _ _ P w C p x ⟨E, _, _, _, σ, t, i, a, b, hi, aux_sym_5944, ha, hb, hw⟩ hp hx
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have e : spec (algebraMap F K) = spec (algebraMap E K) ≫ spec (algebraMap F E) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact ψ.comp_algebraMap.symm
  have hp' : IsPullback p C.hom P.C.hom (spec (algebraMap E K) ≫ spec (algebraMap F E)) := e ▸ hp
  obtain ⟨j, hj, jp⟩ : ∃ j : C.X ⟶ σ.C.X, IsPullback j C.hom σ.C.hom (spec (algebraMap E K)) ∧ j ≫ σ.p = p :=
    ⟨_, hp'.of_right' σ.change, IsPullback.lift_fst _ _ _ _⟩
  have jp' : ∀ z, σ.p (j z) = p z := fun z => by rw [← jp, Scheme.Hom.comp_apply]
  obtain ⟨-, c, hc, -⟩ := (aux_sym_6007.aux_sym_9413 F K P.C).2 C p hp
  have one : ∀ y : C.AuxStruct13, p y.aux_decl_415 = P.x.aux_decl_415 → y = c P.x := fun y hy =>
    aux_eq_lem_8915 (show y.aux_decl_415 ∈ ({(c P.x).aux_decl_415} : Set C.X) from hc P.x ▸ hy)
  have ex : x = AuxNs1681.schemeAlgHomDef_4 hj σ.x := (one x hx).trans (one _ (by
    rw [← jp', AuxNs1681.eq_of_scheme_alg_hom_lem_5 hj, σ.point])).symm
  have xj : x.1 ≫ j ≫ i = spec (algebraMap E K) ≫ σ.x.1 ≫ i := by
    rw [← Category.assoc, ← Category.assoc, ex]
    congr 1
    exact hj.lift_fst _ _ _
  refine ⟨_, j ≫ i, hj.paste_horiz hi, ?_, E, inferInstance, inferInstance, algebraMap E K, a, b, ?_, ?_, hw⟩
  · ext z
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, aux_sym_5944, Set.mem_preimage, jp', Set.mem_preimage]
  · exact xj ▸ aux_decl_226 _ ha
  · exact xj ▸ aux_decl_226 _ hb

end aux_sym_5167.AuxNs99.aux_sym_5586
