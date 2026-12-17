module
public import Proofs.General.AuxDefs20
public import Proofs.Submodule.FinrankSubmoduleLinIndep3
public import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndepIff

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal
open IntermediateField
open AuxNs1694 (auxDef_207 aux_injective_lem_51 aux_lem_25788)
open scoped TensorProduct

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 Ω]
  {a : F →ₐ[aux_sym_7787] Ω} {b : E →ₐ[aux_sym_7787] Ω}

private theorem aux_iff_lem_735 : ringHomAlgHomDef_68 a b ↔ AuxNs412 a b ∧ adjoin aux_sym_7787 (Set.range a ∪ Set.range b) = ⊤ := by
  have e : (algebraMap aux_sym_7787 F).toAlgebra = ‹Algebra aux_sym_7787 F› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [ringHomAlgHomDef_68, IsCompositumInternal, and_iff_right (a.comp_algebraMap.trans b.comp_algebraMap.symm), e]
  refine and_congr .rfl ?_
  rw [← toSubfield_inj, adjoin_toSubfield, Set.union_eq_self_of_subset_left (s := Set.range (algebraMap aux_sym_7787 Ω))
    (by rintro _ ⟨c, rfl⟩; exact .inl ⟨_, a.commutes c⟩), Set.union_comm]
  rfl

private theorem aux_lem_4413 (h : AuxNs412 a b) : ∃ (L : IntermediateField aux_sym_7787 Ω) (a' : F →ₐ[aux_sym_7787] L)
    (b' : E →ₐ[aux_sym_7787] L), ringHomAlgHomDef_68 a' b' ∧ L.val.comp a' = a ∧ L.val.comp b' = b := by
  let L := adjoin aux_sym_7787 (Set.range a ∪ Set.range b)
  refine ⟨L, a.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩),
    b.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩), aux_iff_lem_735.2 ⟨.aux_lem_51 L.val h, ?_⟩, rfl, rfl⟩
  apply lift_injective
  rw [lift_adjoin, lift_top, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  rfl

private theorem alg_hom_eq_lem_17 [IsAlgClosed Ω] {g : ℕ} {T : Fin g → F} {t : Fin g → Ω} (hT : AuxNs146 aux_sym_7787 T)
    (ht : AlgebraicIndependent aux_sym_7787 t) : ∃ a : F →ₐ[aux_sym_7787] Ω, a ∘ T = t := by
  let P := MvPolynomial (Fin g) aux_sym_7787
  let _ : Algebra P F := (MvPolynomial.aeval T : P →ₐ[aux_sym_7787] F).toRingHom.toAlgebra
  let _ : Algebra P Ω := (MvPolynomial.aeval t : P →ₐ[aux_sym_7787] Ω).toRingHom.toAlgebra
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective _ _).2 hT.1
  have : FaithfulSMul P Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 ht
  have := hT.2
  have : Algebra.IsAlgebraic P F :=
    have := isAlgebraic_adjoin_iff_top.1 (inferInstance : Algebra.IsAlgebraic (adjoin aux_sym_7787 (Set.range T)) F)
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (hT.1.aevalEquiv : P →+* Algebra.adjoin aux_sym_7787 (Set.range T))
      (RingHom.id F) hT.1.aevalEquiv.surjective Function.injective_id (RingHom.ext fun _ => rfl)
  let l : F →ₐ[P] Ω := IsAlgClosed.lift
  have key : ∀ p : P, l (MvPolynomial.aeval T p) = MvPolynomial.aeval t p := l.commutes
  exact ⟨⟨l, fun c => by simpa [P] using key (MvPolynomial.C c)⟩, funext fun i => by simpa [P] using key (.X i)⟩

public theorem aux_lem_19119 : auxDef_7698 := by
  intro _ hD F E _ _ _ _
  refine ⟨fun g T hT => ?_, fun Ω _ _ a b => ⟨fun h => ?_, aux_iff_lem_735, fun Φ _ _ i₁ i₂ p h => ?_⟩⟩
  · let R := FractionRing (MvPolynomial (Fin g) E)
    let Ω := AlgebraicClosure R
    have ind := ((MvPolynomial.algebraicIndependent_X (Fin g) E).map' (f := IsScalarTower.toAlgHom E _ R)
      (IsFractionRing.injective _ R)).map' (f := IsScalarTower.toAlgHom E R Ω) (algebraMap R Ω).injective
    obtain ⟨a, aux_sym_6784⟩ := alg_hom_eq_lem_17 hT (ind.restrictScalars (algebraMap aux_sym_7787 E).injective)
    have := hT.2
    obtain ⟨L, a', b', p, -⟩ := aux_lem_4413 (a := a) (b := IsScalarTower.toAlgHom aux_sym_7787 E Ω)
      (lin_indep_sum_iff_of_alg_hom_lem.2 fun n x hx y e => Fintype.linearIndependent_iff.1
        (hD aux_sym_7787 F E Ω a g T inferInstance (aux_sym_6784 ▸ ind) n x hx) y (by simpa [Algebra.smul_def] using e))
    exact ⟨L, _, _, a', b', p⟩
  · obtain ⟨L, a, b, p, rfl, rfl⟩ := aux_lem_4413 h
    exact lin_indep_sum_iff_of_alg_hom_lem.2 fun n x hx y e => lin_indep_sum_iff_of_alg_hom_lem.1
      (aux_iff_lem_735.1 (AuxNs5058.aux_lem_31934 _ _ _ _ _ _ _ _ p)).1 n x hx y (L.val.injective (by simpa using e))
  · obtain ⟨L, a, b, p', rfl, rfl⟩ := aux_lem_4413 h
    have hμ := aux_injective_lem_51 i₁ i₂ p
    let _ : Algebra (F ⊗[aux_sym_7787] E) Φ := (auxDef_207 i₁ i₂).toRingHom.toAlgebra
    have : IsScalarTower aux_sym_7787 (F ⊗[aux_sym_7787] E) Φ := .of_algebraMap_eq fun c => ((auxDef_207 i₁ i₂).commutes c).symm
    have : IsDomain (F ⊗[aux_sym_7787] E) := hμ.isDomain (auxDef_207 i₁ i₂).toRingHom
    have : FaithfulSMul (F ⊗[aux_sym_7787] E) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hμ
    have : IsFractionRing (F ⊗[aux_sym_7787] E) Φ := .of_field (R := _) (K := Φ) (aux_lem_25788 i₁ i₂ p)
    have key : ∀ t, IsFractionRing.liftAlgHom (K := Φ) (aux_injective_lem_51 a b p') (auxDef_207 i₁ i₂ t) = auxDef_207 a b t :=
      fun t => IsFractionRing.lift_algebraMap (aux_injective_lem_51 a b p') t
    exact ⟨L.val.comp (IsFractionRing.liftAlgHom (aux_injective_lem_51 a b p')),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (x ⊗ₜ 1)),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (1 ⊗ₜ x))⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104
