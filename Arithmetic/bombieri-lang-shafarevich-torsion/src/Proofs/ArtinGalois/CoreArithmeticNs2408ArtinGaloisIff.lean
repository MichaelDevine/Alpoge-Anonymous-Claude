module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.MatrixLinear.DualMatrixLinearEqPart2
public import Proofs.PolynomialRings.CoreArithmeticNs2408SumEqZero

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal
open IntermediateField
open MatrixLinearNs658 (injDef_4 inj_eq_lem_66 mvpoly_poly_eq_lem_2038)
open scoped TensorProduct

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 Ω]
  {a : F →ₐ[ArtinGaloisStruct462] Ω} {b : E →ₐ[ArtinGaloisStruct462] Ω}

private theorem artin_galois_iff_lem_268 : IsArtinGaloisPropPred150 a b ↔ PolynomialRingsNs102 a b ∧ adjoin ArtinGaloisStruct462 (Set.range a ∪ Set.range b) = ⊤ := by
  have e : (algebraMap ArtinGaloisStruct462 F).toAlgebra = ‹Algebra ArtinGaloisStruct462 F› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [IsArtinGaloisPropPred150, IsCompositum, and_iff_right (a.comp_algebraMap.trans b.comp_algebraMap.symm), e]
  refine and_congr .rfl ?_
  rw [← toSubfield_inj, adjoin_toSubfield, Set.union_eq_self_of_subset_left (s := Set.range (algebraMap ArtinGaloisStruct462 Ω))
    (by rintro _ ⟨c, rfl⟩; exact .inl ⟨_, a.commutes c⟩), Set.union_comm]
  rfl

private theorem artin_galois_exists_lem_132 (h : PolynomialRingsNs102 a b) : ∃ (L : IntermediateField ArtinGaloisStruct462 Ω) (a' : F →ₐ[ArtinGaloisStruct462] L)
    (b' : E →ₐ[ArtinGaloisStruct462] L), IsArtinGaloisPropPred150 a' b' ∧ L.val.comp a' = a ∧ L.val.comp b' = b := by
  let L := adjoin ArtinGaloisStruct462 (Set.range a ∪ Set.range b)
  refine ⟨L, a.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩),
    b.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩), artin_galois_iff_lem_268.2 ⟨.matrix_linear_prop_of_mvpoly_poly_lem L.val h, ?_⟩, rfl, rfl⟩
  apply lift_injective
  rw [lift_adjoin, lift_top, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  rfl

private theorem matrix_linear_eq_of_mvpoly_poly_lem_40 [IsAlgClosed Ω] {g : ℕ} {T : Fin g → F} {t : Fin g → Ω} (hT : LinearRecurrenceNs4 ArtinGaloisStruct462 T)
    (ht : AlgebraicIndependent ArtinGaloisStruct462 t) : ∃ a : F →ₐ[ArtinGaloisStruct462] Ω, a ∘ T = t := by
  let P := MvPolynomial (Fin g) ArtinGaloisStruct462
  let _ : Algebra P F := (MvPolynomial.aeval T : P →ₐ[ArtinGaloisStruct462] F).toRingHom.toAlgebra
  let _ : Algebra P Ω := (MvPolynomial.aeval t : P →ₐ[ArtinGaloisStruct462] Ω).toRingHom.toAlgebra
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective _ _).2 hT.1
  have : FaithfulSMul P Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 ht
  have := hT.2
  have : Algebra.IsAlgebraic P F :=
    have := isAlgebraic_adjoin_iff_top.1 (inferInstance : Algebra.IsAlgebraic (adjoin ArtinGaloisStruct462 (Set.range T)) F)
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (hT.1.aevalEquiv : P →+* Algebra.adjoin ArtinGaloisStruct462 (Set.range T))
      (RingHom.id F) hT.1.aevalEquiv.surjective Function.injective_id (RingHom.ext fun _ => rfl)
  let l : F →ₐ[P] Ω := IsAlgClosed.lift
  have key : ∀ p : P, l (MvPolynomial.aeval T p) = MvPolynomial.aeval t p := l.commutes
  exact ⟨⟨l, fun c => by simpa [P] using key (MvPolynomial.C c)⟩, funext fun i => by simpa [P] using key (.X i)⟩

public theorem artin_galois_eq_lem_5956 : IsCoreArithmeticEqPred1654 := by
  intro _ hD F E _ _ _ _
  refine ⟨fun g T hT => ?_, fun Ω _ _ a b => ⟨fun h => ?_, artin_galois_iff_lem_268, fun Φ _ _ i₁ i₂ p h => ?_⟩⟩
  · let R := FractionRing (MvPolynomial (Fin g) E)
    let Ω := AlgebraicClosure R
    have ind := ((MvPolynomial.algebraicIndependent_X (Fin g) E).map' (f := IsScalarTower.toAlgHom E _ R)
      (IsFractionRing.injective _ R)).map' (f := IsScalarTower.toAlgHom E R Ω) (algebraMap R Ω).injective
    obtain ⟨a, sum_mem_lem_1264⟩ := matrix_linear_eq_of_mvpoly_poly_lem_40 hT (ind.restrictScalars (algebraMap ArtinGaloisStruct462 E).injective)
    have := hT.2
    obtain ⟨L, a', b', p, -⟩ := artin_galois_exists_lem_132 (a := a) (b := IsScalarTower.toAlgHom ArtinGaloisStruct462 E Ω)
      (sum_eq_zero_of_lin_indep_lem.2 fun n x hx y e => Fintype.linearIndependent_iff.1
        (hD ArtinGaloisStruct462 F E Ω a g T inferInstance (sum_mem_lem_1264 ▸ ind) n x hx) y (by simpa [Algebra.smul_def] using e))
    exact ⟨L, _, _, a', b', p⟩
  · obtain ⟨L, a, b, p, rfl, rfl⟩ := artin_galois_exists_lem_132 h
    exact sum_eq_zero_of_lin_indep_lem.2 fun n x hx y e => sum_eq_zero_of_lin_indep_lem.1
      (artin_galois_iff_lem_268.1 (MatrixLinearNs2070.matrix_linear_eq_lem_13442 _ _ _ _ _ _ _ _ p)).1 n x hx y (L.val.injective (by simpa using e))
  · obtain ⟨L, a, b, p', rfl, rfl⟩ := artin_galois_exists_lem_132 h
    have hμ := inj_eq_lem_66 i₁ i₂ p
    let _ : Algebra (F ⊗[ArtinGaloisStruct462] E) Φ := (injDef_4 i₁ i₂).toRingHom.toAlgebra
    have : IsScalarTower ArtinGaloisStruct462 (F ⊗[ArtinGaloisStruct462] E) Φ := .of_algebraMap_eq fun c => ((injDef_4 i₁ i₂).commutes c).symm
    have : IsDomain (F ⊗[ArtinGaloisStruct462] E) := hμ.isDomain (injDef_4 i₁ i₂).toRingHom
    have : FaithfulSMul (F ⊗[ArtinGaloisStruct462] E) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hμ
    have : IsFractionRing (F ⊗[ArtinGaloisStruct462] E) Φ := .of_field (R := _) (K := Φ) (mvpoly_poly_eq_lem_2038 i₁ i₂ p)
    have key : ∀ t, IsFractionRing.liftAlgHom (K := Φ) (inj_eq_lem_66 a b p') (injDef_4 i₁ i₂ t) = injDef_4 a b t :=
      fun t => IsFractionRing.lift_algebraMap (inj_eq_lem_66 a b p') t
    exact ⟨L.val.comp (IsFractionRing.liftAlgHom (inj_eq_lem_66 a b p')),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (x ⊗ₜ 1)),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (1 ⊗ₜ x))⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
