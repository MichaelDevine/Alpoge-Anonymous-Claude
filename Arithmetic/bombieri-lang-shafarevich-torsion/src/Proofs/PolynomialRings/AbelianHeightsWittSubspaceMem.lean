module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly688
public import Proofs.MatrixLinear.AbelianHeightsCardEq
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Cardinal

variable {g M : ℕ}

namespace PolynomialRingsNs1208

variable (P : PolynomialRingsNs1208 g M)

private theorem witt_subspace_mem_lem_424 (a : CoreArithmeticNs3768 g M) : wittSubspaceDef_198 M a ∈ matrixLinearDef_674 g M :=
  Subalgebra.mem_map.mpr ⟨matrixSumMatrixDef_10 M a, matrix_linear_mem_lem_1004 M a, rfl⟩

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_84 (p : MvPolynomial (CoreArithmeticNs3768 g M) ℤ) :
    eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M) p ∈ matrixLinearDef_674 g M := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p a hp => simpa using mul_mem hp (witt_subspace_mem_lem_424 a)

private theorem abs_eq_lem_1108 (i : P.WittSubspaceNs16) : IsIntegral (matrixLinearDef_674 g M) (P.wittSubspaceDef_824 i) := by
  cases i with
  | inl a => exact isIntegral_algebraMap (x := (⟨wittSubspaceDef_198 M a, witt_subspace_mem_lem_424 a⟩ : matrixLinearDef_674 g M))
  | inr y =>
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := P.integral y
    let φ := (eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M)).codRestrict (matrixLinearDef_674 g M)
      polynomial_rings_mem_of_mvpoly_poly_lem_84
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact polynomial_rings_eq_lem_1442

private theorem mvpoly_poly_abs_le_lem_42 (G : MvPolynomial P.WittSubspaceNs16 ℤ) : aeval P.wittSubspaceDef_824 G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

private theorem card_le_lem_520 : matrixLinearDef_674 g M ≤ P.ring := P.prop_fld_858

end PolynomialRingsNs1208

theorem PolynomialRingsNs1208.card_le_lem_30 (matrix_linear_mem_lem_1702 : IsCardLePred74 g M) (P : PolynomialRingsNs1208 g M) :
    Algebra.trdeg ℚ P.ring ≤ Fintype.card (matrixDef_596 g) := by
  set S := matrixLinearDef_674 g M
  have hSK : Function.Injective (IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)) :=
    IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  have hS : Algebra.trdeg ℚ S = Algebra.trdeg ℚ (IsAbsMemPred30 g M) :=
    (Subalgebra.equivMapOfInjective _ _ hSK).symm.trdeg_eq
  let _ : Algebra S P.ring := (Subalgebra.inclusion P.card_le_lem_520).toRingHom.toAlgebra
  have : IsScalarTower ℚ S P.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul S P.ring :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective _)
  let v : P.ring →ₐ[S] WittSubspaceStruct322 g := { P.ring.val.toRingHom with commutes' := fun _ => rfl }
  have : FaithfulSMul ℚ S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℚ S).injective
  have : Algebra.IsAlgebraic S P.ring := by
    refine ⟨fun x => (IsIntegral.isAlgebraic ?_)⟩
    refine (isIntegral_algHom_iff v Subtype.val_injective).mp ?_
    have hle : P.ring ≤ (integralClosure S (WittSubspaceStruct322 g)).restrictScalars ℚ :=
      Algebra.adjoin_le (Set.range_subset_iff.mpr P.abs_eq_lem_1108)
    exact hle x.2
  rw [← trdeg_add_eq ℚ S (A := P.ring), trdeg_eq_zero (R := S) (A := P.ring), add_zero, hS]
  exact matrix_linear_mem_lem_1702

theorem PolynomialRingsNs1208.mvpoly_poly_le_lem_284 (matrix_linear_mem_lem_1702 : IsCardLePred74 g M) (P : PolynomialRingsNs1208 g M) :
    Algebra.trdeg ℤ (MvPolynomial P.WittSubspaceNs16 ℤ ⧸ P.mvpolyPolyIdealDef_2) ≤ Fintype.card (matrixDef_596 g) := by
  refine (ciSup_le' fun s => ?_).trans (P.card_le_lem_30 matrix_linear_mem_lem_1702)
  let f : (MvPolynomial P.WittSubspaceNs16 ℤ ⧸ P.mvpolyPolyIdealDef_2) →ₐ[ℤ] WittSubspaceStruct322 g :=
    Ideal.kerLiftAlg (aeval P.wittSubspaceDef_824 : MvPolynomial P.WittSubspaceNs16 ℤ →ₐ[ℤ] WittSubspaceStruct322 g)
  have hfi : Function.Injective f := Ideal.kerLiftAlg_injective _
  let x : s.1 → MvPolynomial P.WittSubspaceNs16 ℤ ⧸ P.mvpolyPolyIdealDef_2 := Subtype.val
  have hf : AlgebraicIndependent ℤ (f ∘ x) := s.2.map' hfi
  have hmem : ∀ r, f r ∈ P.ring := by
    rintro ⟨G⟩
    exact P.mvpoly_poly_abs_le_lem_42 G
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hq : AlgebraicIndependent ℚ (f ∘ x) := hf.extendScalars ℚ
  exact (AlgebraicIndependent.of_comp P.ring.val
    (x := fun i : s.1 => (⟨f i, hmem i⟩ : P.ring)) hq).cardinalMk_le_trdeg

end Arithmetic2.AbelianHeights
