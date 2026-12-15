import Proofs.PolynomialRings.EMatrixLinearNs466
set_option autoImplicit false

namespace ProjectiveVarieties.C.CoreArithmeticNs1796
open MvPolynomial SmoothHypersurfaces Set IntermediateField
variable {N n d a b : ℕ} {K R R' : Type} [Field K] [Field R] [Field R'] [Algebra K R] [Algebra K R'] {I : Ideal (CombinatoricsGraphNs8 N K)}

theorem mvpoly_poly_exists_lem_76 (h : ∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) : ∃ (J : Type) (_ : Fintype J) (G : J → CombinatoricsGraphNs8 N K), (∀ j, (G j).IsHomogeneous d) ∧ IsAbsExistsPred10 (gen G) = I := by
  obtain ⟨s, p, q⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}))
  refine ⟨s, inferInstance, Subtype.val, fun j => (p j.2).2, Ideal.ext fun f => Iff.trans ?_ (h f).symm⟩
  rw [show gen (Subtype.val : s → CombinatoricsGraphNs8 N K) = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} from (congrArg Ideal.span Subtype.range_coe).trans q.symm]
  rfl
variable [CharZero K]
theorem mvpoly_poly_eq_lem_4 (sub : UniformBounds.IsMatrixLinearEqPred912) (e : R ≃ₐ[K] R') (h : GT.GeneralType K R) (f : UniformBounds.ArtinGaloisNs K R') : GT.GeneralType K R' :=
  sub K K R' R e h f ⟨fun y => isAlgebraic_algebraMap (⟨y, subset_adjoin K _ (e.surjective y)⟩ : adjoin K (range (e : R →ₐ[K] R')))⟩
theorem IsConvexMeasureExistsPred2 (o : CoreArithmeticNs14) (combinatorics_graph_eq_lem_5482 : MvpolyPolyCoeffStruct) (fr : IsArtinGaloisLtPred80) (a0 : 0 < a) (matrix_linear_eq_lem_4104 : 0 < b) {J : Type} [Fintype J] {G : J → CombinatoricsGraphNs8 N K} (h : ∀ j, (G j).IsHomogeneous d) (M : IsModel n d a b (IsAbsExistsPred10 (gen G))) :
    (∃ l, X l ∉ IsAbsExistsPred10 (gen G)) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R), (ArtinGaloisNs1996 G x ∧ adjoin K {w | ∃ i j, w = x i / x j} = ⊤) ∧ GT.GeneralType K R := by
  obtain ⟨R, _, _, l, S, x, D, p⟩ := combinatorics_graph_eq_lem_5482 N n d a b K J G h M
  obtain ⟨e, γ, c⟩ := M.canonical
  exact ⟨⟨l, fun m => one_ne_zero (((aeval_X x l).trans p.one).symm.trans ((p.generic.2 _ 1 (isHomogeneous_X K l)).1 m))⟩, R, inferInstance, inferInstance, x,
    ⟨p.generic, top_le_iff.1 (p.top.ge.trans (adjoin.mono K _ _ (range_subset_iff.2 fun i => ⟨i, l, by rw [p.one, div_one]⟩)))⟩,
    (fr N n d K R J G l S x D h p a b e γ (((o.sat N K _).2.2.2.2.2.1 n a b e γ).1 c)).2 a0 matrix_linear_eq_lem_4104⟩
end ProjectiveVarieties.C.CoreArithmeticNs1796
