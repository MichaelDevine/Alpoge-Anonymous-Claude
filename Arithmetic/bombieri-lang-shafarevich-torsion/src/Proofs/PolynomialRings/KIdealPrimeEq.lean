import Proofs.CoreArithmetic.KCoreArithmeticStruct478
import Proofs.ArtinGalois.UniformBoundsSubmodule248

set_option autoImplicit false
noncomputable section
open IntermediateField Set UniformBounds MvPolynomial
open DynamicalSetting (ArtinGaloisStruct462)

namespace ProjectiveVarieties.K

theorem PolynomialRingsNs1308.ideal_prime_eq_zero_lem {F k E : Type} [Field F] [Field k] [Field E] [Algebra F k] [Algebra k E] [Algebra F E] [IsScalarTower F k E]
    (fg : ArtinGaloisNs F k) {n : ℕ} {O : ValuationSubring E} {u : Fin n → E} {i : Fin n} (h : IsMvpolyPolyValNeZeroPred k O u i) :
    ∃ (n' : ℕ) (u' : Fin n' → E) (i' : Fin n'), IsMvpolyPolyValNeZeroPred F O u' i' := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  have tb := artin_galois_prop_lem_1352 hs h.1
  let e := (Fintype.equivFin (s ⊕ Fin n)).symm
  refine ⟨_, _, e.symm (.inr i), tb.comp_equiv e, by simpa using h.2.1, fun P p0 v => ?_⟩
  let f : Fin (Fintype.card (s ⊕ Fin n)) → MvPolynomial (Fin n) k := fun j => (e j).elim (fun a => C a.1) X
  have ev : aeval (Sum.elim (algebraMap k E ∘ Subtype.val) u ∘ e) P = aeval u (bind₁ f (map (algebraMap F k) P)) := by
    rw [aeval_bind₁, aeval_map_algebraMap]
    refine congrArg (fun g => aeval g P) (_root_.funext fun j => ?_)
    simp only [f, Function.comp_apply]
    rcases e j with a | a <;> simp
  rw [ev]
  refine h.2.2 _ (fun z => p0 (algebraicIndependent_iff.1 (tb.comp_equiv e).1 P (by rw [ev, z, map_zero]))) fun m => v ?_
  obtain ⟨j, a, b⟩ := mem_vars_bind₁ _ _ m
  have : e j = .inr i := by
    simp only [f] at b
    revert b
    rcases e j with a | a <;> simp [eq_comm]
  rw [← this, Equiv.symm_apply_apply]
  exact vars_map _ _ a

theorem PolynomialRingsNs1308.ArtinGaloisStruct2 {F k : Type} [Field F] [Field k] [Algebra F k] (fg : ArtinGaloisNs F k) :
    ∃ (d : ℕ) (t : Fin d → k), IsTranscendenceBasis F t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  exact ⟨_, _, hs.comp_equiv (Fintype.equivFin s).symm⟩

theorem polynomial_rings_prop_lem_116 : CoreArithmeticStruct478 → WittSubspaceStruct246 → IsMvpolyPolySumNeZeroPred → IsMatrixExistsPred186 → ConvexMeasureNs280 → Count2 → WittSubspaceNs54 → CoreArithmeticNs102 → IsMatrixLinearEqPred248 → PlaquetteModels →
    IsMatrixLinearEqZeroPred30 → AbsStruct40 := by
  intro o core_arithmetic_eq_lem_16174 mvpolyPolyIdealDef_138 polynomial_rings_eq_lem_4466 matrix_linear_eq_lem_534 co cs re matrixLinearDef_962 matrixDetMatrixDef_20 matrix_linear_le_lem_368 k E _ _ _ _ n
  induction n using Nat.strong_induction_on generalizing k with | _ n ih => ?_
  intro q z D y μ polynomial_rings_iff_lem_218 IsNormAbsLtPred _ l m x π fg al h_eq_hyp_8246 tm
  refine (core_arithmetic_eq_lem_16174 k E n q z D y μ polynomial_rings_iff_lem_218 IsNormAbsLtPred l x al).elim id fun ⟨X, bu, h1, d0⟩ => False.elim ?_
  obtain ⟨r, η, c, ε, abelianHeightsDef_526, combinatoricsGraphDef_88, mvpoly_poly_le_of_submodule_lem⟩ := polynomial_rings_eq_lem_4466 k E n z D μ X polynomial_rings_iff_lem_218 bu d0 (mvpolyPolyIdealDef_138 k E n z D μ X polynomial_rings_iff_lem_218 bu l m x π h_eq_hyp_8246 tm (h1 ▸ one_pos))
  obtain ⟨Ω, w, D', kl, h_step_hyp_28236, ge, IsProdLePred14⟩ := cs k E n r z D η polynomial_rings_iff_lem_218 mvpoly_poly_le_of_submodule_lem.ind mvpoly_poly_le_of_submodule_lem.closed
    (co k E n r z D η polynomial_rings_iff_lem_218 mvpoly_poly_le_of_submodule_lem.ind mvpoly_poly_le_of_submodule_lem.closed (matrix_linear_eq_lem_534 k E n z D μ X polynomial_rings_iff_lem_218 bu r n η c ε z mvpoly_poly_le_of_submodule_lem))
  obtain ⟨m', π', p0, tm'⟩ := re k Ω E n r m z D w D' μ _ π polynomial_rings_iff_lem_218 IsProdLePred14 h_eq_hyp_8246 tm
  have := submoduleDef_248 k Ω
  let _ : Algebra ArtinGaloisStruct462 E := ((algebraMap k E).comp (algebraMap ArtinGaloisStruct462 k)).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 k E := .of_algebraMap_eq' rfl
  let _ : Algebra ArtinGaloisStruct462 Ω := ((algebraMap k Ω).comp (algebraMap ArtinGaloisStruct462 k)).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 k Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower ArtinGaloisStruct462 Ω E := .of_algebraMap_eq' rfl
  have le : ∀ S : Set E, adjoin k S ≤ (adjoin Ω S).restrictScalars k := fun S => adjoin_le_iff.2 (subset_adjoin Ω S)
  have h_step_hyp_18380 : IsAbsNeZeroPred10 Ω y μ := ⟨top_unique fun a _ => le _ (IsNormAbsLtPred.1.ge trivial), IsNormAbsLtPred.2⟩
  have h_step_hyp_47316 : Algebra.IsAlgebraic (adjoin Ω (range x)) E := ⟨fun a =>
    (al.isAlgebraic a).ringHom_of_comp_eq (IntermediateField.inclusion (le _)).toRingHom (RingHom.id E)
      (IntermediateField.inclusion_injective (le _)) rfl⟩
  have matrixMatrixDef_222 := ArtinGaloisNs.trans fg h_step_hyp_28236
  obtain ⟨s, t, hs⟩ := PolynomialRingsNs1308.ArtinGaloisStruct2 matrixMatrixDef_222
  obtain ⟨M, M0, l', b, γ, hγ, H⟩ := matrixDetMatrixDef_20 Ω E _ r q _ w D' y μ matrixMatrixDef_222 hs IsProdLePred14 ge h_step_hyp_18380
    (matrixLinearDef_962 Ω E r q w D' y μ IsProdLePred14 h_step_hyp_18380 l x h_step_hyp_47316 (ih r combinatoricsGraphDef_88 Ω q w D' y μ IsProdLePred14 h_step_hyp_18380 l m' x π' matrixMatrixDef_222 h_step_hyp_47316 p0 tm'))
  refine matrix_linear_le_lem_368 k E n z D μ X polynomial_rings_iff_lem_218 bu r η c ε Ω w D' abelianHeightsDef_526 mvpoly_poly_le_of_submodule_lem kl IsProdLePred14 ⟨M, M0, l', b, γ, hγ, fun s => (H s).imp fun G g =>
    ⟨g.1, g.2.1, fun O n u i hd => ?_⟩⟩
  obtain ⟨n', u', i', h⟩ := PolynomialRingsNs1308.ideal_prime_eq_zero_lem fg hd
  exact g.2.2 O n' u' i' h

end ProjectiveVarieties.K
