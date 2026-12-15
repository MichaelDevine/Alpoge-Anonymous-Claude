import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.MatrixLinear.WWittSubspaceLe

set_option autoImplicit false
namespace UniformPoints2.MatrixLinearNs1392.W
open MvPolynomial IntermediateField Set
theorem abelian_heights_le_lem_94 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2) (deriv_sum_eq_of_coeff_lem : UniformBounds.IsAnalyticDerivExistsPred) : UniformPoints2.W.IsAbsExistsPred366 := by
  intro k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 ι _ x top s y i _ rel sub
  have poly := fun (tb : IsTranscendenceBasis k y) θ (m : θ ∈ Submodule.span k (range x)) => (rel (Fintype.card (Option σ)) (by
      choose J matrix_eq_zero_lem_168 using range_subset_iff.1 sub
      rw [Fintype.card_option]
      exact Nat.succ_le_succ (Fintype.card_le_of_injective J fun a b e => tb.1.injective ((matrix_eq_zero_lem_168 a).symm.trans ((congrArg x e).trans (matrix_eq_zero_lem_168 b)))))
    ((fun o : Option σ => o.elim θ y) ∘ (Fintype.equivFin _).symm) (fun j => by
      rw [Function.comp_apply]
      cases (Fintype.equivFin (Option σ)).symm j with
      | none => exact m
      | some a => exact Submodule.subset_span (sub ⟨a, rfl⟩))
    fun q => (AlgebraicIndependent.option_iff.1 ((algebraicIndependent_equiv _).1 q)).2 (tb.isAlgebraic.1 θ)).elim fun A h =>
      opt (A := rename (Fintype.equivFin (Option σ)).symm A) (s := s) (θ := θ) (y := y) ((map_ne_zero_iff _ (rename_injective _ (Equiv.injective _))).2 h.1)
        ((totalDegree_rename_le _ _).trans h.2.1) ((aeval_rename _ _ _).trans h.2.2)
  refine ⟨?_, fun O π d u => ?_⟩
  · rcases eq_empty_or_nonempty {O | UniformBounds.IsMvpolyPolyValNeZeroPred k O y i} with e | ⟨O, d⟩
    · simp [e]
    obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
    exact (card_le_of_mvpoly_poly_lem_20 fun O d => (polynomial_rings_eq_zero_of_inj_lem_4 k K fg σ O y i d).1.imp fun _ h => h.2).trans (Nat.cast_le.2 l)
  obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
  have primeDef_258 := IsArtinGaloisLtPred2 d u l
  have mvpoly_poly_eq_lem_1986 : ∀ p ≠ (0 : MvPolynomial σ k), ∀ n, p.totalDegree ≤ n → O.valuation π ^ (s * n) ≤ O.valuation (aeval y p) := fun p p0 n h => by
    obtain ⟨a, la, e⟩ := nat_deg_exists_lem y i _ p p0 (Nat.lt_succ_self _)
    rw [e O d, pow_mul]
    exact (pow_le_pow_left' primeDef_258 n).trans (pow_le_pow_right_of_le_one' d.2.1.le (la.trans h))
  refine ⟨fun p p0 => mvpoly_poly_eq_lem_1986 p p0 _ le_rfl, fun a a0 => (le_total 1 (O.valuation (x a))).elim (pow_le_one' u.2.1.le _).trans fun q => ?_, fun w hw => ?_⟩
  · obtain ⟨Q, CoreArithmeticNs3418, -, c, e⟩ := poly d.1 _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨m, n, t, m0, -, t0, -, e⟩ := IsCoreArithmeticEqPred2 O d.1.1 CoreArithmeticNs3418 a0 e
    exact (mvpoly_poly_eq_lem_1986 _ m0 s (c m)).trans (e.le.trans ((mul_le_of_le_one_left' (witt_subspace_le_of_fin_place_ideal_lem_2 d _)).trans ((pow_le_pow_right_of_le_one' q t0).trans_eq (pow_one _))))
  · obtain ⟨IsConvexMeasureLePred102, -, -, up, -⟩ := val_abs_ne_zero_lem_4 k K fg σ O y i d
    obtain ⟨-, D', f', c, abs_ne_zero_lem_140⟩ := CoreArithmeticNs510.matrix_linear_eq_lem_7804 matrixLinearDef_1116 deriv_sum_eq_of_coeff_lem polynomial_rings_iff_lem_218 (up π u) (by rwa [Function.update_self])
    have e := CoreArithmeticNs510.matrix_eq_lem_724 f'.dual i (y i)
    rw [Function.update_idem, Function.update_eq_self] at e
    have a := (O.valuation_le_one_iff _).2 (CoreArithmeticNs510.suppSumDef (D := D') w 1 fun a b => (one_mul (D' a (w b))).symm ▸ abs_ne_zero_lem_140 a _ (hw b))
    have b := CoreArithmeticNs510.drop IsConvexMeasureLePred102.2 (abs_ne_zero_lem_140 i) u (by simpa using f'.dual i i) ((pow_le_pow_right_of_le_one' u.2.1.le s.le_succ).trans primeDef_258) d.2.1
    simp only [Pi.one_apply, Finset.prod_const_one, one_mul] at a
    rw [c w, c y, e, map_mul, map_mul, map_mul, map_pow, mul_left_comm]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' a).trans b)
end UniformPoints2.MatrixLinearNs1392.W
