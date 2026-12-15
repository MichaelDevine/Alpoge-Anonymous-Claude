import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.CoreArithmetic.CoreArithmeticNs2622FinrankExistsCard
import Proofs.ComplexAnalytic.KAnalyticEqDiff
import Proofs.ComplexAnalytic.KAnalyticEqDiff
import Proofs.WittSubspace.TWittSubspace234
import Proofs.CoreArithmetic.CoreArithmeticNs896ArtinGaloisNs394
set_option autoImplicit false

theorem CanonicalHeights.P.core_arithmetic_eq_lem_976 : CanonicalHeights.IsMatrixLinearMemPred22 := by
  intro h e W c ε θ finrankDef_12 T _ x τ ρ P
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := CanonicalHeights.P.CoreArithmeticNs2622.matrix_linear_prop_of_matrix_lem e (F := CoreArithmeticNs1168.K.suppCoeffDef 4 W)
    (continuous_pi fun b => (CoreArithmeticNs1168.K.ComplexAnalyticNs154.cont_eq_lem_16 (CoreArithmeticNs1168.K.ComplexAnalyticNs154.mvpoly_poly_eq_lem_4 finrankDef_12.sg (CoreArithmeticNs1168.K.MatrixLinearNs1282.artin_galois_prop_lem_1672 finrankDef_12.sg) (CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2 b))).comp (continuous_const_smul _)) (SchemesCurvesNs286.T.witt_subspace_eq_lem_3548 finrankDef_12.sg).ne (r := PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem)
    (CanonicalHeights.P.CoreArithmeticNs2622.den (Fin h)) (fun a b => ⟨Prod.ext (funext fun i => Rat.cast_add _ _) (funext fun i => Rat.cast_add _ _),
      Prod.ext (funext fun i => Rat.cast_sub _ _) (funext fun i => Rat.cast_sub _ _)⟩) (fun t v => ρ t = v)
    (fun t => (QuotientAddGroup.mk_surjective (ρ t)).imp fun _ k => k.symm)
    (fun a b v v' p q => ⟨(map_add ρ a b).trans (congrArg₂ (· + ·) p q), (map_sub ρ a b).trans (congrArg₂ (· - ·) p q)⟩) P.val
    (fun a b v v' s p q k => P.inj (by
      obtain ⟨l, rfl⟩ := SchemesCurvesNs286.T.SchemesCurvesNs448.inj finrankDef_12.sg k
      exact (p.trans (QuotientAddGroup.mk_add_of_mem _ (AddSubgroup.subset_closure ⟨l, rfl⟩))).trans q.symm)) P.tor
    (ξ := PolynomialRingsNs410.polynomialRingsDef_1212 4 ε θ) (c := c) fun a => funext (CoreArithmeticNs1650.CoreArithmeticNs896.core_arithmetic_eq_lem_1276 finrankDef_12 a)
  have k : ∀ (L : CanonicalHeights.CoreArithmeticNs1810 (CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin h) 4)) y y', CanonicalHeights.schemes_curves_eq_lem_2 L y y' = fun q => ∑ w, L q w * ((∏ i, y (w.1 i)) * ∏ i, y' (w.2 i)) := fun L y y' => funext fun q => by
    simp only [CanonicalHeights.schemes_curves_eq_lem_2, Matrix.mulVec, dotProduct, CanonicalHeights.sum_iff_lem_44, CanonicalHeights.prod_eq_lem_2]
  refine ⟨a1, a2, fun b n p t => a3 b n p fun a => t _ ⟨a, rfl⟩, fun L t => ⟨polynomial_rings_le_lem_1128, fun a b => ?_⟩⟩
  rw [k]
  exact polynomial_rings_le_lem_1056 L (fun a b => congrFun ((k L _ _).symm.trans (t a b))) a b
