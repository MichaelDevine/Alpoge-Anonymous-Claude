import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.MatrixLinear.MatrixLinearNs2192MatrixExists118
import Proofs.WittSubspace.TPow
import Proofs.WittSubspace.TWittSubspace234
set_option autoImplicit false

open SchemesCurvesNs286.T CoreArithmeticNs1168.K Matrix
theorem CanonicalHeights.P.core_arithmetic_eq_lem_3772 : CanonicalHeights.IsMatrixExistsPred140 := by
  intro g h Λ W N s hl
  obtain ⟨H, hH, k⟩ := CanonicalHeights.P.MatrixLinearNs2192.core_arithmetic_ne_zero_lem_536 s.1 s.2
  replace k (a b) : (coreArithmeticDef_20 H (convex_measure_exists_lem_240 W a) (convex_measure_exists_lem_240 W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, e⟩ := WittSubspaceNs1196.artin_galois_prop_lem_1672 s hH k
  obtain ⟨Λ', -, t⟩ := witt_subspace_iff_lem_84 s
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  have p (z w) : coreArithmeticDef_20 (Nᴴ * H * N) z w = coreArithmeticDef_20 H (N *ᵥ z) (N *ᵥ w) := CanonicalHeights.P.MatrixLinearNs2192.pull H N z w
  have v (a) : Complex.exp (Real.pi / 2 * f (convex_measure_exists_lem_240 W a)) • abelianHeightsDef_556 4 W (convex_measure_exists_lem_240 W a) = Complex.exp (Real.pi / 2 * coreArithmeticDef_20 H (convex_measure_exists_lem_240 W a) (convex_measure_exists_lem_240 W a)) • suppCoeffDef 4 W a := by
    rw [e, CanonicalHeights.P.MatrixLinearNs2192.abelian_heights_eq_lem_14, s.complex_analytic_eq_lem_190, smul_smul, ex]
  have cont_eq_lem_108 : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z := (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  refine ⟨Nᴴ * H * N, fun z => Complex.exp (Real.pi / 2 * f (N *ᵥ z)) • abelianHeightsDef_556 4 W (N *ᵥ z), ⟨isHermitian_conjTranspose_mul_mul N hH,
    (((d.comp cont_eq_lem_108).const_mul _).cexp).smul (t.diff.comp cont_eq_lem_108), fun l m => ⟨1, norm_one, fun z => ?_⟩⟩, fun z w b b' u u' => by rw [p, ← u, ← u', k],
    fun z b u => ⟨Complex.exp (Real.pi / 2 * coreArithmeticDef_20 H (convex_measure_exists_lem_240 W b) (convex_measure_exists_lem_240 W b)), Complex.exp_ne_zero _, by beta_reduce; rw [← u]; exact v b⟩⟩
  obtain ⟨b, m, u⟩ := hl l m
  obtain ⟨l', rfl⟩ := WittSubspaceNs1196.schemes_curves_iff_lem_202 m
  obtain ⟨a, u'⟩ := P.surjective (N *ᵥ z)
  rw [hP] at u'
  beta_reduce
  rw [p, p, mulVec_add, ← u, ← u', v a, ← matrix_linear_eq_lem_7036, v, s.complex_analytic_eq_lem_546 (by decide), matrix_linear_eq_lem_7036, WittSubspaceNs1196.matrix_mem_lem_150, WittSubspaceNs1196.diff_exists_lem_4 hH (convex_measure_exists_lem_240 W a) (convex_measure_exists_lem_240 W (polynomial_rings_ne_zero_of_matrix_abs_lem l')), smul_smul, smul_smul, ex,
    CanonicalHeights.P.MatrixLinearNs2192.e2 _ _ _ (k _ _)]
