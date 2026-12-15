import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.MatrixLinear.MatrixLinearNs2486MatrixEq292
set_option autoImplicit false

open CanonicalHeights ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 in
theorem CanonicalHeights.P.core_arithmetic_eq_lem_5096 (core_arithmetic_eq_lem_10566 : CanonicalHeights.IsMatrixExistsPred80) (core_arithmetic_eq_lem_14012 : CanonicalHeights.IsAbsExistsPred30) (sub : CanonicalHeights.IsMatrixLinearEqPred912) : CanonicalHeights.IsAbsEqZeroPred20 := by
  intro g I G _ _ e Λ u H ϑ x f W ρ I' _ H' z Γ b s d st artin_galois_mem_lem_526 q
  have matrixLinearDef_1608 : WittSubspaceNs1120 e Λ u H x := ⟨ϑ, f.matrix_linear_eq_zero_of_norm_lem_2, f.ne, f.val⟩
  obtain ⟨h_step_hyp_49074, t, n, -⟩ := s.ex
  exact MatrixLinearNs2486.ideal_exists_of_prime_lem (R := fun K a => ∃ (J : Type) (_ : Fintype J) (y : G → J → Q), WittSubspaceNs1120 e Λ u K y ∧ a = coeff_sum_mem_lem_80 (ht ∘ y)) f.base f.matrix_linear_eq_zero_of_norm_lem_2.core_arithmetic_eq_lem_19180 t.core_arithmetic_eq_lem_19180
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => v.trans (((core_arithmetic_eq_lem_10566.2 g G e Λ u f.base J J' _ _ y y' p p').2.1 rfl).trans v'.symm))
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => ⟨_, inferInstance, _, (core_arithmetic_eq_lem_10566.2 g G e Λ u f.base J J' _ _ y y' p p').1,
      (congrArg₂ _ v v').trans (funext fun a => ((core_arithmetic_eq_lem_10566.2 g G e Λ u f.base J J' _ _ y y' p p').2.2 a).symm)⟩)
    ⟨I, inferInstance, x, matrixLinearDef_1608, rfl⟩ ⟨I', inferInstance, z, s, rfl⟩ (core_arithmetic_eq_lem_14012 g G e Λ u f.base I H x matrixLinearDef_1608).1.2
    (fun N m => (core_arithmetic_eq_lem_10566.1 g I G e Λ u H ϑ x f g I G e Λ u H ϑ x f rfl N m).imp fun k w => ⟨w.1, I, inferInstance, x ∘ k, w.2, MatrixLinearNs2486.matrix_linear_eq_lem_380 _ k⟩)
    (MatrixLinearNs2486.matrixDef_710 b.polynomial_rings_ne_zero_of_matrix_abs_lem b.form fun _ a _ c => MatrixLinearNs2486.int t (n 0) a c) st artin_galois_mem_lem_526 q
    fun U m m0 r w => sub g G e Λ u f.base I H ϑ x U m f.matrix_linear_eq_zero_of_norm_lem_2 f.ne f.val f.inj m0 r fun c k p v => d c k p fun a o => v a (w a o)
