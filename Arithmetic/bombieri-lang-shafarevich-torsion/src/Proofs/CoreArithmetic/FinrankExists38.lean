import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.MatrixLinear.CombinatoricsGraphNs624ConvexMeasure116
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs624CombinatoricsGraphEq
import Proofs.ArtinGalois.CombinatoricsGraphNs624ArtinGaloisMem
import Proofs.MatrixLinear.MatrixLinearNs2826Proj
set_option autoImplicit false

open TorsionPoints in
theorem CanonicalHeights.P.MatrixLinearNs2826.finrank_exists_lem_38 (artin_galois_eq_lem_6830 : IsArtinGaloisExistsPred522) (card_le_lem_176 : IsCoreArithmeticLePred84) (matrix_linear_iff_of_submodule_lem_24 : MatrixStruct20) (num : TorsionPoints.CoreArithmeticNs938) {h R : ℕ} {k : MatrixLinearNs2372.MatrixLinearNs1854.AlgClosureLoc10} {W : MatrixLinearNs2372.ArtinGaloisNs1088 h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (matrix_linear_eventually_lem_124 : TorsionPoints.Over k W) : ∃ N ≤ TorsionPoints.tensorPower 99 R (Module.finrank ℚ k),
      TorsionPoints.Proj (TorsionPoints.Hom (.matrixMatrixDef_216 (-MatrixLinearNs2372.artinGaloisDef_132 W)) (.matrixMatrixDef_216 (-MatrixLinearNs2372.artinGaloisDef_132 W)) ⊥) N := by
  obtain ⟨γ, 𝔥, red, adm, matrix_linear_le_lem_2338⟩ := artin_galois_eq_lem_6830 h R k W sc fd matrix_linear_eventually_lem_124
  obtain ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, sc⟩ := sc
  obtain ⟨-, -, hR⟩ := sc h le_rfl
  have o : IsAbsPropPred2 ℝ (1 : MatrixLinearNs2372.AbelianHeightsNs14 h ℤ) * -MatrixLinearNs2372.artinGaloisDef_132 W = -MatrixLinearNs2372.artinGaloisDef_132 W * IsAbsPropPred2 ℝ (1 : MatrixLinearNs2372.AbelianHeightsNs14 h ℤ) := by
    rw [TorsionPoints.P.MatrixLinearNs26.matrix_eq_zero_lem_264, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (matrix_linear_iff_of_submodule_lem_24 (MatrixLinearNs2372.artinGaloisDef_1040 h) h R _ _ (-MatrixLinearNs2372.artinGaloisDef_132 W) matrix_linear_mem_of_mvpoly_poly_lem_134 hR
    ((matrix_linear_iff_of_submodule_lem_24 (MatrixLinearNs2372.artinGaloisDef_1040 h) h R 0 W _ matrix_linear_mem_of_mvpoly_poly_lem_134 hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ matrix_linear_eventually_lem_124.1).1 γ) red.1).2 ⟨red, card_le_lem_176 h R _ _ 𝔥 matrix_linear_mem_of_mvpoly_poly_lem_134 hR adm matrix_linear_le_lem_2338⟩
  exact ⟨N, hN.trans (num.1 4 17 99 R _ _ matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by omega) (num.1 9 16 17 R _ _ matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by omega) le_rfl)), pr⟩

open CanonicalHeights.P.CombinatoricsGraphNs624 CanonicalHeights.P.MatrixLinearNs2826 Matrix Module in
theorem CanonicalHeights.P.tendsto_eq_lem_400 (combinatorics_graph_ne_zero_lem_162 : CanonicalHeights.IsMatrixNeZeroPred16) (artin_galois_eq_lem_6830 : TorsionPoints.IsArtinGaloisExistsPred522) (card_le_lem_176 : TorsionPoints.IsCoreArithmeticLePred84) (matrix_linear_iff_of_submodule_lem_24 : TorsionPoints.MatrixStruct20) (adj : TorsionPoints.IsMatrixLinearEqZeroPred12) (nm : TorsionPoints.CoreArithmeticNs938) : CanonicalHeights.IsMatrixLinearEqPred1916 := by
  intro h e W c ε θ finrankDef_12 k fd lv U hU
  have s : W ∈ MatrixLinearNs2372.absDef_314 h := finrankDef_12.sg
  have d0 : 0 < finrank ℚ k := finrank_pos
  obtain ⟨N, hN, pr⟩ : ∃ N ≤ (2 * finrank ℚ k) ^ ack 7 h, TorsionPoints.Proj (TorsionPoints.Hom (.matrixMatrixDef_216 (-MatrixLinearNs2372.artinGaloisDef_132 W)) (.matrixMatrixDef_216 (-MatrixLinearNs2372.artinGaloisDef_132 W)) ⊥) N := by
    rcases h with _ | n
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), one_pos, fun x => ⟨0, zero_mem _, fun w _ => Fintype.sum_empty _⟩⟩
    obtain ⟨R, sc, hb⟩ := nm.2.2 n
    have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
    have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
    obtain ⟨N, hN, pr⟩ := finrank_exists_lem_38 artin_galois_eq_lem_6830 card_le_lem_176 matrix_linear_iff_of_submodule_lem_24 nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
      (matrix_linear_mem_lem_1994 finrankDef_12 k fun s N n0 => (lv s N n0).imp fun U u =>
        ⟨u.1, fun a ha => (combinatorics_graph_ne_zero_lem_162 _ e W c ε θ finrankDef_12 k lv).2 s N U a n0 u.1 u.2.1 ha⟩)
    rw [← q.finrank_eq] at hN
    exact ⟨N, hN.trans ((hb _ d0).trans (abelian_heights_le_lem_14 5 n _ (Nat.le_add_right 3 2) d0)), pr⟩
  generalize (2 * finrank ℚ k) ^ ack 7 h = X at hN ⊢
  obtain ⟨om, ho⟩ : ∃ om : (MatrixLinearNs2372.artinGaloisDef_1040 h → ℝ) →ₗ[ℝ] (Fin h → ℂ), ∀ v, om v = MatrixLinearNs2372.matrixDef_792 W *ᵥ fun i => (v i : ℂ) :=
    ⟨(MatrixLinearNs2372.matrixDef_792 W).mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft _, fun _ => rfl⟩
  have inj : Function.Injective om := fun a b q => artin_galois_eq_of_inj_lem_10 s ((ho a).symm.trans (q.trans (ho b)))
  have core_arithmetic_iff_lem_206 := TorsionPoints.P.CoreArithmeticNs2628.deriv_eq_lem_828 s
  obtain ⟨y, polynomial_rings_eq_lem_7340, H⟩ := matrix_linear_prop_of_submodule_bij_lem (TorsionPoints.P.MatrixLinearNs26.matrix_linear_iff_of_matrix_lem_2 (.matrixMatrixDef_216 (-MatrixLinearNs2372.artinGaloisDef_132 W))) core_arithmetic_iff_lem_206.2.1.1 core_arithmetic_iff_lem_206.2.1.2 pr.2 (adj Unit _ _ 1 _ ⊥ core_arithmetic_iff_lem_206).2 om
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_pi_fintype, mul_two])).1 inj⟩
    (fun v => by
      rw [ho, ho, CanonicalHeights.P.CombinatoricsGraphNs624.matrix_det_eq_lem_2, mulVec_mulVec, ← smul_mulVec]
      exact congrArg (· *ᵥ _) (TorsionPoints.P.CoreArithmeticNs2228.core_arithmetic_eq_lem_22880 s)) U (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := SchemesCurvesNs286.T.SchemesCurvesNs448.schemes_curves_iff_lem_202.1 ha
      refine ⟨Sum.elim l.2 (-l.1), ((ho _).trans (artin_galois_eq_lem_7184 W _).symm).trans (congrArg _ ?_)⟩
      ext <;> simp [sumDef, CoreArithmeticNs1168.K.polynomial_rings_ne_zero_of_matrix_abs_lem]) hU
  have hb := (TorsionPoints.P.MatrixLinearNs26.matrix_linear_iff_of_matrix_lem_2 _ _).1 polynomial_rings_eq_lem_7340
  obtain ⟨M, hM⟩ := diff_prop_of_deriv_lem_2 (TorsionPoints.P.CoreArithmeticNs2228.core_arithmetic_eq_lem_22880 s) (artin_galois_eq_of_inj_lem_10 s) matrix_eq_lem_978 hb
  have pd := ((MatrixLinearNs2372.matrix_linear_eq_lem_7998 _).1 W s).2.2.1
  have matrix_linear_le_lem_2338 := ExpStruct28 s hb hM fun x => (convexMeasureDef_116 pd (artin_galois_eq_lem_6228 s hb) x).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
    (by simpa using pd.posSemidef.dotProduct_mulVec_nonneg x))
  exact ⟨N, _, artinGaloisDef_58 y, M, pr.1, hN, ⟨M, matrix_linear_le_lem_2338⟩, artin_galois_mem_lem_1376 y, matrix_linear_le_lem_2338.1, H (M *ᵥ ·) fun v => by rw [ho, ho]; exact hM v⟩
