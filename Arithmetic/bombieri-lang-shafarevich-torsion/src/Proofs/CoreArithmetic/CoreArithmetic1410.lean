import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.MatrixLinear.CombinatoricsGraphNs624ConvexMeasure116
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs624CombinatoricsGraphEq
import Proofs.ArtinGalois.CombinatoricsGraphNs624ArtinGaloisMem
set_option autoImplicit false

open CanonicalHeights.P.CombinatoricsGraphNs624 Matrix Module in
theorem CanonicalHeights.P.core_arithmetic_prop_lem_1410 (combinatorics_graph_ne_zero_lem_162 : CanonicalHeights.IsMatrixNeZeroPred16) (artin_galois_eq_lem_6830 : TorsionPoints.IsArtinGaloisExistsPred522) (card_le_lem_176 : TorsionPoints.IsCoreArithmeticLePred84) (matrix_linear_iff_of_submodule_lem_24 : TorsionPoints.MatrixStruct20) (matrix_linear_eq_lem_2562 : TorsionPoints.MatrixStruct104) (adj : TorsionPoints.IsMatrixLinearEqZeroPred12)
    (nm : TorsionPoints.CoreArithmeticNs938) : CanonicalHeights.CoreArithmeticNs1074 := by
  intro h e W c ε θ finrankDef_12 k fd lv y hy hl
  obtain ⟨a, rfl⟩ := artin_galois_exists_lem_740 y hl
  rcases h with _ | n
  · rw [Subsingleton.elim (artinGaloisDef_58 a) 0]
    exact zero_mem _
  obtain ⟨R, sc, hb⟩ := nm.2.2 n
  have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
  have s : W ∈ MatrixLinearNs2372.absDef_314 (n + 1) := finrankDef_12.sg
  have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
  have g := gen artin_galois_eq_lem_6830 card_le_lem_176 matrix_linear_iff_of_submodule_lem_24 matrix_linear_eq_lem_2562 adj nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
    (matrix_linear_mem_lem_1994 finrankDef_12 k fun s N n0 => (lv s N n0).imp fun U u =>
      ⟨u.1, fun a ha => (combinatorics_graph_ne_zero_lem_162 _ e W c ε θ finrankDef_12 k lv).2 s N U a n0 u.1 u.2.1 ha⟩) a (matrix_linear_mem_lem_14 s hy)
  rw [← q.finrank_eq] at g
  have d0 : 0 < finrank ℚ k := finrank_pos
  have hC : TorsionPoints.tensorPower 99 R (finrank ℚ k) ≤ (2 * finrank ℚ k) ^ ack 7 (n + 1) :=
    (hb _ d0).trans (abelian_heights_le_lem_14 5 n _ (Nat.le_add_right 3 2) d0)
  generalize TorsionPoints.tensorPower 99 R (finrank ℚ k) = X at g hC
  generalize (2 * finrank ℚ k) ^ ack 7 (n + 1) = C at hC ⊢
  refine (AddSubgroup.closure_le (AddSubgroup.comap artinGaloisDef_684 (AddSubgroup.closure
    {y' | CanonicalHeights.CoreArithmeticNs930 W W C y' ∧ ∀ l ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, y' l ∈ PolynomialRingsNs410.MatrixLinearNs2444 _}))).2
    (fun b hb => AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨?_, artin_galois_mem_lem_1376 b⟩)) g
  obtain ⟨N, hN⟩ := diff_prop_of_deriv_lem_2 (TorsionPoints.P.CoreArithmeticNs2228.core_arithmetic_eq_lem_22880 s) (artin_galois_eq_of_inj_lem_10 s) matrix_eq_lem_978 hb.1
  have pd := ((MatrixLinearNs2372.matrix_linear_eq_lem_7998 _).1 W s).2.2.1
  refine ⟨N, ExpStruct28 s hb.1 hN fun x => (convexMeasureDef_116 pd (artin_galois_eq_lem_6228 s hb.1) x).trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · have t := hb.2.trans (Nat.cast_le.2 hC)
    generalize J (Fin (n + 1)) ℤ * (bᵀ * -J (Fin (n + 1)) ℤ * b) = M at t
    have : (TorsionPoints.IsAbsPropPred2 ℝ M).trace = (M.trace : ℤ) := by simp only [trace, diag, map_apply, Int.cast_sum]
    rw [this]
    exact_mod_cast t
  · simpa using pd.posSemidef.dotProduct_mulVec_nonneg x
