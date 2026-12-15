import Proofs.MatrixLinear.UMatrixLinearExistsPart2
import Proofs.LinearRecurrence.PolynomialRingsNs606DiscrPrimeExists
import Proofs.MatrixLinear.MatrixLinearNs642CoeffAbsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top.U
open Matrix Module PureShimura.L PureShimura.Lie

theorem matrix_linear_nonempty_lem_10 (l1 : MatrixLinearNs2372.coefficientNorm) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) {n g m : ℕ} {L : MatrixMatrixSumStruct n} {J y : IsPolynomialRingsEqPred490 n ℝ} (c : MatrixLinearNs642.CombinatoricsGraphNs30 L J g m) (h : y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J) :
    Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 L y g m) := by
  obtain ⟨τ, a, b⟩ := on g n m L J c (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩) y h
  exact ⟨{ c with τ₀ := τ, mem := a.1, artinGaloisDef_132 := (((l1 g).1 τ a.1).2.2.2.2 _).2 b.symm }⟩
theorem core_arithmetic_eq_lem_19300 (l1 : MatrixLinearNs2372.coefficientNorm) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (hc : IsFinrankClosedConvexExistsPred) (core_arithmetic_eq_lem_13896 : IsMatrixLinearExistsPred480) (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) (tensor_liouville_eq_lem_910 : IsMatrixExistsPred228) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) (ext : IsSubmoduleMatrixAbsExistsPred10) (mv : PolynomialRingsStruct36)
    (mvpoly_poly_le_of_submodule_lem : CoreArithmeticNs3740.IsMatrixLinearExistsPred224) : PolynomialRingsNs606.IsArtinGaloisExistsPred26 := fun D s core_arithmetic_le_lem_4224 => by
  obtain ⟨J, x, E', r, A, val_le_lem_230, P, y⟩ := core_arithmetic_eq_lem_13896 _ _ _ D.mem
    ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  have x' := connectedComponentIn_subset _ _ x
  have coreArithmeticDef_1180 : D.X = matrix_linear_prop_of_mvpoly_poly_lem_2 D.L J := connectedComponentIn_eq x
  obtain ⟨ConvexMeasureNs1902, sum_le_lem_288⟩ := not_or.1 fun h => core_arithmetic_le_lem_4224 (let ⟨g, m, ⟨c⟩⟩ := (polynomial_rings_iff_lem_290 _ _ _ x' _ _ _ P val_le_lem_230).1 h
    ⟨g, m, matrix_linear_nonempty_lem_10 l1 on c (coreArithmeticDef_1180.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := matrix_linear_exists_lem_1004 P x' ConvexMeasureNs1902
  have t : Aᵀ = A ∧ 2 ≤ r := by
    rcases (tensor_liouville_eq_lem_910 r A (Set.range P.μ) P.matrix_linear_le_lem_378.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left sum_le_lem_288 with h | h | h
    · exact (matrix_linear_eq_of_matrix_lem_116 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
    · exact (matrix_linear_eq_of_matrix_lem_116 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
    · exact ⟨(matrix_linear_eq_of_matrix_lem_116 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  obtain ⟨k, hk⟩ := exp_norm_le_lem_88 hc ext mv r
  obtain ⟨p, E, p1, p2, cm, sp, e⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 {E'} (D.n + k + 3) (by simpa using val_le_lem_230)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := val_le_lem_230.1
  have linear_recurrence_eq_lem_96 : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, P', F, w⟩ := hk (D := ⟨_, _, J, x'⟩) P val_le_lem_230 cm le (le_trans (Nat.mul_le_mul_right _ (by omega)) e)
  obtain ⟨σ', u⟩ := (w σ).2 _ matrix_linear_eq_lem_718
  have i := inj_prop_of_matrix_lem_2 a.1
  refine ⟨D', _, (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs, ⟨f, E, IsFinrankMatrixExistsPred6 P' cm ⟨F, t.1, t.2, σ', u ▸ z⟩, fun _ σ ν v => (w σ).2 ν (matrix_linear_eq_lem_6266 (w σ).1 v),
    p, p1, p2, fun ν n1 polynomial_rings_not_lem_24 g g1 g2 => sp ν n1 polynomial_rings_not_lem_24 g g1 (g2.trans (le_add_right (le_add_right
      ((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)))))⟩,
    mvpoly_poly_le_of_submodule_lem D' ⟨fun h => z (funext fun i => ?_), (matrix_linear_eq_lem_8692 P' D'.mem).2⟩ (matrix_linear_ne_of_finrank_lem P' D'.mem cm F (by nlinarith))
      ⟨_, mem_connectedComponentIn D'.mem, E, r, A, P', cm, F, t⟩,
    ⟨1, one_pos, le_rfl, fun i j => by simp⟩, (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
    fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (coreArithmeticDef_1180.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩
  · have := P'.matrix_linear_eq_lem_5466 σ' i
    rw [show mvpoly_poly_eq_lem_10 D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), matrix_linear_le_of_matrix_lem_2, sum_eq_zero_lem_176, zero_mulVec, u] at this
    simpa using (smul_eq_zero.1 this.symm).resolve_right (MatrixLinearNs1132.matrix_linear_ne_zero_of_matrix_lem_2 P' σ' i)
  · rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨ω, v, c, rfl⟩
end PureShimura.Top.U
