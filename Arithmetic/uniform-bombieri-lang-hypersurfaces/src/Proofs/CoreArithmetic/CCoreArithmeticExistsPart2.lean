import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.ArtinGalois.CCone2

set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs1960.C
open UniformPoints2.C UniformBounds

theorem core_arithmetic_exists_lem_1230 (convex_measure_eq_lem_7024 : UniformPoints2.C.IsConvexMeasureExistsPred56) (mvpoly_poly_deriv_eq_lem_24 : UniformPoints2.C.FinrankSubmoduleStruct2) (one : UniformPoints2.C.IsMatrixLinearNeZeroPred4) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.C.IsMonoProdLtPred := by
  rintro n b mvpolyPolyDef_182 matrix_linear_eq_lem_4104 ih k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 _ μ l' matrix_linear_le_lem_842 polynomial_rings_eq_lem_2166 rfl core_arithmetic_ne_zero_lem_264 artin_galois_mem_lem_526 lw'
  classical
  obtain ⟨l, lw, least⟩ : ∃ l, Lw D μ l ∧ ∀ m, Lw D μ m → l ≤ m := ⟨_, Nat.find_spec (⟨l', lw'⟩ : ∃ l, Lw D μ l), fun m => Nat.find_min' _⟩
  obtain ⟨β, s0, s1⟩ : ∃ β : ℕ → ℕ, β 0 = 1 ∧ ∀ d, β (d + 1) = b d := ⟨fun d => d.casesOn 1 b, rfl, fun _ => rfl⟩
  have mvpoly_poly_le_lem_86 : Monotone β := monotone_nat_of_le_succ fun d => by
    cases d with
    | zero => rw [s0, s1]; exact matrix_linear_eq_lem_4104
    | succ d => rw [s1, s1]; exact mvpolyPolyDef_182 d.le_succ
  have h_ne_zero_hyp_1158 : ∀ d, 0 < β d := fun d => (s0.ge.trans (mvpoly_poly_le_lem_86 d.zero_le) : 1 ≤ β d)
  rw [show ∏ d ∈ Finset.range (Fintype.card σ), b d = ∏ d ∈ Finset.range (Fintype.card σ + 1), β d by simp only [Finset.prod_range_succ', s0, s1, mul_one]]
  refine ⟨l, (le_or_gt l (2 * (32 * (Fintype.card σ + 3) ^ 3 * β (Fintype.card σ)))).elim (prod_le_lem_128 h_ne_zero_hyp_1158) fun matrix_linear_mem_of_mvpoly_poly_lem_134 => ?_, lw⟩
  obtain ⟨combinatoricsGraphDef_404, tb, polynomialRingsDef_390⟩ := cone_2 fg polynomial_rings_iff_lem_218.tb (polynomial_rings_eq_lem_2166 trivial)
  obtain ⟨E, artinGaloisDef_1418, -⟩ := (matrixLinearDef_1116 k (RatFunc K) combinatoricsGraphDef_404 (Option σ) _ tb).1
  obtain ⟨v1, J, ConvexMeasureNs1902, g1, lo⟩ := convex_measure_eq_lem_7024 k K (RatFunc K) σ z D RatFunc.X E polynomial_rings_iff_lem_218 RatFunc.adjoin_X artinGaloisDef_1418 μ l artin_galois_mem_lem_526 lw
  have tensorPower : ∀ c j, CoreArithmeticAttributeNs D μ (RatFunc.X : RatFunc K) c ^ (j + 1) ≤ CoreArithmeticAttributeNs D μ RatFunc.X ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j h => rw [pow_succ, add_one_mul (j + 1)]; exact (mul_le_mul' h le_rfl).trans (v1 _ _).2
  have h_lt_hyp_930 : ∀ d, (0 : ℝ) < (4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) := fun d => Nat.cast_pos.2 (by have := h_ne_zero_hyp_1158 d; positivity)
  refine count_2 h_ne_zero_hyp_1158 ConvexMeasureNs1902 lo (mvpoly_poly_deriv_eq_lem_24 k (RatFunc K) combinatoricsGraphDef_404 polynomialRingsDef_390 (Fintype.card σ + 1) (tb.cardinalMk_eq_trdeg.symm.trans (by simp)) (CoreArithmeticAttributeNs D μ RatFunc.X (2 * l * J))
    (fun d => ((4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) : ℝ)⁻¹) (v1 _ 0).1 (fun e => ?_) g1 (fun d => inv_pos.2 (h_lt_hyp_930 d))
    (fun d d' q => inv_anti₀ (h_lt_hyp_930 d) (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (mvpoly_poly_le_lem_86 q)))))) fun F d j N diffOnDiffProdDef tr lt ideal_zmod_eventually_lem artin_galois_eq_lem_2998 => ?_)
  · have := lo 1 one_pos
    rw [pow_one, e, finrank_bot, mul_zero, one_mul] at this
    exact (mul_pos lw.1 (pow_pos ConvexMeasureNs1902 _)).not_ge this
  rw [inv_mul_le_iff₀' (h_lt_hyp_930 d), ← Nat.cast_mul, Nat.cast_le]
  rcases N.eq_zero_or_pos with rfl | MatrixLinearNs996
  · exact Nat.zero_le _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ideal_zmod_eventually_lem.ne'
  obtain ⟨ι, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3, polynomial_rings_le_lem_1128⟩, polynomial_rings_le_lem_1056⟩ := artin_galois_eq_lem_2998
  obtain ⟨m, le, q⟩ := one k K (RatFunc K) σ z D RatFunc.X E polynomial_rings_iff_lem_218 RatFunc.adjoin_X artinGaloisDef_1418 μ l F matrix_linear_le_lem_842 (polynomial_rings_eq_lem_2166 trivial) core_arithmetic_ne_zero_lem_264 artin_galois_mem_lem_526 lw d (β d) ((j + 1) * (2 * l * J) / N + 1) ((j + 1) * (2 * l * J)) N diffOnDiffProdDef tr
    (Nat.le_of_lt_succ lt) (h_ne_zero_hyp_1158 d) (by rintro d' rfl; rw [s1]; exact ih d' (Nat.lt_of_succ_lt_succ lt)) (mul_pos ideal_zmod_eventually_lem (mul_pos (mul_pos two_pos lw.1) ConvexMeasureNs1902))
    ((Nat.lt_mul_div_succ _ MatrixLinearNs996).le.trans_eq (mul_comm _ _)) ⟨ι, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3.trans (tensorPower _ j), polynomial_rings_le_lem_1128⟩, polynomial_rings_le_lem_1056⟩
  exact artin_galois_eq_lem_56 ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (mvpoly_poly_le_lem_86 (Nat.le_of_lt_succ lt)))).trans_lt matrix_linear_mem_of_mvpoly_poly_lem_134) ((least m q).trans le)

end UniformPoints2.CoreArithmeticNs1960.C
