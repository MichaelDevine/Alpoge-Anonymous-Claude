import Proofs.MatrixLinear.UMatrixLinearEqPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix PureShimura.L
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint IsPolynomialRingsNeZeroPred)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 CoreArithmeticNs2402 Dual CoreArithmeticNs632 MatrixLinearNs466 matrixLinearDef_1292 submodule_iff_lem_102 tensor_liouville_eventually_of_submodule_lem submodule_le_lem_34 tensor_liouville_mem_lem_48 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836 CombinatoricsGraphNs324 ideal_eq_lem_78 artin_galois_exists_of_prod_lem)
open scoped N.CoreArithmeticNs3758
variable {D : PolynomialRingsNs280} {T C : ℕ} {x y h : IsPolynomialRingsEqPred490 D.n ℝ} {t : CoreArithmeticNs1920 D.n ℚ}

theorem core_arithmetic_eq_lem_24206 (c : 3 ≤ C) (s : MatrixLinearNs1282 D T C y x h) (a : N.MatrixLinearNs34 D (artin_galois_iff_lem_86 t)) (d : IsMatrixMatrixExistsPred24 T t) (e : artin_galois_iff_lem_86 t *ᵥ y = y) : artin_galois_iff_lem_86 t *ᵥ h = h := by
  obtain ⟨q, q0, witt_subspace_eq_lem_336, d⟩ := d
  obtain ⟨P, b, ψ, S, B, rfl⟩ := log_exists_lem_38 s
  have S' := matrix_linear_eq_lem_120 S B.1 (lie_self h)
  refine S'.polynomial_rings_exists_lem (t := (artin_galois_iff_lem_86 t).mulVecLin) (matrix_linear_exists_lem_1008 a) (matrix_linear_eq_lem_9224 a) (fun v => (matrix_linear_eq_lem_11328 a _ v).symm.trans (congrArg (polynomial_rings_eq_lem_48 D · _) e))
    fun i j l => by_contra fun z => ?_
  have linear_recurrence_eq_lem_486 := (card_abs_le_lem_130 (matrix_linear_mem_lem_2428 (matrix_linear_exists_lem_610 (P := P) j) (matrix_linear_mem_lem_1806 d (matrix_linear_exists_lem_610 (P := P) i))) (by
    rw [map_smul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') z)).trans (S'.C.matrix_linear_eq_lem_6312 _ _)
  have linear_recurrence_eq_lem_500 := matrix_linear_exists_lem_320 a (wittSubspaceDef_836 D h x) (combinatoricsGraphDef_40 P i) (combinatoricsGraphDef_40 P i)
  have linear_recurrence_eq_lem_320 := fun i => (artin_galois_le_lem_1608 S (some i) (tensor_liouville_mem_lem_48 i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))
  obtain ⟨k, e1, e2⟩ := S.matrix_linear_mem_lem_8 (some i)
  have linear_recurrence_eq_lem_844 := S.abelian_heights_eq_lem_3072 (some j) k (by omega)
  have t2 := B.2.1
  have c' : (3 : ℝ) ≤ C := by exact_mod_cast c
  have q' : (q : ℝ) ≤ T := by exact_mod_cast witt_subspace_eq_lem_336
  have linear_recurrence_eq_lem_372 : Real.exp (-ψ (b (some j))) * Real.exp (-ψ (b (some i))) * T ^ 3 ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_log (show (0 : ℝ) < T ^ 3 by positivity), ← Real.exp_add, Real.exp_le_one_iff, Real.log_pow]
    push_cast
    nlinarith [Real.log_natCast_nonneg T]
  rw [e] at linear_recurrence_eq_lem_500
  rw [matrix_linear_le_lem_2160, linear_recurrence_eq_lem_500] at linear_recurrence_eq_lem_486
  replace linear_recurrence_eq_lem_486 := linear_recurrence_eq_lem_486.trans (mul_le_mul (linear_recurrence_eq_lem_320 j) (mul_le_mul (pow_le_pow_left₀ q.cast_nonneg q' 2) (linear_recurrence_eq_lem_320 i) (S'.C.complex_analytic_le_lem_20 _)
    (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (S'.C.complex_analytic_le_lem_20 _)) (by positivity))
  have core_arithmetic_le_of_matrix_zmod_lem := ((mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 (sq_nonneg (T : ℝ))).trans_eq (by ring)).trans
    (pow_le_pow_left₀ (by positivity) linear_recurrence_eq_lem_372 2)
  nlinarith

theorem core_arithmetic_eq_lem_15450 : IsMatrixLinearLePred136 := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => core_arithmetic_eq_lem_24206 c s a.1⟩

theorem abs_le_of_sum_lem (h x : IsPolynomialRingsEqPred490 D.n ℝ) : wittSubspaceDef_836 D (-h) (wittSubspaceDef_836 D h x) = x := by simpa only [neg_neg] using (card_prod_eq_lem_8 D).inv (-h) x

theorem core_arithmetic_le_lem_536 {g : CoreArithmeticNs1920 D.n ℝ} (a : N.MatrixLinearNs34 D g) (e : g *ᵥ h = h) (k : g *ᵥ y = y) : g *ᵥ wittSubspaceDef_836 D h y = wittSubspaceDef_836 D h y :=
  (card_prod_eq_lem_8 D).artin_galois_eq_lem_4852 h (LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun v (m : g *ᵥ v = v) => show g *ᵥ ⁅h, v⁆ = ⁅h, v⁆ by rw [matrix_linear_eq_lem_9224 a, e, m]) y k

theorem polynomial_rings_le_lem_834 (s : MatrixLinearNs1282 D T C y x h) {Z : ℕ} (k : MatrixLinearReductionNs D Z y) (v : IsPolynomialRingsEqPred490 D.n ℝ) : 𝐐[D, x] v v ≤ (Z + 1) * T * 𝐐[D, y] v v := by
  obtain ⟨P, b, ψ, S, B, rfl⟩ := log_exists_lem_38 s
  have t2 := B.2.1
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  refine artin_galois_prop_lem_600 S B.1 (fun i => ?_) v
  rcases i with _ | i
  · rw [S.z.1, S.z.2.1, Real.exp_zero]
    nlinarith
  have linear_recurrence_eq_lem_486 := (artin_galois_prop_lem_674 k (matrix_linear_exists_lem_610 i) ((combinatoricsGraphDef_40 P).ne_zero i)).trans (mul_le_mul_of_nonneg_left
    ((artin_galois_le_lem_1608 S (some i) (tensor_liouville_mem_lem_48 i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))) z)
  rw [Real.exp_neg, inv_pow, mul_left_comm, one_le_inv_mul₀ (by positivity)] at linear_recurrence_eq_lem_486
  linarith

theorem core_arithmetic_eq_lem_10090 (u : IsCardExistsPred132) : IsMatrixLinearExistsPred208 := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, witt_subspace_eq_lem_336, deriv_norm_integral_le_lem_2⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (det_mem_lem_34 a).1
  have e := core_arithmetic_eq_lem_24206 le_rfl S r ⟨q, q0, by omega, deriv_norm_integral_le_lem_2⟩ m.2
  obtain ⟨P, b, ψ, -, K, mvpolyPolyMvpolyDef_202⟩ := log_exists_lem_38 S
  refine ⟨x, ⟨K.1, ?_⟩, K.IsConvexMeasureLePred100 (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := core_arithmetic_le_lem_536 (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [mvpolyPolyMvpolyDef_202, abs_le_of_sum_lem] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have matrix_linear_le_lem_2088 : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have linear_recurrence_eq_lem_486 := (polynomial_rings_le_lem_834 S k y).trans (artin_galois_le_lem_212 Y (artin_galois_le_lem_212 Y (i := 1) (by rw [pow_one]; linarith) matrix_linear_le_lem_2088 T.cast_nonneg)
    ((matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 m.1)).trans (matrix_linear_le_lem_1394 l Y)) ((matrix_linear_le_lem_368 m.1).complex_analytic_le_lem_20 _))
  have linear_recurrence_eq_lem_500 := core_arithmetic_eq_lem_14088 Y linear_recurrence_eq_lem_486 (((matrix_linear_le_lem_1386 (matrix_linear_mem_lem_2604 K.1)).trans (matrix_linear_le_lem_1394 l Y)).trans (computable_le_lem_16 Y (by omega)))
  rw [derivDef_10, matrix_linear_eq_zero_lem_976]
  linarith [core_arithmetic_eq_lem_14088 Y linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_500, (matrix_linear_le_lem_368 K.1).tensor_liouville_eq_lem_36 y x]

theorem matrix_linear_eq_lem_5146 : IsMatrixLinearEqPred1640 := fun _ u _ => core_arithmetic_eq_lem_10090 u

end PureShimura.CoreArithmeticNs3740.U
