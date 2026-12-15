import Proofs.CoreArithmetic.ArtinGaloisNs2372AbelianHeightsNs314

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs2372
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a R : ℕ} {z : V a}

def sumDef_8 (z : V a) : ℝ := ∑ j, ((z j).im + 1)
def IsCoreArithmeticExistsPred460 (R : ℕ) (z : V a) : ℝ := Real.exp (2 * π * R * ∑ j, (z j).im)
theorem exp_le_lem_438 : 0 < IsCoreArithmeticExistsPred460 R z := Real.exp_pos _
theorem exp_le_lem_564 (c : z ∈ U a) : 0 ≤ sumDef_8 z := sum_nonneg fun j _ => by linarith [c j]
theorem exp_le_lem_368 (b : ContainsSpecialLinear R) (h : a ≤ R) {X : ℕ} (x : 3 ^ (8 * R ^ 2) ≤ X) (c : z ∈ U a) :
    Real.exp (R * sumDef_8 z) * Real.exp (2 * sumDef_8 z) * Real.exp (2 * sumDef_8 z) ≤ X * IsCoreArithmeticExistsPred460 R z := by
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have r' : (a : ℝ) ≤ R := by exact_mod_cast h
  have e : ∑ j, (z j).im = sumDef_8 z - a := by simp [sumDef_8, sum_add_distrib]
  have y : Real.exp ((8 * R ^ 2 : ℕ) * 1) ≤ X := by
    rw [Real.exp_nat_mul]; exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _).trans (by exact_mod_cast x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right y exp_le_lem_438.le)
  rw [IsCoreArithmeticExistsPred460, e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have p1 : π * (R * a) ≤ 4 * (R * R) := by gcongr; exact Real.pi_le_four
  have s := exp_le_lem_564 c
  have p2 : 3 * (R * sumDef_8 z) ≤ π * (R * sumDef_8 z) := by gcongr; exact Real.pi_gt_three.le
  push_cast
  nlinarith
theorem exp_norm_prod_eq_lem_2 : ‖∏ j, (complexAnalyticDef_42 z j)⁻¹ ^ R‖ = IsCoreArithmeticExistsPred460 R z := by
  simp only [norm_prod, norm_pow, complexAnalyticDef_42, ← Complex.exp_neg, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_sum, IsCoreArithmeticExistsPred460, mul_sum]
  congr 1; exact sum_congr rfl fun j _ => by simp; ring
theorem prod_eq_lem_358 : (∏ j, complexAnalyticDef_42 z j ^ R) * ∏ j, (complexAnalyticDef_42 z j)⁻¹ ^ R = 1 := by
  rw [← prod_mul_distrib]; exact prod_eq_one fun j _ => by rw [← mul_pow, complexAnalyticDef_42, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
theorem poly_nat_deg_exists_lem_6 (j : Fin a) : complexAnalyticDef_42 (z + Pi.single j 1) = complexAnalyticDef_42 z := funext fun l => by
  rw [complexAnalyticDef_42, complexAnalyticDef_42, Pi.add_apply, mul_add, Complex.exp_add, Pi.single_apply]; split_ifs <;> simp
theorem polynomialRingsDef_1072 {n : ℕ} {Θ : V a → CombinatoricsGraphNs978 n} {N : Fin a → CombinatoricsGraphNs978 n} (h1 : ∀ z w, Θ (z + w) = Θ z * Θ w) (h2 : ∀ j ξ, Θ (Pi.single j ξ) = WittSubspaceNs304 (N j) ξ)
    (k i : Fin n) (z : V a) (j : Fin a) : ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ idealIdealDef (Θ · i k) z j = u.eval := by
  refine ⟨.C (Θ (update z j 0) i k) + .C ((N j * Θ (update z j 0)) i k) * .X + .C (2⁻¹ * (N j * N j * Θ (update z j 0)) i k) * (.X * (.X - 1)),
    Nat.lt_succ_of_le (by compute_degree), funext fun ξ => ?_⟩
  have : Θ (update z j ξ) = WittSubspaceNs304 (N j) ξ * Θ (update z j 0) := by rw [← h2, ← h1, add_comm, ← matrix_linear_lt_lem_356, zero_add]
  simp only [idealIdealDef, this, WittSubspaceNs304, add_mul, one_mul, smul_mul_assoc]
  simp; ring
theorem weighted_homog_sum_iff_lem : wt (2 * R) ∅ z = IsCoreArithmeticExistsPred460 R z * IsCoreArithmeticExistsPred460 R z := by rw [IsCoreArithmeticExistsPred460, ← Real.exp_add, wt, compl_empty]; congr 1; push_cast; ring
theorem norm_prod_le_lem_2 {u v : ℂ} {δ : ℝ} (h : ‖(∏ j, complexAnalyticDef_42 z j ^ R) * u - v‖ ≤ δ) : ‖v * ∏ j, (complexAnalyticDef_42 z j)⁻¹ ^ R - u‖ ≤ δ * IsCoreArithmeticExistsPred460 R z := by
  rw [← exp_norm_prod_eq_lem_2, ← one_mul u, ← prod_eq_lem_358 (R := R) (z := z), mul_right_comm, ← sub_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
theorem small {n X L κ : ℕ} (n1 : 0 < n) (x0 : n ≤ X) (x : 2 ≤ X) (x1 : κ ≤ X) (core_arithmetic_le_lem_306 : X ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L) :
    (κ : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) ≤ 1 / (2 * n) ∧ (1 : ℝ) / (2 * n) ≤ A 1 R := by
  have sumDef_200 : (2 : ℝ) ≤ X := by exact_mod_cast x
  have h_val_hyp_172 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have IsWittSubspaceLtPred50 : (X : ℝ) ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L := by exact_mod_cast core_arithmetic_le_lem_306
  refine ⟨?_, ((div_le_one (by positivity)).2 (by linarith)).trans (Nat.one_le_cast.2 (ack_pos 6 R))⟩
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ (X : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) * (X * X) := by gcongr
    _ = X ^ (a + 13) * (9 * (L + 1)) ^ a / 2 ^ L := by ring
    _ ≤ 1 := (div_le_one (by positivity)).2 IsWittSubspaceLtPred50

theorem core_arithmetic_lt_lem_330 (one : IsMatrixLinearNeZeroPred4) (artin_galois_exists_lem_670 : CoreArithmeticNs1770) : MvpolyPolyTotDegStruct32 := by
  intro R a n q m f G G' T b M mvpoly_poly_eq_lem_1152 IsMatrixSumEqPred2 co
  obtain ⟨p, dp, core_arithmetic_eq_lem_16174, coreArithmeticDef_730⟩ := one 3 (2 * R)
  obtain ⟨ha, hn, hq⟩ := M.dim
  obtain ⟨X, L, x0, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382⟩ := abelian_heights_le_lem_14 b ha
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have matrix_linear_eq_lem_2478 : (R : ℝ) ≤ X := by exact_mod_cast x0
  obtain ⟨Θ, h1, h2, -, h4, h5, core_arithmetic_eq_lem_23628⟩ := matrixLinearDef_20 b hn (N := fun j => T j - 1) (fun j => ⟨(M.threeSiteGhzOrWittVar j).1, fun l =>
    (((M.threeSiteGhzOrWittVar j).2.1 l).sub_right (.one_right _)).sub_left (.one_left _), fun i k => (norm_sub_le _ _).trans (by
      linarith [(M.threeSiteGhzOrWittVar j).2.2 i k, matrix_lt_lem_32 i k])⟩) univ
  simp only [mem_univ, if_true, card_univ, Fintype.card_fin] at h2 core_arithmetic_eq_lem_23628
  have hT : ∀ j, Θ (Pi.single j 1) = T j := fun j => by simp [h2, WittSubspaceNs304]
  have hp : ∀ z j, Θ (z + Pi.single j 1) = T j * Θ z := fun z j => by rw [add_comm, h1, hT]
  have tb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → ∀ w, (∀ j, ‖w j‖ = ‖z j‖) → AbelianHeightsNs314 (X * Real.exp (2 * sumDef_8 z)) (Θ w) := fun z c y w e =>
    (core_arithmetic_eq_lem_23628 w (fun j => (z j).im + 1) fun j => ⟨by linarith [c j], (e j).trans_le ((norm_le_abs_re_add_abs_im _).trans (by
      linarith [y j, (abs_le.2 ⟨by linarith [c j], by linarith⟩ : |(z j).im| ≤ (z j).im + 2)]))⟩).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast core_arithmetic_le_lem_5742) (Real.exp_pos _).le)
  have s1 : ∀ z ∈ U a, 1 ≤ Real.exp (2 * sumDef_8 z) := fun z c => Real.one_le_exp (by linarith [exp_le_lem_564 c])
  have mp : ∀ z ∈ U a, ∀ j, G' (z + Pi.single j 1) * Θ (z + Pi.single j 1) = G' z * Θ z := fun z c j => by
    rw [hp, ← Matrix.mul_assoc, ((M.convex_measure_exists_lem_240 z c).2 j).2]
  have linear_recurrence_eq_lem_360 : ∀ {w : V a}, (∀ j, |(w j).re| ≤ 1) → ∀ j, |(w j).re| ≤ 5 := fun y j => (y j).trans (by norm_num)
  have coreArithmeticDef_2492 : ∀ z ∈ U a, AbelianHeightsNs314 (X ^ 4 * IsCoreArithmeticExistsPred460 R z) (G' z * Θ z) := fun z c => by
    obtain ⟨w, u, e, y, t⟩ := zmodZmodDef (H := fun z => G' z * Θ z) mp c
    rw [← show G' w * Θ w = G' z * Θ z from t, show IsCoreArithmeticExistsPred460 R z = IsCoreArithmeticExistsPred460 R w by simp only [IsCoreArithmeticExistsPred460, e]]
    refine (AbelianHeightsNs314.mul (c := R * Real.exp (R * sumDef_8 w)) (fun k i => (M.matrixLinearDef_1292 w u y i k).2) (tb w u (linear_recurrence_eq_lem_360 y) w fun _ => rfl) hn (by positivity) (by positivity)).mono ?_
    calc _ = R * R * X * (Real.exp (R * sumDef_8 w) * Real.exp (2 * sumDef_8 w) * 1) := by ring
      _ ≤ X * X * X * (Real.exp (R * sumDef_8 w) * Real.exp (2 * sumDef_8 w) * Real.exp (2 * sumDef_8 w)) := by gcongr; exact s1 w u
      _ ≤ X * X * X * (X * IsCoreArithmeticExistsPred460 R w) := mul_le_mul_of_nonneg_left (exp_le_lem_368 b ha core_arithmetic_le_lem_5916 u) (by positivity)
      _ = _ := by ring
  have gb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → AbelianHeightsNs314 (X ^ 6 * IsCoreArithmeticExistsPred460 R z) (G z) := fun z c v => by
    obtain ⟨w, u, e, y, t⟩ := zmodZmodDef (H := fun z => Θ (-z) * G z) (fun z c j => by
      rw [((M.convex_measure_exists_lem_240 z c).2 j).1, ← Matrix.mul_assoc, ← hT, ← h1, neg_add, neg_add_cancel_right]) c
    have e' : sumDef_8 w = sumDef_8 z := by simp only [sumDef_8, e]
    rw [show G z = Θ z * (Θ (-w) * G w) by rw [show Θ (-w) * G w = Θ (-z) * G z from t, ← Matrix.mul_assoc, ← h1, add_neg_cancel, h5, Matrix.one_mul]]
    refine ((tb z c v z fun _ => rfl).mul ((tb w u (linear_recurrence_eq_lem_360 y) (-w) fun _ => norm_neg _).mul (c' := R * Real.exp (R * sumDef_8 w)) (fun i k => (M.matrixLinearDef_1292 w u y i k).1) hn
      (by positivity) (by positivity)) hn (by positivity) (by positivity)).mono ?_
    rw [e']
    calc _ = R * R * R * X ^ 2 * (Real.exp (R * sumDef_8 z) * Real.exp (2 * sumDef_8 z) * Real.exp (2 * sumDef_8 z)) := by ring
      _ ≤ X * X * X * X ^ 2 * (X * IsCoreArithmeticExistsPred460 R z) := mul_le_mul (by gcongr) (exp_le_lem_368 b ha core_arithmetic_le_lem_5916 c) (by positivity) (by   positivity)
      _ = _ := by ring
  have xa : ∀ z ∈ U a, AnalyticAt ℂ (fun z => ∏ j, complexAnalyticDef_42 z j ^ R) z := (CoreArithmeticNs226.sum_prod_mem_of_mvpoly_poly_lem univ fun j _ => (co j).2.1.pow R).matrix_linear_eq_lem_6810 complex_analytic_le_lem_4 mvpoly_poly_eq_lem_1152.1
  choose P coeffDef_30 coreArithmeticDef_660 using fun (t : Fin q) (k : Fin n) => artin_galois_exists_lem_670 a L (fun z => (∏ j, complexAnalyticDef_42 z j ^ R) * (G' z * Θ z) t k) (X ^ 4)
    (fun z c => (xa z c).mul (core_arithmetic_eq_of_matrix_lem_842 (fun k i => (M.matrix_linear_eq_lem_6810 i k).2 z c) (h4 z) t k)) fun z c => ⟨by
      refine le_of_mul_le_mul_right ?_ (exp_le_lem_438 (R := R) (z := z))
      rw [norm_mul, mul_right_comm]
      nth_rw 1 [← exp_norm_prod_eq_lem_2]
      rw [← norm_mul, prod_eq_lem_358, norm_one, one_mul]; exact coreArithmeticDef_2492 z c t k, fun j => by simp only [poly_nat_deg_exists_lem_6, mp z c]⟩
  obtain ⟨B, hB, IsAbsLtPred38⟩ : ∃ B : V a → matrixDef_346 q n, (∀ z t k, B z t k = MvPolynomial.eval (complexAnalyticDef_42 z) (P t k) * ∏ j, (complexAnalyticDef_42 z j)⁻¹ ^ R) ∧
      ∀ z j, B (z + Pi.single j 1) = B z := ⟨fun z => .of fun t k => MvPolynomial.eval (complexAnalyticDef_42 z) (P t k) * ∏ j, (complexAnalyticDef_42 z j)⁻¹ ^ R, fun _ _ _ => rfl, fun z j => by simp only [poly_nat_deg_exists_lem_6]⟩
  have pB : ∀ t k, CoreArithmeticNs226 (a * L * R + a * (R * R)) (U a) f (B · t k) := fun t k =>
    ((CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (coeffDef_30 t k) fun j => (co j).2.1).mul ((CoreArithmeticNs226.sum_prod_mem_of_mvpoly_poly_lem univ fun j _ => (co j).2.2.pow R).mono (by simp))).congr fun z _ => hB z t k
  have ga := fun i k => (M.matrix_linear_eq_lem_6810 i k).1
  have mvpolyPolySuppDef_90 : ∀ k, GeneralPosition f G (a * L * R + a * (R * R)) fun i z => (G z * B z) i k := fun k => ⟨_, fun t => pB t k, fun _ _ _ => Matrix.mul_apply⟩
  have wp : ∀ j, ∀ z ∈ U a, G (z + Pi.single j 1) * B (z + Pi.single j 1) - Θ (z + Pi.single j 1) = T j * (G z * B z - Θ z) := fun j z c => by
    rw [IsAbsLtPred38, hp, ((M.convex_measure_exists_lem_240 z c).2 j).1, Matrix.mul_assoc, Matrix.mul_sub]
  have i0 : ∀ k i, MatrixLinearNs92 (2 * R) ∅ (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) fun z => (G z * B z) i k - Θ z i k := fun k i => by
    refine ⟨fun z c => ((mvpolyPolySuppDef_90 k).matrix_linear_eq_lem_6810 ga mvpoly_poly_eq_lem_1152 i z c).sub (h4 z i k), fun j _ z c ξ x => (core_arithmetic_eq_lem_16996 (W := fun z => G z * B z - Θ z) (wp j) c i k 3 x).trans
      (by rw [(M.threeSiteGhzOrWittVar j).1, zero_mul]; rfl), fun z c => ?_, fun j x => absurd x (notMem_empty j)⟩
    have u := abs_le_lem_168 c
    have y := exp_le_lem_438 (R := R) (z := z)
    have := (gb z u fun j => (c j).1.2).mul (M' := B z - G' z * Θ z) (c' := (9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L * IsCoreArithmeticExistsPred460 R z) (fun t k => by
      rw [Matrix.sub_apply, hB]; exact norm_prod_le_lem_2 (coreArithmeticDef_660 t k z fun j => (c j).1.1)) hq (by positivity) (by positivity) i k
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, (M.convex_measure_exists_lem_240 z u).1, Matrix.one_mul] at this
    refine this.trans ((mul_le_mul_of_nonneg_right matrix_linear_eq_lem_2478 (by positivity)).trans_eq ?_)
    rw [weighted_homog_sum_iff_lem]; ring
  choose v matrixLinearDef_1624 core_arithmetic_iff_lem_206 using fun k => ideal_exists_of_prime_lem ga mvpoly_poly_eq_lem_1152 IsMatrixSumEqPred2 (κ := absDef_436 3 (3 + 2 * R + 9)) (fun g B core_arithmetic_le_lem_1694 y2 h_val_hyp_172 => coreArithmeticDef_730 g B core_arithmetic_le_lem_1694 y2 fun z x y => h_val_hyp_172 z x (y.trans (by norm_num)))
    dp core_arithmetic_eq_lem_16174 (fun j => (co j).1) (mvpolyPolySuppDef_90 k) (polynomialRingsDef_1072 h1 h2 k) (i0 k) univ
  choose A polynomial_rings_eq_lem_1446 eA using matrixLinearDef_1624
  rw [card_univ, Fintype.card_fin] at polynomial_rings_eq_lem_1446 core_arithmetic_iff_lem_206
  refine ⟨fun z => .of fun t k => A k t z, fun t k => (polynomial_rings_eq_lem_1446 k t).mono core_arithmetic_le_lem_2382, fun z c i k => ?_⟩
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ((core_arithmetic_iff_lem_206 k i).congr (e' := fun z => (G z * (Matrix.of fun t k => A k t z) : CombinatoricsGraphNs978 n) i k - (1 : CombinatoricsGraphNs978 n) i k) fun z c => by
    simp only [piecewise_univ, h5, eA k i z c, Matrix.mul_apply, Matrix.of_apply]).fin c
  obtain ⟨w, w'⟩ := small (R := R) i.pos (hn.trans x0) (le_trans (by norm_num) (le_trans b x0)) x1 core_arithmetic_le_lem_306
  refine ⟨linear_recurrence_eq_lem_486.trans w, fun j => le_trans (le_of_eq ?_) ((linear_recurrence_eq_lem_500 j).trans (mul_le_mul_of_nonneg_right (w.trans w') (Real.exp_pos _).le))⟩
  rw [MatrixLinearNs1910, fderiv_sub_const]

end PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs2372
