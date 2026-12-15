import Proofs.MatrixLinear.CoreArithmeticNs3758AbsNeZero
import Proofs.TensorLiouville.CombinatoricsGraphNs1064AbsPred2

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.CoreArithmeticNs3758
open Matrix Complex Filter Topology PureShimura.L
open NormedSpace (exp)
variable {D : PolynomialRingsNs280} {m : ℕ} (N : Fin m → IsPolynomialRingsEqPred490 D.n ℤ)

theorem sum_eq_lem_1310 (z : Fin m → ℂ) : (∑ j, z j • fun i => (N j i : ℂ)) =
    mvpoly_poly_eq_lem_10 (∑ j, (z j).re • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j))) + I • mvpoly_poly_eq_lem_10 (∑ j, (z j).im • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j))) :=
  funext fun i => Complex.ext (by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248]) (by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248])
theorem core_arithmetic_eq_of_matrix_lem_184 (t : Fin m → ℝ) : (∑ j, (I * t j) • fun i => (N j i : ℂ)) = I • mvpoly_poly_eq_lem_10 (∑ j, t j • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j))) :=
  funext fun i => Complex.ext (by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248]) (by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248])
theorem matrix_sum_eq_zero_lem_8 (x : IsPolynomialRingsEqPred490 D.n ℤ) : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 x)) = (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ x) :=
  Matrix.ext fun p q => by
    simp only [ad, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id, Rat.cast_intCast]

variable {N} {x₀ E w : IsPolynomialRingsEqPred490 D.n ℝ} (M : CombinatoricsGraphNs324 D) (m0 : x₀ ∈ D.X) (T : A.CoreArithmeticNs1322 (polynomial_rings_eq_lem_48 D x₀) x₀ E w)
include M m0 T
theorem matrix_linear_le_lem_2088 {a b c : IsPolynomialRingsEqPred490 D.n ℝ} (ha : a ∈ A.ev w 2) (hb : b ∈ A.ev w 2) (hc : c ∈ A.ev w 2) :
    ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 ∧ ad D.L ℂ (mvpoly_poly_eq_lem_10 a) * ad D.L ℂ (mvpoly_poly_eq_lem_10 b) * ad D.L ℂ (mvpoly_poly_eq_lem_10 c) = 0 := by
  have : ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 := mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact T.convexMeasureDef_696 (M.convexMeasureDef_606 x₀ m0) ha hb hc v)
  have k := congrArg ofRealHom.mapMatrix this
  rw [map_mul, map_mul, map_zero] at k
  rw [matrix_eq_lem_400, matrix_eq_lem_400, matrix_eq_lem_400]
  exact ⟨this, k⟩

variable (hN : ∀ j, matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) ∈ A.CoreArithmeticNs100 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D x₀) x₀ w 0)
include hN
theorem polynomialRingsDef_124 (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.matrixLinearDef_184 (hN i).1 (hN j).1
  have b := (matrix_linear_le_lem_2088 M m0 T (hN i).1 (hN j).1 (hN k).1).1
  rw [matrix_sum_eq_zero_lem_8, matrix_sum_eq_zero_lem_8, matrix_sum_eq_zero_lem_8, ← map_mul, ← map_mul] at b
  rw [matrix_sum_eq_zero_lem_8, show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (tac_step_4 : ∀ x ∈ D.X, ∀ Y ∈ A.CoreArithmeticNs100 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D x₀) x₀ w 0, ∃ y, D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 Y) x y ∧
  A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D x) (y + (2 : ℝ)⁻¹ • Y) (y + (2 : ℝ)⁻¹ • Y) ≤ B)
include tac_step_4
theorem nat_deg_exists_lem_2 (ev : IsContSubmoduleExpEqZeroPred) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.SchemesCurvesNs116 (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j).1
  have b := A.sum_mem_lem_1728 hN h
  rw [sum_eq_lem_1310]
  generalize ∑ j, (z j).re • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) = S at a
  generalize ∑ j, (z j).im • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) = Y at b
  obtain ⟨y, k, -⟩ := tac_step_4 x hx Y b
  have c : ad D.L ℂ (mvpoly_poly_eq_lem_10 S) *ᵥ mvpoly_poly_eq_lem_10 Y = 0 := (matrix_linear_mem_lem_1208 S Y).trans ((congrArg mvpoly_poly_eq_lem_10 (T.matrixLinearDef_184 a b.1)).trans (map_zero (matrixLinearDef_406 _)))
  have e : D.e2 (mvpoly_poly_eq_lem_10 S + I • mvpoly_poly_eq_lem_10 Y) = D.e2 (mvpoly_poly_eq_lem_10 S) * D.e2 (I • mvpoly_poly_eq_lem_10 Y) := (congrArg matrixLinearDef_1088 (matrix_linear_eq_lem_7480 _ _)).trans (core_arithmetic_eq_lem_11994
    (sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, mulVec_smul, c, smul_zero, sum_eq_zero_lem_176]))
    (by simp only [matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, (matrix_linear_le_lem_2088 M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, (matrix_linear_le_lem_2088 M m0 T a a b.1).2, smul_zero]))
  have := matrix_linear_iff_lem_826 (g := D.e2 (I • mvpoly_poly_eq_lem_10 Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (matrix_linear_le_lem_2088 M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem IsMvpolyPolyCardExistsPred10 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (matrix_linear_mem_of_norm_lem_8 : IsInfPlaceExistsPred6) {K : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.SchemesCurvesNs116 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := matrix_linear_mem_of_norm_lem_8 D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b := A.sum_mem_lem_1728 hN h
  obtain ⟨y', k', q⟩ := tac_step_4 x (cp.2 hx) _ b
  rw [core_arithmetic_eq_of_matrix_lem_184] at k
  obtain rfl := (((artinGaloisDef_260 D).2.2 x (cp.2 hx)).2.2.2 _ y ((artinGaloisDef_260 D).1 _ (by
    rw [matrix_linear_eq_zero_lem_1314, smul_pow, pow_three' (ad D.L ℂ _), (matrix_linear_le_lem_2088 M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rw [ideal_eq_lem_78] at q
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) from
    funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

omit M m0 T hN tac_step_4
theorem coeff_eq_lem_8 (s2 : MatrixLinearNs2372.CoreArithmeticNs2740) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (sp : InjStruct50) (sl : IsAbsSumExistsPred12) (tr : IsSumLtPred2) (ev : IsContSubmoduleExpEqZeroPred) (lt : LT) (matrix_linear_mem_of_norm_lem_8 : IsInfPlaceExistsPred6) (cn : IsDiffAbsExistsPred) :
    CombinatoricsGraphNs1064.IsTensorLiouvilleEventuallyPred12 := fun D P c U y₁ 𝒰 c0 norm_sum_eq_lem_28 h => by
  have M : CombinatoricsGraphNs324 D := matrixLinearDef_510 sp sl tr ev lt
  obtain ⟨φ, R⟩ := IsMvpolyPolyCoeffNeZeroPred (D := D)
  obtain ⟨bs, χ, C, matrix_linear_le_lem_1950, h0, matrix_linear_exists_lem_470⟩ := zmodZmodDef s2 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, z0, T, linear_recurrence_eq_lem_360, mvpolyPolyDef_182, v0, vr, combinatoricsGraphDef_88, hs, tac_step_4, fin⟩ := M.ideal_exists_of_prime_lem bs 𝒰 c0 h0 (S := matrixLinearDef_666 U) (matrix_linear_iff_lem_510 norm_sum_eq_lem_28.2.1)
    (matrix_linear_mem_of_submodule_lem_232 norm_sum_eq_lem_28.2.2) (h.mono fun y k => ⟨k.1.1, k.1.2, matrix_linear_exists_lem_470 y k.2⟩) R matrix_linear_le_lem_1950
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := T.matrix_linear_eq_of_matrix_lem_4 (M.convexMeasureDef_606 x₀ m0) rfl linear_recurrence_eq_lem_360
  have cp : IsCompact (D.submoduleAbsDef U y₁ ∩ Metric.closedBall x₀ 1) ∧ D.submoduleAbsDef U y₁ ∩ Metric.closedBall x₀ 1 ⊆ D.X :=
    ⟨(isCompact_closedBall x₀ 1).inter_left (M.cl.inter ((matrixLinearDef_666 U).closed_of_finiteDimensional.preimage
      (continuous_sub_right y₁))), fun _ k => k.1.1⟩
  have k : ∀ U', U ≤ U' → ∃ a : D.MatrixLinearNs1498, a.K = D.submoduleAbsDef U y₁ ∩ Metric.closedBall x₀ 1 ∧ ∃ (k : Fin a.m → ℕ)
      (c : Fin a.m → IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] ℝ), (∀ j, submoduleDef_248 (a.N j) ∈ U' ∧ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (a.N j)) ∈ A.ev w 2) ∧
      (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ V (k j) ⊓ matrixLinearDef_666 U', c j v = 0) ∧
      ∀ v ∈ V r ⊓ matrixLinearDef_666 U', v = ∑ j, c j v • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (a.N j)) := fun U' le => by
    have e : ∀ k, matrixLinearDef_666 (artin_galois_le_lem_2234 (V k) ⊓ U') = V k ⊓ matrixLinearDef_666 U' := fun k => by rw [submodule_eq_lem_226, matrix_linear_exists_of_submodule_lem_4 (combinatoricsGraphDef_88 k)]
    obtain ⟨m, N, k, c, a1, a2, a3⟩ := cn _ r (fun k => artin_galois_le_lem_2234 (V k) ⊓ U') s O (fun _ _ u _ v => ⟨mvpolyPolyDef_182 u v.1, v.2⟩)
      (le_bot_iff.1 (matrix_linear_iff_lem_238.1 ((e 0).le.trans (inf_le_left.trans (v0.le.trans bot_le))))) fun i u =>
        ⟨(e _).ge ⟨(hs i u).1.1, matrix_linear_iff_lem_238.2 le (hs i u).1.2⟩, fun n => (hs i u).2.1 ((e _).le n).1, (hs i u).2.2.1⟩
    have hN : ∀ j, matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) ∈ A.CoreArithmeticNs100 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D x₀) x₀ w 0 := fun j =>
      let ⟨t, t0, u⟩ := (a2 j).2.2.1
      (hs _ (a2 j).1).2.2.2 _ (a2 j).2.1.1 t t0 u
    exact ⟨⟨m, N, _, cp, a1, polynomialRingsDef_124 M m0 T hN, nat_deg_exists_lem_2 M m0 T hN tac_step_4 ev, IsMvpolyPolyCardExistsPred10 M m0 T hN tac_step_4 artinGaloisDef_260 matrix_linear_mem_of_norm_lem_8 cp⟩, rfl, k, c,
      fun j => ⟨(a2 j).2.1.2, (hN j).1⟩, fun j => ⟨(a2 j).1, (a2 j).2.2.2.1, fun v u => (a2 j).2.2.2.2 v ((e _).ge u)⟩,
      fun v u => a3 v ((e _).ge u)⟩
  obtain ⟨a, h_mvpoly_poly_hyp_122, matrixLinearDef_800, matrix_deriv_coeff_eq_lem, a1, a2, a3⟩ := k U le_rfl
  obtain ⟨b, -, -, IsCoreArithmeticLtPred24, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516⟩ := k ⊤ le_top
  have nb := Metric.closedBall_mem_nhds x₀ one_pos
  refine ⟨a, b, x₀, (2 : ℝ)⁻¹ • w, ⟨⟨m0, (matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 m0)).2 p1⟩, ?_, mulVec_injective (funext fun v => ?_), fun v =>
    (core_arithmetic_ne_zero_lem_70 v).trans ⟨fun u => ?_, fun u => Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (mvpoly_poly_eq_lem_1986 j).2) u⟩⟩,
    fun j => (a1 j).imp_right (core_arithmetic_ne_zero_lem_70 _).2, h_mvpoly_poly_hyp_122.le.trans Set.inter_subset_left, h_mvpoly_poly_hyp_122.ge ⟨⟨m0, z0⟩, mem_of_mem_nhds nb⟩,
    h_mvpoly_poly_hyp_122 ▸ inter_mem_nhdsWithin _ nb, fun R O' o => (fin _ matrixLinearDef_800 matrix_deriv_coeff_eq_lem a2 R _ (inter_mem o nb)).mono
      fun y ⟨x, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, Y, u4, h_lt_hyp_1872, h_eq_hyp_2792⟩ => ⟨x, ⟨u1.1, h_mvpoly_poly_hyp_122.ge ⟨⟨core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩, u1.2⟩⟩, _, h_lt_hyp_1872, ?_⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact matrix_linear_le_lem_512 v
  · rw [polynomial_rings_eq_lem_3516 v ⟨vr.ge u, matrix_linear_mem_lem_2534⟩]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, core_arithmetic_eq_of_matrix_lem_184, ← a3 Y u4]
    exact h_eq_hyp_2792

end PureShimura.N.CoreArithmeticNs3758
