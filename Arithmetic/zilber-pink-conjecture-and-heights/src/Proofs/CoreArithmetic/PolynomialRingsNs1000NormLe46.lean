import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1000
open Matrix Complex Filter Topology Metric PureShimura.L
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
open PureShimura.H
variable {D : PolynomialRingsNs280}

theorem norm_le_lem_46 {c : D.MatrixLinearNs1498} (h : MatrixLinearNs130 c) {ε : ℝ} (ε0 : 0 < ε) : ∃ (α : CoreArithmeticNs1920 D.n ℚ) (B : ℝ), D.MatrixLinearNs62 D α ∧
    ∀ y ∈ c.set, ‖matrix_linear_eq_lem_120 D α y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨π, p1, -, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := h
  obtain ⟨B, hB⟩ := c.IsMvpolyPolyCardExistsPred10
  obtain ⟨s, s0, s1⟩ := exists_rat_btwn (lt_min ε0 one_pos)
  have s2 : 0 < s := by exact_mod_cast s0
  have iso := matrix_linear_le_lem_512 s⁻¹ (inv_pos.2 s2)
  have k : (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) * π 4 = (s * s) • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, core_arithmetic_ne_zero_lem_70, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, core_arithmetic_ne_zero_lem_70, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.inv_zpow', neg_neg, _root_.zpow_two]
  generalize (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) = α at iso k
  have linear_recurrence_eq_lem_486 : ∀ j, submoduleMatrixMatrixDef_2 α *ᵥ (fun i => (c.N j i : ℝ)) = (s * s : ℝ) • fun i => (c.N j i : ℝ) := fun j => by
    have e : (fun i => (c.N j i : ℝ)) = matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (c.N j)) := funext fun i => (Rat.cast_intCast _).symm
    have e2 : α *ᵥ submoduleDef_248 (c.N j) = (s * s) • submoduleDef_248 (c.N j) := by
      rw [← p1 j, mulVec_mulVec, k, smul_mulVec]
    rw [e, matrix_eq_lem_1592, e2]
    exact funext fun i => by simp [matrix_linear_prop_of_prime_lem_26]
  obtain ⟨T, hT⟩ : ∃ T : IsPolynomialRingsEqPred490 D.n ℝ →L[ℝ] IsPolynomialRingsEqPred490 D.n ℝ, ∀ v, T v = submoduleMatrixMatrixDef_2 α *ᵥ v := ⟨LinearMap.toContinuousLinearMap (submoduleMatrixMatrixDef_2 α).mulVecLin, fun _ => rfl⟩
  refine ⟨α, ‖T‖ * B + ε * B, iso, fun y ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have b := hB t t0 x hx y ht
  have linear_recurrence_eq_lem_500 : T (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = (s * s : ℝ) • ∑ j, (t j / 2) • fun i => (c.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hT, linear_recurrence_eq_lem_486, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = S at b linear_recurrence_eq_lem_500
  have e1 : matrix_linear_eq_lem_120 D α y = T (y + S) - (s * s : ℝ) • S := by rw [map_add, linear_recurrence_eq_lem_500, add_sub_cancel_right, hT]; rfl
  have e2 : ‖S‖ ≤ B + ‖y‖ := by
    have := norm_sub_le (y + S) y
    rw [add_sub_cancel_left] at this
    linarith
  have matrix_linear_eq_lem_9940 : (s * s : ℝ) ≤ ε := (mul_le_of_le_one_left s0.le (lt_min_iff.1 s1).2.le).trans (lt_min_iff.1 s1).1.le
  have matrix_linear_eq_lem_662 := mul_le_mul matrix_linear_eq_lem_9940 e2 (norm_nonneg _) ε0.le
  have matrix_linear_eq_lem_8308 := norm_sub_le (T (y + S)) ((s * s : ℝ) • S)
  rw [norm_smul, Real.norm_of_nonneg (mul_self_nonneg _)] at matrix_linear_eq_lem_8308
  rw [e1]
  linarith [T.le_opNorm_of_le b]
theorem matrix_linear_eq_lem_8040 (γ : matrixLinearDef_768 D.n) : submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) = artinGaloisDef_1108 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem core_arithmetic_mem_lem_614 (α : CoreArithmeticNs1920 D.n ℚ) (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrix_linear_eq_lem_120 D (α * submoduleDef_162 γ) y = matrix_linear_eq_lem_120 D α (arithmeticAction γ y) := by
  show submoduleMatrixMatrixDef_2 (α * submoduleDef_162 γ) *ᵥ y = submoduleMatrixMatrixDef_2 α *ᵥ artinGaloisDef_1108 ℝ γ *ᵥ y
  rw [matrix_eq_lem_2850, matrix_linear_eq_lem_8040, mulVec_mulVec]
theorem det_eq_lem_318 {q : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} (h : MatrixLinearNs2350 D q α) {γ : matrixLinearDef_768 D.n} (g : IsMatrixLinearEqPred634 D.L D.y₀ γ) : MatrixLinearNs2350 D q (α * submoduleDef_162 γ) := by
  refine ⟨⟨(rank_mul_eq_left_of_isUnit_det _ α (isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 (R := ℚ) γ).1)).trans h.1.1, rfl,
    MatrixLinearNs2814.mul h.1.2.2.1 (matrix_linear_eq_lem_11240 g), fun y hy => ?_⟩, fun i j => ?_⟩
  · show matrix_linear_eq_lem_120 D (α * submoduleDef_162 γ) y ∈ D.X
    rw [core_arithmetic_mem_lem_614]
    exact h.1.2.2.2 _ (ComplexAnalyticNs6.WittSubspaceNs1056.polynomial_rings_mem_lem_578 g hy)
  rw [mul_apply]
  refine Finset.sum_induction _ (fun x : ℚ => x.den ∣ q) (fun a b ha hb => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb))
    (one_dvd q) fun k _ => (Rat.mul_den_dvd _ _).trans ?_
  rw [show (submoduleDef_162 γ k j).den = 1 from Rat.den_intCast _, mul_one]
  exact h.2 i k

end PureShimura.Z.PolynomialRingsNs1000
