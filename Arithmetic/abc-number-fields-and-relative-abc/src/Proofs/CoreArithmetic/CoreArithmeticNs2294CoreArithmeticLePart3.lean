import Proofs.CoreArithmetic.CoreArithmeticNs3278CombinatoricsGraphNs232Part3

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3278.CombinatoricsGraphNs232.CoreArithmeticNs2294
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786

theorem core_arithmetic_le_lem_2350 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤
    2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have matrix_linear_eq_lem_9940 : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem core_arithmetic_eq_lem_2790 : IsCoreArithmeticLePred208 := by
  intro A d n W
  have hB := W.val_fld_6034
  have h_le_hyp_6700 : (20 : ℝ) ≤ W.t := by
    have h := hB.prop_fld_270.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < W.t := by linarith
  have mvpoly_poly_eq_lem_1986 : 1 ≤ W.b := by have := hB.prop_fld_530; omega
  have hη : IsConvexMeasureLePred W.t = (W.t ^ 2)⁻¹ := by
    show W.t⁻¹ ^ 2 = _
    rw [inv_pow]
  have h_lt_hyp_658 : 0 < IsConvexMeasureLePred W.t := by rw [hη]; positivity
  have h_log_hyp_470 : IsConvexMeasureLePred W.t * W.t ^ 2 = 1 := by rw [hη]; field_simp
  have h_log_le_hyp_702 : (400 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have h_le_hyp_8704 : IsConvexMeasureLePred W.t ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left h_log_le_hyp_702 h_lt_hyp_658.le]
  have h_lt_hyp_54 : IsConvexMeasureLePred W.t < 1 / 4 := by linarith
  have h_log_le_hyp_1054 : (20 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) mvpoly_poly_eq_lem_1986
    rw [pow_one] at this
    linarith
  have h_log_lt_hyp_40 : 0 < W.t ^ W.b := by linarith
  have hs := abs_sum_le_lem_138 (θ := 1 / 2) (η := IsConvexMeasureLePred W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    h_lt_hyp_658 h_lt_hyp_54 h_log_lt_hyp_40
  have hmem := combinatorics_graph_le_lem_624 (θ := 1 / 2) (η := IsConvexMeasureLePred W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    h_lt_hyp_658 h_lt_hyp_54 h_log_lt_hyp_40
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := MatrixLinearNs1650.CoreArithmeticWindowsNs.sum_le_lem_578 h_lt_hyp_658 h_lt_hyp_54 hΛ
  have hk : ackermannBound W.t W.Λ = ∑ l ∈ core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred W.t) (W.t ^ W.b),
      MatrixLinearNs370.lo (IsConvexMeasureLePred W.t) l ^ 2 * MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred W.t) := rfl
  have h_step_hyp_880 : MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ = MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t)
      (core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred W.t) (W.t ^ W.b)) := rfl
  rw [← hk] at hs
  replace hX : ackermannBound W.t W.Λ ≤ MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ ∧
      MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ ≤ (1 + IsConvexMeasureLePred W.t) ^ 2 * ackermannBound W.t W.Λ := hX
  have h_log_le_hyp_68 : W.t ^ W.b ≤ ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) := convex_measure_le_lem_3932
  have h_log_lt_hyp_44 : ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one h_log_lt_hyp_40.le
  set L := W.t ^ W.b with hL
  set K := ackermannBound W.t W.Λ with hK
  set X := MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ with h_step_hyp_53260
  set η := IsConvexMeasureLePred W.t with h_step_hyp_62146
  set lam := ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) with val_fld_4140
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have h_le_hyp_2764 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have h_le_hyp_13394 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have h_le_hyp_13068 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have artin_galois_eq_lem_1644 : 0 ≤ lam := by positivity
  have h_le_hyp_3826 : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have tensor_liouville_le_lem_126 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right tensor_liouville_le_lem_126 K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left h_le_hyp_13068 (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_2350 h_lt_hyp_658.le h_le_hyp_8704) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul h_log_le_hyp_68 h_log_le_hyp_68 h_log_lt_hyp_40.le artin_galois_eq_lem_1644
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) =
        (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end Arithmetic2.E.CoreArithmeticNs3278.CombinatoricsGraphNs232.CoreArithmeticNs2294
