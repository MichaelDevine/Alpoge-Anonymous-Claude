module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGalois2674
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLt
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsLe1342
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogLe956
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart16
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart13
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart14
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ExpExistsPrime
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Mono
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbsLe1140
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumExists180
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsZmod32

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem core_arithmetic_le_of_log_zmod_lem_4 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {q : ℕ} [NeZero q] {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X)
    {Γ : Type} (f : ZMod q → Γ) {T : ℝ} (hT : Real.log q ≤ T) : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W fun ω => f (X ω)) ≤ √T := by
  have hL : Loc X := hX.1
  have h_mem_hyp_862 : Loc fun ω => f (X ω) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun ω => f (X ω)) X := fun ω ω' h => by simp only [h]
  have h1 := convex_measure_eq_lem_5852 (W := W) h_mem_hyp_862
  have h2 := convex_measure_eq_lem_470 (W := W) hL h_eq_hyp_9734
  have h3 := convex_measure_eq_lem_5852 (W := W) hL
  have h4 : H X = Real.log q := by rw [hX.H, ZMod.card]
  have hcs := abs_le_lem_606 (IsMvpolyPolyIdealEqZeroPred12 W X) (IsMvpolyPolyIdealEqZeroPred12 W fun ω => f (X ω))
  have h_step_hyp_15810 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W fun ω => f (X ω)) ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W X) := by
    rcases (convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W fun ω => f (X ω))).eq_or_lt with h | h
    · rw [← h]; exact convex_measure_eq_zero_lem_728 _
    · nlinarith [le_abs_self (tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W X) (IsMvpolyPolyIdealEqZeroPred12 W fun ω => f (X ω))), convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W X)]
  calc norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W fun ω => f (X ω)) ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W X) := h_step_hyp_15810
    _ = √(H X) := by rw [← h3, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
    _ ≤ √T := Real.sqrt_le_sqrt (by rw [h4]; exact hT)

theorem zmod_le_lem_58 {p a n' : ℕ} [NeZero p] (hn : n' ≤ a) (x : ZMod (p ^ a)) : x.val / p ^ n' < p ^ (a - n') :=
  Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' hn]; exact ZMod.val_lt x)

theorem zmod_eq_lem_976 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {p a n' : ℕ} [NeZero p] (hn : n' ≤ a)
    (X : towerBound → ZMod (p ^ a)) : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => (X ω).val / p ^ n') =
      IsMvpolyPolyIdealEqZeroPred12 W (fun ω => (((X ω).val / p ^ n' : ℕ) : ZMod (p ^ (a - n')))) := by
  refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => by simp only [h])
  have h' := congrArg ZMod.val h
  simp only [ZMod.val_natCast_of_lt (zmod_le_lem_58 hn _)] at h'
  exact h'

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_7762 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.ConvexMeasureNs1206 sc q a) : (h ▸ J).Y = J.Y := by
  subst h; rfl

theorem artinGaloisDef_14 (hH : IsExpGaloisExistsPred) (hR : IsPrimeCardExistsPred2) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : TowerConstants g Lp), t.n ≤ sc.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) →
    ∀ (k n' : ℕ), t.n ≤ n' → n' ≤ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k →
      ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.ConvexMeasureNs1206 sc ((q₀ : ℕ) ^ k) (t.trunc t.n).convex_measure_eq_lem_2594) (X : towerBound → ZMod ((q₀ : ℕ) ^ k)), MatrixLinearNs1134 X →
      tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc.T := by
  obtain ⟨matrixDef_284, h_le_hyp_11758⟩ := CoreArithmeticNs884.log_card_le_lem_184 hR
  obtain ⟨cS, hS⟩ := exp_exists_of_prime_lem_2 hH matrixDef_284
  refine ⟨max cS 6, ?_⟩
  intro w sc g h_card_lt_hyp q₀ hq₀ Lp t core_arithmetic_eq_lem_4152 h_le_hyp_860 k n' hn' h_step_hyp_34692 polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42 J X hX
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have h_step_hyp_13584 : ConvexMeasureNs326 6 sc g := ConvexMeasureNs326.mono (le_max_right _ _) h_card_lt_hyp
  have h_log_hyp_70 : Real.log (((q₀ : ℕ) ^ k : ℕ) : ℝ) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_le_iff_le_exp (pow_pos (by exact_mod_cast q₀.2.pos) k)]; exact mvpoly_poly_ideal_exists_lem_42
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ √sc.T :=
    core_arithmetic_le_of_log_zmod_lem_4 _ hX (fun x => x.val / (q₀ : ℕ) ^ n') h_log_hyp_70
  rcases Nat.eq_zero_or_pos t.n with h0 | hpos
  · have he : sc.e ≤ (sc.T ^ 6)⁻¹ := h_step_hyp_13584.1.1
    have he0 : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
    have hz : (t.trunc t.n).convex_measure_eq_lem_2594 = 0 := by
      funext m μ
      simp [WittSubspaceNs8.convex_measure_eq_lem_2594, TowerConstants.trunc, h0]
    have hg := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w J hX
    have h_step_hyp_49946 : sumIntegralDef sc.n (t.trunc t.n).convex_measure_eq_lem_2594 (t.trunc t.n).convex_measure_eq_lem_2594 = 0 := by
      rw [hz]; simp [sumIntegralDef]
    rw [h_step_hyp_49946, sub_zero] at hg
    have hn2 : norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 ≤ 100 * sc.e * sc.T := le_trans (le_abs_self _) hg
    have h_ideal_eq_hyp_18 : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    have h_mem_hyp_1250 : norm_integral_eq_of_measurable_lem (J.Y X) ≤ √(100 * sc.e * sc.T) := by
      rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (J.Y X))]; exact Real.sqrt_le_sqrt hn2
    have val_fld_6406 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have key : 100 * sc.e * sc.T * sc.T * sc.T ^ 2 ≤ 1 := by
      calc 100 * sc.e * sc.T * sc.T * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
        _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 4) := mul_le_mul_of_nonneg_right val_fld_6406 (by positivity)
        _ = sc.e * sc.T ^ 6 := by ring
        _ ≤ 1 := h_ideal_eq_hyp_18
    calc tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω => (X ω).val / (q₀ : ℕ) ^ n')
        ≤ |tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω => (X ω).val / (q₀ : ℕ) ^ n')| := le_abs_self _
      _ ≤ norm_integral_eq_of_measurable_lem (J.Y X) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω => (X ω).val / (q₀ : ℕ) ^ n') := abs_le_lem_606 _ _
      _ ≤ √(100 * sc.e * sc.T) * √sc.T := mul_le_mul h_mem_hyp_1250 h_ne_zero_hyp_980 (convex_measure_eq_zero_lem_728 _) (Real.sqrt_nonneg _)
      _ = √(100 * sc.e * sc.T * sc.T) := (Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) he0) h_lt_hyp_1728.le) _).symm
      _ ≤ √((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt (by
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]; exact key)
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  · have h_step_hyp_28676 : ConvexMeasureNs326 cS sc g := ConvexMeasureNs326.mono (le_max_left _ _) h_card_lt_hyp
    have h_le_hyp_15356 : sc.T ^ 6 ≤ g.β := h_step_hyp_13584.2.2.2.1
    have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    have h_mem_hyp_2608 : 0 ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
    have h_step_hyp_72 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg h_mem_hyp_2608 _)) polynomial_rings_le_of_mvpoly_poly_lem_152
    obtain ⟨sc', L, G₀, e₀, ε₀, κ, MatrixLinearNs1768, MatrixLinearNs1444, h_step_hyp_20162, hq, h_le_hyp_7124, hk, hT', hN1, hN2, hβ, matrix_linear_eq_zero_lem_1192, h_le_hyp_5262, hκ, h_le_hyp_7824, hω, hn, hlo,
      hY, h_step_hyp_26376, hee, h_step_hyp_40434, h_mem_hyp_2746, prod_prop_lem, hnorm, h_step_hyp_33948, J', hJ'⟩ :=
      hS w sc g h_step_hyp_28676 q₀ hq₀ Lp t core_arithmetic_eq_lem_4152 hpos h_le_hyp_860 k h_step_hyp_72 mvpoly_poly_ideal_exists_lem_42
    subst hk
    subst hq
    have h_step_hyp_29244 : 0 < L.n := h_le_hyp_7124 ▸ hpos
    have prop_fld_1452 : L.n ≤ n' := h_le_hyp_7124 ▸ hn'
    have h_log_hyp_218 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T := by
      simpa [Nat.cast_pow] using h_log_hyp_70
    have h_step_hyp_61424 : MatrixLinearNs1134 (matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0)) := L.core_arithmetic_le_lem_5482 (Nat.zero_le _)
    have polynomial_rings_eq_lem_1442 : 0 < (L.q₀ : ℕ) := L.q₀.2.pos
    have h_card_hyp_60 : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
      rw [ZMod.card]
      refine le_trans (Real.log_le_log (by positivity) ?_) h_log_hyp_218
      exact_mod_cast Nat.pow_le_pow_right polynomial_rings_eq_lem_1442 (Nat.sub_le _ _)
    have h_step_hyp_29060 : Loc fun ω =>
        (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) := by
      obtain ⟨I, hI⟩ := h_step_hyp_61424.1
      refine ⟨I, ?_⟩
      intro x y h
      simp only [hI h]
    have h_le_hyp_10642 := le_trans (log_card_sum_le_lem_20 h_step_hyp_29060) h_card_hyp_60
    have h_le_hyp_8720 := h_le_hyp_11758 w sc sc' g Lp t L G₀ e₀ ε₀ h_step_hyp_20162 hT' hN1 hN2 hβ matrix_linear_eq_zero_lem_1192 h_step_hyp_29244 h_log_hyp_218 MatrixLinearNs1768 MatrixLinearNs1444 hnorm n' prop_fld_1452 h_step_hyp_34692 κ h_le_hyp_5262
      hκ (fun k _ matrix_linear_eq_lem_14132 => h_step_hyp_33948 _ _ h_step_hyp_29060 h_le_hyp_10642 _ _ _ (L.core_arithmetic_le_lem_5482 matrix_linear_eq_lem_14132.le))
    obtain ⟨J₁, hJ₁⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w J hω hn hlo hY h_step_hyp_26376 hee h_step_hyp_40434 h_mem_hyp_2746 prod_prop_lem
    have hst : (t.trunc t.n).convex_measure_eq_lem_2594 = (t.trunc L.n).convex_measure_eq_lem_2594 := by rw [h_le_hyp_7124]
    have matrix_linear_mem_lem_1702 := core_arithmetic_le_of_log_card_lem_4 w (hst ▸ J₁) J' hX h_step_hyp_61424
      (fun x => ((x.val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (le_trans h_card_hyp_60 h_step_hyp_26376)
    rw [CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_7762, hJ₁, hJ'] at matrix_linear_mem_lem_1702
    rw [zmod_eq_lem_976 _ h_step_hyp_34692 X]
    calc _ ≤ _ := matrix_linear_mem_lem_1702
      _ ≤ 1 / (2 * sc.T) + 1 / (2 * sc.T) := add_le_add (by rw [convex_measure_eq_lem_500]; exact h_le_hyp_8720) h_le_hyp_7824
      _ = 1 / sc.T := by field_simp; ring

end AnalyticZeroFree
