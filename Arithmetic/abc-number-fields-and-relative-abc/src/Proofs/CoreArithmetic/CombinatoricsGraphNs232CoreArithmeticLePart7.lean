import Proofs.CoreArithmetic.CoreArithmeticNs3278CombinatoricsGraphNs232Part3
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs638SumLe740

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3278.CombinatoricsGraphNs232
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

private theorem core_arithmetic_le_of_prime_lem_6 {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primeDef_198 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime :=
      Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

private theorem core_arithmetic_le_of_abs_lem_24 (n k t J lam L ackermannBound card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t)
    (matrix_eq_zero_lem_168 : 20 ≤ J)
    (h_le_hyp_6268 : t ^ 7 ≤ J) (hL : 0 ≤ L) (h_le_hyp_606 : L ≤ lam)
    (h_le_hyp_8318 : |ackermannBound - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (core_arithmetic_exists_lem_758 : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * ackermannBound) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * ackermannBound) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤
        n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have ConvexMeasureNs1902 : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have val_fld_3528 : 0 ≤ t⁻¹ ^ 2 := by positivity
  have h_norm_le_hyp_56 : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL h_le_hyp_606 2
  rw [abs_le] at h_le_hyp_8318
  have h_step_hyp_50598 : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right h_norm_le_hyp_56 (sq_nonneg L)
  have mvpolyPolySqrtDef : 0 ≤ ackermannBound := by nlinarith [sq_nonneg L]
  have h_le_hyp_12196 : ackermannBound ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have MatrixLinearNs766 : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have val_fld_5610 : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) val_fld_5610 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with h_step_hyp_55996
  have CoreArithmeticNs3418 : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX MatrixLinearNs766 (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have h_le_hyp_664 : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) matrix_eq_zero_lem_168 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have matrix_linear_eq_lem_9940 : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_6268 (sq_nonneg J)
      nlinarith
    have matrix_linear_eq_lem_662 : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have PolynomialRingsNs498 : 0 ≤ n * lam ^ 2 := by positivity
  have h_step_hyp_62210 : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P =
      n * lam ^ 2 * (Q / P) := by
    rw [h_step_hyp_55996]; ring
  have IsSumExistsPred156 : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have MatrixLinearNs352 : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left IsSumExistsPred156 PolynomialRingsNs498
  have T1 : t⁻¹ ^ 2 * (n * ackermannBound) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_hyp_12196 hn) val_fld_3528
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) =
      n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have h_le_hyp_14044 : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg PolynomialRingsNs498 (div_nonneg CoreArithmeticNs3418 P0.le)
  rw [h_step_hyp_62210]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * ackermannBound) := mul_nonneg val_fld_3528 (mul_nonneg hn mvpolyPolySqrtDef)
    linarith
  · linarith

theorem core_arithmetic_eq_lem_21148 : IsCoreArithmeticEqPred1096 := by
  intro h_step_hyp_23234 A d n W
  have hB := W.val_fld_6034
  have hT := W.val_fld_4452
  have matrix_eq_zero_lem_168 : (0 : ℝ) ≤ W.J := by linarith [hB.combinatorics_graph_le_lem_480]
  have hη := log_le_lem_1144 hT.abs_le_lem_2164
  obtain ⟨𝒥, h_measurable_hyp_16, -⟩ := hT.IsAbsExistsPred204
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 (IsConvexMeasureLePred W.t) x ≤ ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast convex_measure_le_lem_3932)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k coeff_ne_zero_of_val_lem ha hk
    obtain ⟨hc, h1, h2⟩ := core_arithmetic_le_of_prime_lem_6 matrix_eq_zero_lem_168 hP
    obtain ⟨h_det_le_hyp, hζ⟩ := h_measurable_hyp_16 P h1 h2
    have primeZmodDef_58 : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := h_step_hyp_23234 coeff_ne_zero_of_val_lem a ha k (P : ℕ) (A.res P) (IsConvexMeasureLePred W.t) W.Λ (𝒥 P h1 h2)
        ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) h_det_le_hyp hη.1 hη.2
      hl primeZmodDef_58
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.combinatorics_graph_le_lem_480; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) ^ 2 := by positivity
    have log_height_le_lem_26 : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤
            2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.cardDef_92 k (∑ q, (a q : ℝ)) = IsConvexMeasureLePred W.t * (n * ackermannBound W.t W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) ^ 2 /
            (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl log_height_le_lem_26) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ W.t := hB.prop_fld_270.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h_le_hyp_9176 : (20 : ℝ) ≤ W.t := by linarith
    have h_le_hyp_6268 : W.t ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.prop_fld_530; omega)) hB.prop_fld_18
    have hL : 0 < W.t ^ W.b := by positivity
    have hsq := abs_sum_le_lem_138 (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * W.t ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := core_arithmetic_le_of_abs_lem_24 n k W.t W.J ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) (W.t ^ W.b) (ackermannBound W.t W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) h_le_hyp_9176 hB.combinatorics_graph_le_lem_480 h_le_hyp_6268 hL.le convex_measure_le_lem_3932 hsq
          (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end Arithmetic2.E.CoreArithmeticNs3278.CombinatoricsGraphNs232
