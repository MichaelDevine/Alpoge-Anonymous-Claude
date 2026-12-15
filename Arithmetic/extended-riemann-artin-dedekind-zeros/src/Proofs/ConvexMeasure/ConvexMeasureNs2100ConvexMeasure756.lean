module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs966ConvexMeasureEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2100

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_prop_lem_756 {c c' : ℕ} (hcc : c ≤ c') {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hT : (100 : ℝ) ≤ sc.T)
    (h_mem_hyp_3552 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_step_hyp_49496 σ : Type} [Fintype σ] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : ConvexMeasureNs1776 c' sc g e st m l L q₀ N Q H) :
    ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_mem_hyp_1064 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ val_fld_5822 hcc
  have h_step_hyp_61750 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_hyp_3552 hcc
  refine { h with convex_measure_le_lem_1188 := fun α => ?_, prop_fld_278 := fun α => ?_, prop_fld_720 := fun α => ?_, val_fld_5682 := fun π => ?_ }
  · have h1 := h.convex_measure_le_lem_1188 α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.prop_fld_278 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.prop_fld_720 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.val_fld_5682 π
    have hH : 0 ≤ H := le_trans zero_le_one h.convex_measure_eq_zero_lem_708
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

theorem matrix_linear_eq_lem_6056 {c : ℕ} (hc : 1 ≤ c) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hR : ConvexMeasureNs326 c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (h_mem_hyp_3552 : Real.log (g.β * sc.T) ≤ Θ) (h_le_hyp_15186 : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_13692
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
    linarith
  have h_le_hyp_5008 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨h_le_hyp_13692, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.combinatorics_graph_le_lem_1604
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.log_le_lem_1052
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have val_fld_2938 : (1 : ℝ) ≤ sc.G := le_trans val_fld_5822 sc.polynomial_rings_le_lem_1844
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha val_fld_2938) val_fld_5822
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

theorem convex_measure_le_lem_584 {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

theorem convex_measure_le_lem_1440 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (f C : w.A.M.F) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * tensorLiouvilleDef_126 f C - a ^ 2 * norm_integral_eq_of_measurable_lem C ^ 2 ≤ norm_integral_eq_of_measurable_lem f ^ 2 := by
  have h1 : tensorLiouvilleDef_126 f C ≤ norm_integral_eq_of_measurable_lem f * norm_integral_eq_of_measurable_lem C := le_trans (le_abs_self _) (abs_le_lem_606 f C)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * a)
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem f - a * norm_integral_eq_of_measurable_lem C)]

theorem convex_measure_le_lem_2176 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (x y : w.A.M.F) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y + dist x y := by
  have h1 := abs_le_lem_16 x y
  have h2 := (abs_le.1 (abs_le_lem_606 x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := convex_measure_eq_zero_lem_728 x
  have h5 := convex_measure_eq_zero_lem_728 y
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y - dist x y), sq_nonneg (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y + dist x y)]

theorem log_card_le_lem_104 {σ : Type} [Fintype σ] [DecidableEq σ] (N : σ → ℕ) [∀ α, NeZero (N α)] {Θ : ℝ}
    (hN : ∀ α, Real.log (N α) ≤ Θ) : Real.log (Fintype.card (CoreArithmeticNs2200.Box N)) ≤ Fintype.card σ * Θ := by
  have hc : (Fintype.card (CoreArithmeticNs2200.Box N) : ℝ) = ∏ α, (N α : ℝ) := by
    simp [CoreArithmeticNs2200.Box, Fintype.card_pi, ZMod.card]
  rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  calc ∑ α, Real.log (N α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hN α
    _ = Fintype.card σ * Θ := by simp

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2100
