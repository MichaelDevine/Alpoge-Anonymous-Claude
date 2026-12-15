module
public import Proofs.ConvexMeasure.ConvexMeasureNs1198CoreArithmeticEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs1198

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem convex_measure_eq_lem_1816 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    sumIntegralDef n (c • a) (c • a) = (c : ℝ) ^ 2 * sumIntegralDef n a a := by
  unfold sumIntegralDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem convex_measure_lt_lem_318 (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : ConvexMeasureNs1482.tendstoDef sc 5 < 1 := by
  unfold ConvexMeasureNs1482.tendstoDef
  have h_step_hyp_48100 : (1 : ℝ) < 10 ^ 5000 := one_lt_pow₀ (by norm_num) (by norm_num)
  have hT : 1 < sc.T := lt_of_lt_of_le h_step_hyp_48100 mvpoly_poly_supp_mem_lem_114.1
  exact Real.rpow_lt_one_of_one_lt_of_neg hT (by norm_num)

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {Q Q' : ℕ} [NeZero Q] [NeZero Q']

theorem convex_measure_prop_of_log_card_lem_40 (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (m : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc Q (g α)) (hQ : 3 ^ m * (m + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q)
    (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q') (diff_on_diff_exists_lem_8 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : towerBound → ∀ _ : Φ × Fin (m + 1), ZMod Q') (hX : MatrixLinearNs1134 X) :
    Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * sumIntegralDef sc.n (g α) (g α)) -
        ConvexMeasureNs1482.tendstoDef sc 5 ≤
      norm_integral_eq_of_measurable_lem ((CoreArithmeticNs32.wittSubspaceDef_20 (fun _ => Q') v ρ₀ (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) ρ₀ J)).Y X) := by
  have h_coeff_eq_hyp_48 := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_58 (Q := fun _ => Q) (Q' := fun _ => Q') mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176 ρ₀ hρ J
    (fun α => (J α).convex_measure_eq_lem_2594) (fun α => (J α).le_one) (fun _ _ => hQ) (fun _ => hQ') (fun _ => diff_on_diff_exists_lem_8) hnm
  obtain ⟨P, h_step_hyp_36616, hP⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω (h_coeff_eq_hyp_48 X hX) (convex_measure_lt_lem_318 mvpoly_poly_supp_mem_lem_114)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P h_step_hyp_36616
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hlo : sc.lo ≤ (P : ℝ) := (sc.computable_exists_lem_38 P h_step_hyp_36616).1
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.prop_fld_2020
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [sc.tot_deg_le_lem_36, (div_le_one (by linarith : (0 : ℝ) < sc.T)).2 (by linarith : (1 : ℝ) ≤ sc.T)]
    have he0 : 0 ≤ sc.e / sc.T := div_nonneg sc.polynomial_rings_lt_lem_40.le (by linarith)
    exact h1.trans (pow_le_one₀ he0 he)
  have h_mem_hyp_3346 : ((P : ℕ) ^ sc.n : ℝ) ≤ sc.Y ^ sc.n :=
    pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
  have h_lt_hyp_2238 : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have h_le_hyp_3874 : ((P : ℕ) ^ sc.n : ℝ) * sc.T ≤ sc.τ * Q' := by
    have : 0 ≤ sc.Y ^ sc.n * sc.T := by
      have : 0 ≤ sc.Y := le_trans (by positivity) h_step_hyp_49020
      positivity
    nlinarith [mul_le_mul_of_nonneg_right h_mem_hyp_3346 (by linarith : (0 : ℝ) ≤ sc.T)]
  have matrix_linear_iff_lem_194 : (P : ℕ) ^ sc.n ≤ Q' := by
    have h : ((P : ℕ) ^ sc.n : ℝ) ≤ Q' := by
      have h_mem_hyp_4282 : sc.τ * Q' ≤ Q' := by nlinarith
      have hP0 : (0 : ℝ) ≤ (P : ℕ) ^ sc.n := by positivity
      nlinarith
    exact_mod_cast h
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, h_step_hyp_57612, h_step_hyp_29080⟩ := zmod_ne_of_prime_lem_2 (q := fun _ : Φ × Fin (m + 1) => Q') (X := fun α o => X o α)
    hX (m := (P : ℕ) ^ sc.n) (fun _ => matrix_linear_iff_lem_194)
  have h_diff_on_diff_eventually_hyp : ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T := by
    intro α
    refine (h_step_hyp_29080 α).trans ?_
    rw [div_le_div_iff₀ h_lt_hyp_2238 (by linarith)]
    exact_mod_cast h_le_hyp_3874
  have hd := hP (fun o α => E α o) h_step_hyp_57612 h_diff_on_diff_eventually_hyp
  have hnt := prime_prop_of_zmod_lem (w := w) P h7 sc.n (CoreArithmeticNs32.IsZmodEqPred6 ρ₀ g) (fun φ i => ?_) (fun o α => E α o) h_step_hyp_57612 v
  rotate_left
  · exact AnalyticZeroFree.ConvexMeasureNs1094.convex_measure_eq_lem_4182 (J (φ, i)).convex_measure_eq_lem_2594 _
  rw [← PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_lem_3584 P]
  have h_step_hyp_9926 : ∑ φ, primeSumPrimeDef (P : ℕ) sc.n (CoreArithmeticNs32.IsZmodEqPred6 ρ₀ g φ) (CoreArithmeticNs32.IsZmodEqPred6 ρ₀ g φ) =
      ∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * sumIntegralDef sc.n (g α) (g α) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold primeSumPrimeDef CoreArithmeticNs32.IsZmodEqPred6
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ∀ j μ, ((((m - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)) j μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
      intro j μ h
      refine (J (φ, i)).supp j μ ?_
      intro h0
      apply h
      simp [h0]
    rw [artin_galois_eq_of_prime_lem_82 w.matrix_linear_mem_lem_64 hlo hs hs, convex_measure_eq_lem_1816]
  rw [h_step_hyp_9926] at hnt
  have hsq : Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * sumIntegralDef sc.n (g α) (g α)) =
      norm_integral_eq_of_measurable_lem ((w.core P).convexMeasureDef_4 (CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n (CoreArithmeticNs32.IsZmodEqPred6 ρ₀ g) (fun o α => E α o) v)) := by
    rw [← hnt, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  rw [hsq]
  have h_eq_hyp_6180 := dist_triangle ((w.core P).convexMeasureDef_4 (CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n (CoreArithmeticNs32.IsZmodEqPred6 ρ₀ g) (fun o α => E α o) v))
    (w.A.primeDef_126 P ((CoreArithmeticNs32.wittSubspaceDef_20 (fun _ => Q') v ρ₀ (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) ρ₀ J)).Y X)) 0
  rw [dist_comm] at hd
  unfold norm_integral_eq_of_measurable_lem
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs1198
