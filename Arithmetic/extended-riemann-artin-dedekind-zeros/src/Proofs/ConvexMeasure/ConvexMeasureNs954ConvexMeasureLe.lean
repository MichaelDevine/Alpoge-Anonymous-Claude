module
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10
public import Proofs.CoreArithmetic.AnalyticZeroFreeSmul
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.ConeSubmoduleLe94

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem convex_measure_le_of_log_zmod_lem_2 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : w.ConvexMeasureNs1206 sc Q a) {B : towerBound → ZMod Q} (hB : MatrixLinearNs1134 B) :
    dist (J.Y fun o => -B o) (J.Y B) ≤ 100 * sc.e := by
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_le_hyp_1628 : MatrixLinearNs1134 fun o => -B o := MatrixLinearNs1134.comp hB (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.neg (ZMod Q)))
  have hB0 : card_abs_prod_le_lem (fun o => B o = 0) = 1 / Q := by
    have h := hB.2 0
    rw [ZMod.card] at h
    exact h
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.A.primeDef_126 P (J.Y fun o => -B o)) (w.A.primeDef_126 P (J.Y B)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names (fun o => -B o) h_le_hyp_1628
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names B hB
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    set m : ℕ := (P : ℕ) ^ sc.n with hm
    have hm1 : (1 : ℝ) ≤ m := by
      have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
      exact_mod_cast this
    have h_le_hyp_11174 : (m : ℝ) / Q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_ne_zero_hyp_604, hm]
      push_cast
      have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
      linarith only [h_mem_hyp_3346, J.hat]
    have h_le_hyp_656 : (1 : ℝ) / Q ≤ sc.τ / 10 := le_trans (div_le_div_of_nonneg_right hm1 h_ne_zero_hyp_604.le) h_le_hyp_11174
    obtain ⟨E, h_step_hyp_57612, h_step_hyp_29080⟩ := prime_exists_lem_16 (m := m) hB
    set c : ZMod m := ((Q : ℤ) : ZMod m) with hc
    have h_step_hyp_31512 : MatrixLinearNs1134 fun o => c - E o := MatrixLinearNs1134.comp h_step_hyp_57612 (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.subLeft c))
    have h_ideal_hyp_78 : ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 B) := ⟨h_step_hyp_57612, by linarith⟩
    have h_le_hyp_15362 : ConvexMeasureNs634 sc.τ (fun o => c - E o) (core_arithmetic_iff_lem_206 fun o => -B o) := by
      refine ⟨h_step_hyp_31512, ?_⟩
      have hsum := ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun o => E o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 B) o) (C := fun o => B o = 0)
        (A := fun o => c - E o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 fun o => -B o) o) ?_
      · rw [hB0] at hsum
        linarith
      · intro o hB' hC hA
        apply hA
        push_neg at hB' hC
        simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206] at hB' ⊢
        rw [ZMod.neg_val, if_neg hC, hB', hc]
        have hle : (B o).val ≤ Q := (ZMod.val_lt (B o)).le
        push_cast [hle]
        ring
    have d₁ := h₁ _ h_le_hyp_15362
    have d₂ := h₂ E h_ideal_hyp_78
    have hcone : w.cone_2 P sc.n a (fun o => c - E o) = w.cone_2 P sc.n a E := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      congr 1
      have hneg := AnalyticZeroFree.Cone.convex_measure_eq_lem_1510 (w.sys P h7) J.convex_measure_eq_lem_2594 h_step_hyp_31512
      have h_eq_hyp_2426 : MatrixLinearNs1134 fun o => -(c - E o) := MatrixLinearNs1134.comp h_step_hyp_31512 (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.neg (ZMod m)))
      have absDef_164 := AnalyticZeroFree.Cone.convex_measure_le_of_zmod_lem_106 (w.sys P h7) J.convex_measure_eq_lem_2594 (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_eq_hyp_2426 h_step_hyp_57612
      have hdiff : (fun o => -(c - E o) - E o) = fun _ => -c := funext fun o => by ring
      have h_ne_zero_hyp_280 : H (fun o => -(c - E o) - E o) = 0 := by
        rw [hdiff]
        refine le_antisymm ?_ (log_le_lem_1278 _)
        have h1 := log_card_sum_le_lem_82 (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.measurable_abs_eq_lem_2 ()) (Z' := fun _ : towerBound => -c) (fun _ _ _ => rfl)
        have h2 := log_card_sum_le_lem_20 (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.measurable_abs_eq_lem_2 ())
        simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h2
        linarith
      rw [h_ne_zero_hyp_280, Real.sqrt_zero, mul_zero] at absDef_164
      rw [← hneg]
      exact dist_le_zero.mp absDef_164
    calc dist (w.A.primeDef_126 P (J.Y fun o => -B o)) (w.A.primeDef_126 P (J.Y B))
        ≤ dist (w.A.primeDef_126 P (J.Y fun o => -B o)) (w.cone_2 P sc.n a fun o => c - E o) +
          dist (w.cone_2 P sc.n a fun o => c - E o) (w.A.primeDef_126 P (J.Y B)) := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := by
          refine add_le_add d₁ ?_
          rw [hcone, dist_comm]; exact d₂
      _ = 2 * sc.e := by ring
  have hc : Loc fun _ : towerBound => () := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.measurable_abs_eq_lem_2 ()
  have hH : H (fun _ : towerBound => ()) ≤ sc.G := by
    have h1 := log_card_sum_le_lem_20 hc
    simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h1
    linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := le_trans sc.tot_deg_le_lem_36 (by rw [div_le_one (by linarith [sc.artin_galois_le_lem_1846])]; linarith [sc.artin_galois_le_lem_1846])
  have hF0 : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun _ : towerBound => ()).integrable_integral_eq_of_tendsto_lem = 0 := (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_eq_hyp_9090 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := artin_galois_prop_lem_1498 w hc hsq he he1 (by rw [h_eq_hyp_9090]; exact hH)
  rw [h_eq_hyp_9090] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have h_step_hyp_13804 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.A.primeDef_126 P (J.Y fun o => -B o) ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun _ : towerBound => ()))
        (w.A.primeDef_126 P (J.Y B) ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun _ : towerBound => ())) ≤ 2 * sc.e := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω h_step_hyp_56812 le_rfl ?_
    intro P _ hd
    refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
    rw [dist_self, add_zero]
    exact hd
  have key := w.core_arithmetic_prop_lem_2284 sc (J.approx _ h_le_hyp_1628) (J.approx B hB) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_hyp_13804
  rw [convex_measure_eq_zero_lem_312, convex_measure_eq_lem_2852, convex_measure_eq_lem_2852] at key
  linarith

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
