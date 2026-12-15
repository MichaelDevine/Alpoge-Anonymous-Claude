module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable (w : AnalyticZeroFree.CombinatoricsGraphNs232)

theorem convex_measure_prop_of_exp_coprime_lem {sc : CoreArithmeticNs3364} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc q a) (J' : w.ConvexMeasureNs1206 sc q' a) {CoreArithmeticNs3504 : ℕ} (h_le_hyp_12796 : 1 ≤ CoreArithmeticNs3504)
    (hcop : ∀ P ∈ sc.ω.S, Nat.Coprime CoreArithmeticNs3504 P) {Δ : Type} [Fintype Δ] {c : towerBound → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : towerBound → ZMod q'} (hX' : MatrixLinearNs1134 X')
    (h_cont_hyp_172 : Indep X' c) (κ : Δ → ℤ) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X)
    (hpr : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 X o ≠ κ (c o) + CoreArithmeticNs3504 * core_arithmetic_iff_lem_206 X' o) ≤ sc.τ / 4) :
    dist (J.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c) (J'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c) ≤ 50 * sc.e := by
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have h_step_hyp_23164 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c))
        (w.A.primeDef_126 P (J'.Y X') ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J'.names X' hX'
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    obtain ⟨E', h_step_hyp_49948, h_exists_hyp_118, h_exp_le_hyp_114, -⟩ := zmod_le_of_abs_lem hX' h_cont_hyp_172 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have h_le_hyp_1382 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_hyp_23164]
      push_cast
      have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
      linarith only [h_mem_hyp_3346, J'.hat]
    have h_coprime_hyp_2 : Nat.Coprime CoreArithmeticNs3504 ((P : ℕ) ^ sc.n) := Nat.Coprime.pow_right _ (hcop P hP)
    obtain ⟨β, h_step_hyp_61750⟩ : ∃ β : (ZMod ((P : ℕ) ^ sc.n))ˣ, (β : ZMod ((P : ℕ) ^ sc.n)) = (CoreArithmeticNs3504 : ZMod _) :=
      ⟨ZMod.unitOfCoprime CoreArithmeticNs3504 h_coprime_hyp_2, ZMod.coe_unitOfCoprime CoreArithmeticNs3504 h_coprime_hyp_2⟩
    have hb := Indep.wittSubspaceDef_454 h_step_hyp_49948 h_exists_hyp_118 (fun _ => Units.mulLeft β)
    have h_mem_hyp_2256 : MatrixLinearNs1134 (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) := hb.1
    have h_step_hyp_13420 : Indep (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) c := hb.2
    obtain ⟨E, h_step_hyp_46612⟩ : ∃ E : towerBound → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) :=
      ⟨_, rfl⟩
    have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 h_step_hyp_49948 h_exists_hyp_118
      (fun d => (Units.mulLeft β).trans (Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
    have h_step_hyp_57612 : MatrixLinearNs1134 E := by rw [h_step_hyp_46612]; exact h_coeff_eq_hyp_48.1
    have h_ideal_hyp_78 : ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 X) := by
      refine ⟨h_step_hyp_57612, ?_⟩
      have hsum := ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun ω => E' ω ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 X') ω)
        (C := fun ω => core_arithmetic_iff_lem_206 X ω ≠ κ (c ω) + CoreArithmeticNs3504 * core_arithmetic_iff_lem_206 X' ω)
        (A := fun ω => E ω ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [matrixLinearDef_666] at hB ⊢
        rw [h_step_hyp_46612]
        beta_reduce
        rw [hC, hB, h_step_hyp_61750]
        push_cast
        ring
    have h_step_hyp_4754 : ConvexMeasureNs634 sc.τ E' (core_arithmetic_iff_lem_206 X') := ⟨h_step_hyp_49948, by linarith⟩
    have d₁ := h₁ E h_ideal_hyp_78
    have d₂ := h₂ E' h_step_hyp_4754
    have hcone : w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c = w.cone_2 P sc.n a E' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      rw [← (w.core P).convex_measure_iff_lem_276 hc, ← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      have hs := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_312 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.convex_measure_eq_lem_2594
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_mem_hyp_2256 h_step_hyp_13420
      have hu := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_574 (w.sys P h7) J.convex_measure_eq_lem_2594 β h_step_hyp_49948
      simp only [one_smul] at hs
      rw [hu] at hs
      rw [h_step_hyp_46612]
      exact hs
    rw [convex_measure_eq_lem_3152 P hc]
    calc dist (w.A.primeDef_126 P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.A.primeDef_126 P (J'.Y X') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c)
        ≤ dist (w.A.primeDef_126 P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) +
          dist (w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.A.primeDef_126 P (J'.Y X') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) :=
          dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e := by ring
  have hH : H c ≤ sc.G := by
    have h1 := log_card_sum_le_lem_20 hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.artin_galois_le_lem_1846]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.polynomial_rings_le_lem_1844]
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := le_trans sc.tot_deg_le_lem_36 (by rw [div_le_one (by linarith [sc.artin_galois_le_lem_1846])]; linarith [sc.artin_galois_le_lem_1846])
  have hF0 : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c).integrable_integral_eq_of_tendsto_lem = 0 := (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_eq_hyp_9090 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := artin_galois_prop_lem_1498 w hc hsq he he1 (by rw [h_eq_hyp_9090]; exact hH)
  rw [h_eq_hyp_9090] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.core_arithmetic_prop_lem_2284 sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_hyp_56812
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs50
