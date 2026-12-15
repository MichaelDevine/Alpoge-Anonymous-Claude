module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart7
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.ConvexMeasure.ConvexMeasureNs2150CombinatoricsGraphAbs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs866

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem convex_measure_prop_of_exp_card_lem_16 {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (J : w.ConvexMeasureNs1206 sc m₁ a) (J' : w.ConvexMeasureNs1206 sc m₂ a)
    {Δ : Type} [Fintype Δ] {c : towerBound → Δ} (hc : Loc c) (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T)
    {X' : towerBound → ZMod m₂} (hX' : MatrixLinearNs1134 X') (h_cont_hyp_172 : Indep X' c) (κ : Δ → ℤ) {X : towerBound → ZMod m₁} (hX : MatrixLinearNs1134 X)
    {τ₀ : ℝ} (h_step_hyp_15398 : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2) (hpr : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 X o ≠ κ (c o) + core_arithmetic_iff_lem_206 X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c) (J'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c) ≤
      22 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have h_le_hyp_2510 : 0 ≤ τ₀ := le_trans (ConvexMeasureNs72.convex_measure_le_lem_3616 _) hpr
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < m₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₁)
  have h_step_hyp_23164 : (0 : ℝ) < m₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₂)
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c))
        (w.A.primeDef_126 P (J'.Y X') ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c)) ≤
          2 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J'.names X' hX'
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_le_hyp_10786 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_step_hyp_49020) (Nat.cast_nonneg _)).trans sc.log_le_fld_60
    have h_mem_hyp_3346 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
    have matrix_linear_iff_lem_194 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
      linarith only [h_mem_hyp_3346, J.hat]
    have h_le_hyp_1382 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_hyp_23164]
      linarith only [h_mem_hyp_3346, J'.hat]
    obtain ⟨E', h_step_hyp_49948, h_exists_hyp_118, h_exp_le_hyp_114, -⟩ := zmod_le_of_abs_lem hX' h_cont_hyp_172 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    obtain ⟨E'', h_step_hyp_398⟩ := prime_exists_lem_16 (m := (P : ℕ) ^ sc.n) hX
    obtain ⟨E, h_step_hyp_46612⟩ : ∃ E : towerBound → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_step_hyp_57612 : MatrixLinearNs1134 E := by
      rw [h_step_hyp_46612]
      exact (Indep.wittSubspaceDef_454 h_step_hyp_49948 h_exists_hyp_118 fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have h_ideal_hyp_78 : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 X) ω) ≤ sc.τ / 10 + τ₀ := by
      have hsum := ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun ω => E' ω ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 X') ω)
        (C := fun ω => core_arithmetic_iff_lem_206 X ω ≠ κ (c ω) + core_arithmetic_iff_lem_206 X' ω)
        (A := fun ω => E ω ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [matrixLinearDef_666] at hB ⊢
        rw [h_step_hyp_46612]
        beta_reduce
        rw [hC, hB]
        push_cast
        ring
    have h_step_hyp_49208 : card_abs_prod_le_lem (fun ω => E'' ω ≠ E ω) ≤ 2 * τ₀ + 2 * sc.τ := by
      have := ConvexMeasureNs634.convex_measure_eq_zero_lem_774 h_step_hyp_398 (⟨h_step_hyp_57612, h_ideal_hyp_78⟩ : ConvexMeasureNs634 (sc.τ / 10 + τ₀) E (core_arithmetic_iff_lem_206 X))
      linarith
    have d₁ := h₁ E'' ⟨h_step_hyp_398.1, by linarith [h_step_hyp_398.2]⟩
    have d₂ := h₂ E' ⟨h_step_hyp_49948, by linarith⟩
    have supp_coeff_eq_lem_16 := w.convex_measure_le_of_log_prime_lem P J.convex_measure_eq_lem_2594 J.le_one h_step_hyp_398.1 h_step_hyp_57612 h_step_hyp_49208 h_step_hyp_15398 h_le_hyp_10786
    have hcone : w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c = w.cone_2 P sc.n a E' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
      rw [← (w.core P).convex_measure_iff_lem_276 hc, ← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      rw [h_step_hyp_46612]
      have := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_312 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.convex_measure_eq_lem_2594
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_hyp_49948 h_exists_hyp_118
      simpa only [one_smul] using this
    rw [convex_measure_eq_lem_3152 P hc]
    have t₁ : dist (w.A.primeDef_126 P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.cone_2 P sc.n a E'' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) ≤
        sc.e + 0 := by
      refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add d₁ le_rfl
    have t₂ : dist (w.cone_2 P sc.n a E'' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) ≤
        4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T + 0 := by
      refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add supp_coeff_eq_lem_16 le_rfl
    have t₃ : dist (w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.A.primeDef_126 P (J'.Y X') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) ≤
        sc.e + 0 := by
      rw [hcone]
      refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
      rw [dist_self, dist_comm]
      exact add_le_add d₂ le_rfl
    have t := dist_triangle4 (w.A.primeDef_126 P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.cone_2 P sc.n a E'' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c)
      (w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.A.primeDef_126 P (J'.Y X') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c)
    linarith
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

theorem zmod_le_of_log_lem_2 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (h_log_le_hyp_1100 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : IsTendstoEqPred20 sc) (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc Q a) (h_step_hyp_31160 : w.ConvexMeasureNs1206 sc Q' a) {W : towerBound → ZMod Q'}
    {B : towerBound → ZMod Q} {X : towerBound → ZMod q} (h_step_hyp_17938 : MatrixLinearNs1134 fun o => (W o, (B o, X o))) :
    dist (h_step_hyp_31160.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W)
      (CoreArithmeticNs896.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W) ≤ 2 / sc.T := by
  classical
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_eq_hyp_802 : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have h_step_hyp_4534 : q ≤ Q := by
    have : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg q) h_ne_zero_hyp_2010).trans hQ
    exact_mod_cast this
  have h_step_hyp_2524 : Q ≤ Q' := by
    have : (Q : ℝ) ≤ Q' := (le_mul_of_one_le_right (Nat.cast_nonneg Q) h_ne_zero_hyp_2010).trans hQ'
    exact_mod_cast this
  have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W (fun o => (B o, X o))) := h_step_hyp_17938
  obtain ⟨h_le_hyp_8298, h_step_hyp_44596, h_integrable_hyp_114⟩ := convex_measure_iff_lem_102.1 hp
  have hp₂ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) := h_step_hyp_44596
  obtain ⟨h_ne_zero_hyp_2002, -, h_step_hyp_35438⟩ := convex_measure_iff_lem_102.1 hp₂
  have h_le_hyp_6386 : MatrixLinearNs1134 fun o => B o + ((X o).val : ZMod Q) := by
    have := (Indep.wittSubspaceDef_454 h_ne_zero_hyp_2002 h_step_hyp_35438 fun x : ZMod q => Equiv.addRight ((x.val : ℕ) : ZMod Q)).1
    simpa using this
  have h_step_hyp_18742 : MatrixLinearNs1134 fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    have := (Indep.wittSubspaceDef_454 h_le_hyp_8298 h_integrable_hyp_114 fun r : ZMod Q × ZMod q =>
      Equiv.addRight (((r.2.val : ℕ) : ZMod Q') + ((r.1.val : ℕ) : ZMod Q'))).1
    simpa [add_assoc] using this
  have hVW : Indep (fun o => B o + ((X o).val : ZMod Q)) W := by
    refine (Indep.mono h_integrable_hyp_114 (fun ω ω' e => e) ?_).symm
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    simp only [e.1, e.2]
  have hcard : (Fintype.card (ZMod Q') : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Q' : ℝ) = Real.exp (Real.log Q') := (Real.exp_log h_eq_hyp_802).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (h_log_le_hyp_1100.trans h1)
  have hpr : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) o ≠
      ((W o).val : ℤ) + core_arithmetic_iff_lem_206 (fun o => B o + ((X o).val : ZMod Q)) o) ≤ (q : ℝ) / Q + (Q : ℝ) / Q' := by
    have h₁ := ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_14 h_ne_zero_hyp_2002 q
    have h₂ := ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_14 h_le_hyp_8298 Q
    refine le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun o => Q ≤ (B o).val + q) (C := fun o => Q' ≤ (W o).val + Q) ?_)
      (add_le_add h₁ h₂)
    intro o hB hC hA
    apply hA
    push_neg at hB hC
    have hx := (X o).val_lt
    have e₁ : (((X o).val : ℕ) : ZMod Q).val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₂ : (B o + (((X o).val : ℕ) : ZMod Q)).val = (B o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₁]; omega), e₁]
    have e₃ : (((X o).val : ℕ) : ZMod Q').val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₄ : (((B o).val : ℕ) : ZMod Q').val = (B o).val := ZMod.val_natCast_of_lt (by omega)
    have e₅ : (W o + (((X o).val : ℕ) : ZMod Q')).val = (W o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₃]; omega), e₃]
    have e₆ : (W o + (((X o).val : ℕ) : ZMod Q') + (((B o).val : ℕ) : ZMod Q')).val =
        (W o).val + (X o).val + (B o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₅, e₄]; omega), e₅, e₄]
    simp only [core_arithmetic_iff_lem_206]
    rw [e₆, e₂]
    push_cast
    ring
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / sc.T := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 100 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) h_le_hyp_13692
  have h_mem_hyp_1330 : r * sc.T = 1 := by rw [hr]; field_simp
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, (sc.T ^ k)⁻¹ = r ^ k := fun k => by rw [hr, one_div, inv_pow]
  have h_step_hyp_2296 : (q : ℝ) / Q ≤ r ^ 10 := by
    rw [← deriv_coeff_nat_deg_le_lem_6, div_le_iff₀ h_ne_zero_hyp_604]
    calc (q : ℝ) = q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q := mul_comm _ _
  have h_eq_hyp_8288 : (Q : ℝ) / Q' ≤ r ^ 10 := by
    rw [← deriv_coeff_nat_deg_le_lem_6, div_le_iff₀ h_eq_hyp_802]
    calc (Q : ℝ) = Q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ' (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q' := mul_comm _ _
  have h_le_hyp_7844 : r ^ 10 ≤ r ^ 8 := pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num)
  have h_le_hyp_11992 : r ^ 8 ≤ r ^ 2 / 6 := by
    have core_arithmetic_eq_lem_23628 : r ^ 6 ≤ r := pow_le_of_le_one hr0.le (by linarith) (by norm_num)
    have : r ^ 8 = r ^ 6 * r ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos hr0 2]
  have he : sc.e ≤ r := by rw [hr]; exact sc.tot_deg_le_lem_36
  have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ r ^ 2 := by
    rw [div_eq_mul_one_div, ← hr, sq]
    exact mul_le_mul_of_nonneg_right he hr0.le
  have h_mem_hyp_4058 : sc.τ ≤ r ^ 8 := by
    have h1 := sc.prop_fld_2020
    have h2 : (sc.e / sc.T) ^ 4 ≤ (r ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) h_ideal_eq_hyp_18 4
    have h3 : (r ^ 2) ^ 4 = r ^ 8 := by ring
    linarith
  have h_lt_hyp_332 : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  set x := 2 * ((q : ℝ) / Q + (Q : ℝ) / Q') + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h_le_hyp_6580 : x ≤ 6 * r ^ 8 := by rw [hx]; linarith
  have hx2 : x ≤ r ^ 2 := by linarith
  have hxh : x ≤ 1 / 2 := by nlinarith [pow_pos hr0 2]
  have hsx : √x ≤ r := by
    calc √x ≤ √(r ^ 2) := Real.sqrt_le_sqrt hx2
      _ = r := Real.sqrt_sq hr0.le
  have h_step_hyp_16180 : x * sc.T ≤ √x := by
    have h_step_hyp_6616 := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
      _ ≤ √x * (r * sc.T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsx val_fld_2864.le) h_step_hyp_6616
      _ = √x := by rw [h_mem_hyp_1330, mul_one]
  have hf := core_arithmetic_le_lem_862 hx0 (u := 2 * r ^ 2) (by positivity) hxh
    (by nlinarith [pow_pos hr0 8]) h_step_hyp_16180
  have h_le_hyp_14096 : sc.e ≤ r ^ 20 := by
    have h := hT.2.2
    rw [show (-20 : ℝ) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (20 : ℤ) = ((20 : ℕ) : ℤ) by norm_num, zpow_natCast, deriv_coeff_nat_deg_le_lem_6] at h
    exact h
  have matrix_linear_eq_lem_6442 : sc.e ≤ r ^ 2 := h_le_hyp_14096.trans (pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num))
  have key := convex_measure_prop_of_exp_card_lem_16 h_step_hyp_31160 CoreArithmeticNs896 h_le_hyp_8298.1 hcard h_le_hyp_6386 hVW (fun d : ZMod Q' => (d.val : ℤ)) h_step_hyp_18742
    (τ₀ := (q : ℝ) / Q + (Q : ℝ) / Q') (by rw [← hx]; linarith) hpr
  rw [← hx] at key
  have h_step_hyp_50432 : 2 / sc.T = 2 * r := by rw [hr]; ring
  rw [h_step_hyp_50432]
  nlinarith [pow_pos hr0 2]

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs866

