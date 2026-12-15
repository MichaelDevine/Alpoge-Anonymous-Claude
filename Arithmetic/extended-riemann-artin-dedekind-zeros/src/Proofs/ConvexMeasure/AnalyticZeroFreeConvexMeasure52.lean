module

public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogCardLePart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsLeIntegrable
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1462
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEventually
public import Proofs.ConvexMeasure.ConvexMeasureNs1146IntegrableMeasurableIntegral

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

theorem convex_measure_prop_lem_52 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (artinGaloisDef_626 a α) (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := convex_measure_prop_lem_656 ha ha' hα hα'
  exact convex_measure_prop_lem_1766 (fun k => by fin_cases k <;> norm_num) hL

theorem convex_measure_prop_lem_1198 :
    ∃ L : NNReal, LipschitzOnWith L convexMeasureDef_586 (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := convex_measure_prop_lem_1462
  exact convex_measure_prop_lem_1766 (fun k => by fin_cases k <;> norm_num) hL

theorem integrable_prop_of_cont_lem_10 {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : IntegrableOn g (Set.Ioi 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hle : ∀ t ≥ t₀, ‖f t‖ ≤ g t) :
    IntegrableOn f (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀]
  refine IntegrableOn.union ?_ ?_
  · exact ((hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · refine Integrable.mono' (hg.mono_set (Set.Ioi_subset_Ioi ht₀))
      ((hf.mono fun t ht => ?_).aestronglyMeasurable measurableSet_Ioi) ?_
    · exact le_of_lt (lt_of_le_of_lt ht₀ ht)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hle t (le_of_lt ht)

theorem integrable_card_abs_lt_lem {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (h_coeff_eq_hyp_48 : ConvexMeasureNs2038 sh) {𝒬 : Set ℕ} (val_fld_2712 : ConvexMeasureNs1848 𝒬) {δ : ℝ} (hδ : 0 < δ) (prop_fld_1140 : δ ≤ 1 / 2)
    (h : ConvexMeasureNs632 sh 𝒬 δ) (c : Γ) :
    ∃ ℓ : ℝ, ∀ σ < δ, IntegrableOn
      (fun t => |artinGaloisDef_626 (sh c) (1 / Fintype.card Γ) t - ℓ| * rexp (σ * t))
        (Set.Ioi 0) := by
  classical
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact hn1
  set S : Γ → ℝ → ℝ := fun c => artinGaloisDef_626 (sh c) (1 / Fintype.card Γ) with h_step_hyp_43226
  set E := artinGaloisDef_626 (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 with hE
  choose matrixLinearDef_298 h_finrank_le_hyp_28 using fun c => convex_measure_prop_lem_52 (h_coeff_eq_hyp_48.1 c) (h_coeff_eq_hyp_48.matrix_linear_le_lem_42 c) hα hα'
  obtain ⟨PolynomialRingsNs1332, h_eq_hyp_8506⟩ := convex_measure_prop_lem_1198
  have h_step_hyp_46810 := convex_measure_prop_lem_684 h_coeff_eq_hyp_48 val_fld_2712 hδ prop_fld_1140 h
  obtain ⟨h_prime_hyp, h_ne_zero_hyp_1496⟩ := integrable_abs_lt_lem_2 hδ prop_fld_1140 h_step_hyp_46810
  obtain ⟨C₀, hC₀⟩ := abs_le_of_integrable_lem h_eq_hyp_8506 (by linarith : (0 : ℝ) ≤ δ / 2)
    (h_ne_zero_hyp_1496 (δ / 2) (by linarith))
  obtain ⟨m, C₁, hC₁⟩ := abs_le_of_supp_lem_2 (fun p => (h_coeff_eq_hyp_48.prime_sum_le_lem p).1)
    (fun p => (h_coeff_eq_hyp_48.prime_sum_le_lem p).2) h_coeff_eq_hyp_48.prime_supp_sum_eq_lem
  have hT : ∀ t, 0 ≤ t → ∑ c, S c t = convexMeasureDef_586 t - E t := fun t ht => by
    rw [prime_card_sum_eq_lem h_coeff_eq_hyp_48 ht]
    ring
  have h_le_hyp_11586 : ∀ t, 1 ≤ t →
      |∑ c, S c t - (h_prime_hyp - m)| ≤ |convexMeasureDef_586 t - h_prime_hyp| + |C₁| * (t * rexp (-t)) := by
    intro t ht
    rw [hT t (by linarith)]
    have h2 := hC₁ t ht
    have h3 : C₁ * t * rexp (-t) ≤ |C₁| * (t * rexp (-t)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (by linarith) (Real.exp_pos _).le)
    calc |convexMeasureDef_586 t - E t - (h_prime_hyp - m)| = |(convexMeasureDef_586 t - h_prime_hyp) - (E t - m)| := by
          ring_nf
      _ ≤ |convexMeasureDef_586 t - h_prime_hyp| + |E t - m| := abs_sub _ _
      _ ≤ |convexMeasureDef_586 t - h_prime_hyp| + |C₁| * (t * rexp (-t)) := by linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, ∀ t, 1 ≤ t → |∑ c, S c t - (h_prime_hyp - m)| ≤ C₂ * rexp (-(δ / 4) * t) := by
    refine ⟨|C₀| + |C₁| * (1 / (1 - δ / 4)), fun t ht => (h_le_hyp_11586 t ht).trans ?_⟩
    have h1 := hC₀ t (by linarith)
    have a1 : C₀ * rexp (-(δ / 2 / 2) * t) ≤ |C₀| * rexp (-(δ / 4) * t) := by
      rw [show δ / 2 / 2 = δ / 4 by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have h3 : t * rexp (-t) ≤ 1 / (1 - δ / 4) * rexp (-(δ / 4) * t) := by
      have hm := ConvexMeasureNs1146.exp_le_lem_322 (δ := 1 - δ / 4) (t := t) (by linarith)
      have e : rexp (-t) = rexp (-(1 - δ / 4) * t) * rexp (-(δ / 4) * t) := by
        rw [← Real.exp_add]
        ring_nf
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    have a2 : |C₁| * (t * rexp (-t)) ≤ |C₁| * (1 / (1 - δ / 4)) * rexp (-(δ / 4) * t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    nlinarith [a1, a2, h1]
  obtain ⟨A, hA1, mvpoly_poly_ideal_exists_lem_42⟩ := ConvexMeasureNs632.log_card_le_lem_8 h_coeff_eq_hyp_48 (by linarith) h
  have hshift : ∀ c, ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S c (t + Real.log q) - S c t| ≤ C * rexp (-(δ / 4) * t) := by
    intro c B
    obtain ⟨C, hC⟩ := mvpoly_poly_ideal_exists_lem_42 B
    refine ⟨|C| * Fintype.card Γ + 2 * |C₂|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with t ht core_arithmetic_eq_lem_1284 q hq h_mem_hyp_18 h_step_hyp_45578
    have h_log_hyp_70 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h_eq_hyp_8056 := fun c' => ht q hq h_mem_hyp_18 h_step_hyp_45578 c'
    have h_exists_hyp_268 : rexp (-δ * t) ≤ rexp (-(δ / 4) * t) := Real.exp_le_exp.2 (by nlinarith)
    have h_eq_hyp_3128 : rexp (-(δ / 4) * (t + Real.log q)) ≤ rexp (-(δ / 4) * t) :=
      Real.exp_le_exp.2 (by nlinarith)
    have val_fld_5822 := abs_le.1 (hC₂ t core_arithmetic_eq_lem_1284)
    have val_fld_6406 := abs_le.1 (hC₂ (t + Real.log q) (by linarith))
    have h_card_le_hyp_132 := Finset.add_sum_erase Finset.univ
      (fun c' => S c' (t + Real.log q) - S c' t) (Finset.mem_univ c)
    have hsum : ∑ c', (S c' (t + Real.log q) - S c' t) =
        (∑ c', S c' (t + Real.log q) - (h_prime_hyp - m)) - (∑ c', S c' t - (h_prime_hyp - m)) := by
      rw [Finset.sum_sub_distrib]
      ring
    have h_prod_mem_hyp_4 : ∑ c' ∈ Finset.univ.erase c, (S c' (t + Real.log q) - S c' t) ≤
        Fintype.card Γ * (|C| * rexp (-δ * t)) := by
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => (h_eq_hyp_8056 c').trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
        _ ≤ ∑ _c' : Γ, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have f1 : C₂ * rexp (-(δ / 4) * t) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have f2 : C₂ * rexp (-(δ / 4) * (t + Real.log q)) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left h_eq_hyp_3128 (abs_nonneg _))
    have linear_recurrence_eq_lem_228 : Fintype.card Γ * (|C| * rexp (-δ * t)) ≤
        |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have := mul_le_mul_of_nonneg_left h_exists_hyp_268 (mul_nonneg (abs_nonneg C) hn.le)
      linarith
    have linear_recurrence_eq_lem_836 : C * rexp (-δ * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have g1 : C * rexp (-δ * t) ≤ |C| * rexp (-(δ / 4) * t) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left h_exists_hyp_268 (abs_nonneg _))
      have g2 : |C| * rexp (-(δ / 4) * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
        have := mul_le_mul_of_nonneg_left hn1 (mul_nonneg (abs_nonneg C) (Real.exp_pos (-(δ / 4) * t)).le)
        linarith
      linarith
    have hc' := h_eq_hyp_8056 c
    rw [abs_le]
    constructor
    · nlinarith [h_card_le_hyp_132, hsum, h_prod_mem_hyp_4, f1, f2, linear_recurrence_eq_lem_228, val_fld_5822, val_fld_6406]
    · nlinarith [hc', linear_recurrence_eq_lem_836, abs_nonneg C₂, Real.exp_pos (-(δ / 4) * t)]
  have hlim : ∀ c, ∃ ℓ : ℝ, Tendsto (S c) atTop (𝓝 ℓ) := by
    intro c
    obtain ⟨ℓ, _, hℓ, _⟩ := abs_le_of_tendsto_log_lem (h_finrank_le_hyp_28 c) val_fld_2712 (by linarith : (0 : ℝ) < A)
      (by linarith : (0 : ℝ) < δ / 4) (hshift c)
    exact ⟨ℓ, hℓ⟩
  choose ℓ hℓ using hlim
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ c, ∃ D : ℝ, ∀ᶠ t : ℝ in atTop, ℓ c - S c t ≤ D * rexp (-δ * t) := by
    intro c
    obtain ⟨B, hB⟩ := val_fld_2712.convex_measure_exists_lem_522 (by linarith : (0 : ℝ) < A)
    obtain ⟨C, hC⟩ := mvpoly_poly_ideal_exists_lem_42 B
    refine convex_measure_eventually_of_tendsto_lem (C := C) hδ (Real.log_pos one_lt_two) (hℓ c) ?_
    filter_upwards [tendsto_exp_atTop.eventually hB, hC, eventually_ge_atTop (1 : ℝ)]
      with t h_step_hyp_23630 h_step_hyp_48720 core_arithmetic_eq_lem_1284
    obtain ⟨q, hq, h_mem_hyp_18, h_step_hyp_45578⟩ := h_step_hyp_23630
    have eA : rexp t ^ A = rexp (A * t) := by rw [← Real.exp_mul, mul_comm]
    have eB : rexp t ^ B = rexp (B * t) := by rw [← Real.exp_mul, mul_comm]
    rw [eA] at h_mem_hyp_18
    rw [eB] at h_step_hyp_45578
    refine ⟨t + Real.log q, ?_, h_step_hyp_48720 q hq h_mem_hyp_18 h_step_hyp_45578 c⟩
    have h2 : (2 : ℝ) ≤ q := by
      have := Real.add_one_le_exp (A * t)
      nlinarith
    have := Real.log_le_log (by norm_num) h2
    linarith
  choose D hD using polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_tendsto_hyp_36 : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (∑ c, ℓ c)) :=
    tendsto_finsetSum _ fun c _ => hℓ c
  have h_le_hyp_6628 : Tendsto (fun t : ℝ => C₂ * rexp (-(δ / 4) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(δ / 4) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₂
  have h_tendsto_hyp_152 : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (h_prime_hyp - m)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ h_le_hyp_6628
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.dist_eq]
    exact hC₂ t ht
  have h_ne_zero_hyp_832 : ∑ c, ℓ c = h_prime_hyp - m := tendsto_nhds_unique h_tendsto_hyp_36 h_tendsto_hyp_152
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (Filter.eventually_all.2 hD)
  set PolynomialRingsNs280 := ∑ c, |D c| with h_step_hyp_24056
  have h_step_hyp_19442 : 0 ≤ PolynomialRingsNs280 := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hbound : ∀ t ≥ max t₁ 1, |S c t - ℓ c| ≤
      |convexMeasureDef_586 t - h_prime_hyp| + |C₁| * (t * rexp (-t)) + PolynomialRingsNs280 * rexp (-δ * t) := by
    intro t ht
    have core_arithmetic_eq_lem_1284 : t₁ ≤ t := le_trans (le_max_left _ _) ht
    have h_val_eq_hyp_8 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have h_step_hyp_3686 := ht₁ t core_arithmetic_eq_lem_1284
    have hab : ∀ c', D c' * rexp (-δ * t) ≤ |D c'| * rexp (-δ * t) := fun c' =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have hle : |D c| * rexp (-δ * t) ≤ PolynomialRingsNs280 * rexp (-δ * t) :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun c' _ => abs_nonneg (D c')) (Finset.mem_univ c))
        (Real.exp_pos _).le
    have h_card_le_hyp_132 := Finset.add_sum_erase Finset.univ (fun c' => S c' t - ℓ c') (Finset.mem_univ c)
    have hsum : ∑ c', (S c' t - ℓ c') = ∑ c', S c' t - (h_prime_hyp - m) := by
      rw [Finset.sum_sub_distrib, h_ne_zero_hyp_832]
    have h_prod_mem_hyp_4 : -(∑ c' ∈ Finset.univ.erase c, (S c' t - ℓ c')) ≤ PolynomialRingsNs280 * rexp (-δ * t) := by
      rw [← Finset.sum_neg_distrib]
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => by linarith [h_step_hyp_3686 c', hab c']
        _ ≤ ∑ c' : Γ, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = PolynomialRingsNs280 * rexp (-δ * t) := by rw [h_step_hyp_24056, Finset.sum_mul]
    have h_step_hyp_35408 := abs_le.1 ((h_le_hyp_11586 t h_val_eq_hyp_8).trans le_rfl)
    have hk := abs_nonneg (convexMeasureDef_586 t - h_prime_hyp)
    have val_fld_5610 : 0 ≤ |C₁| * (t * rexp (-t)) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.exp_pos _).le)
    rw [abs_le]
    constructor
    · linarith [h_step_hyp_3686 c, hab c, hle]
    · linarith [h_step_hyp_35408.2, h_prod_mem_hyp_4, h_card_le_hyp_132, hsum]
  refine ⟨ℓ c, fun σ hσ => ?_⟩
  have hcont : ContinuousOn (fun t => |S c t - ℓ c| * rexp (σ * t)) (Set.Ici 0) :=
    (((h_finrank_le_hyp_28 c).continuousOn.sub continuousOn_const).abs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hσ1 : 0 < 1 - σ := by linarith
  have hg : IntegrableOn (fun t => |convexMeasureDef_586 t - h_prime_hyp| * rexp (σ * t) +
      |C₁| * (t * rexp (-((1 - σ) * t))) + PolynomialRingsNs280 * rexp (-(δ - σ) * t)) (Set.Ioi 0) :=
    ((h_ne_zero_hyp_1496 σ hσ).add ((integrable_exp_eq_lem_4 hσ1).const_mul _)).add
      ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < δ - σ)).const_mul _)
  refine integrable_prop_of_cont_lem_10 hcont hg (le_trans zero_le_one (le_max_right t₁ 1))
    fun t ht => ?_
  have hb := hbound t ht
  have e1 : t * rexp (-t) * rexp (σ * t) = t * rexp (-((1 - σ) * t)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : rexp (-δ * t) * rexp (σ * t) = rexp (-(δ - σ) * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hpos := Real.exp_pos (σ * t)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hpos]
  have := mul_le_mul_of_nonneg_right hb hpos.le
  calc |S c t - ℓ c| * rexp (σ * t) ≤
      (|convexMeasureDef_586 t - h_prime_hyp| + |C₁| * (t * rexp (-t)) + PolynomialRingsNs280 * rexp (-δ * t)) * rexp (σ * t) :=
        this
    _ = _ := by
      rw [add_mul, add_mul, mul_assoc |C₁|, e1, mul_assoc PolynomialRingsNs280, e2]

end AnalyticZeroFree
