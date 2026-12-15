module

public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart9

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology NumberField

theorem convex_measure_prop_lem_1788 {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ} (h_coeff_eq_hyp_48 : ConvexMeasureNs2038 sh)
    {𝒬 : Set ℕ} {δ : ℝ} (hδ : 0 < δ) (prop_fld_1140 : δ ≤ 1 / 2) (h : IsLogPrimeCardEventuallyPred sh 𝒬 δ) :
    ConvexMeasureNs632 sh 𝒬 δ := by
  obtain ⟨h0, h1, -⟩ := h_coeff_eq_hyp_48
  have h_step_hyp_27450 : ∀ c p, sh c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c' _ => h0 c' p) (Finset.mem_univ c)).trans (h1 p)
  have h_lt_hyp_74 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨A, hA, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hB B
  refine ⟨C + 36 * Real.log 4, ?_⟩
  have hε : ∀ᶠ x : ℝ in atTop, x ^ (-δ) ≤ 1 / 2 :=
    (tendsto_rpow_neg_atTop hδ).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hC, hε, eventually_ge_atTop (2 : ℝ)] with x h_eq_hyp_6460 h_le_hyp_7406 hx2 q hq h_mem_hyp_18 h_step_hyp_45578 c S hS
  obtain ⟨Z, IsConvexMeasureExistsPred82, x', h_step_hyp_49042, h_step_hyp_13078, mvpoly_poly_ideal_exists_lem_42⟩ := h_eq_hyp_6460 q hq h_mem_hyp_18 h_step_hyp_45578 c
  set ε := x ^ (-δ) with h_step_hyp_16728
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hx0.le _
  have hxq : x ≤ (q : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 hA
    rw [Real.rpow_one] at this
    linarith
  set X := (q : ℝ) * x with hX
  have hX1 : x ≤ X := by nlinarith
  have polynomial_rings_eq_lem_774 : 1 ≤ (q : ℝ) * (1 - ε) := by nlinarith
  have h_step_hyp_46890 : x ≤ x' := by
    calc x ≤ x * ((q : ℝ) * (1 - ε)) := le_mul_of_one_le_right hx0.le polynomial_rings_eq_lem_774
      _ = X * (1 - ε) := by rw [hX]; ring
      _ ≤ x' := h_step_hyp_49042
  have h_le_hyp_1024 : 1 ≤ x' := hx1.trans h_step_hyp_46890
  have h_log_height_le_hyp_4 : 0 < x' := by linarith
  have h_step_hyp_61424 : 0 < X := by linarith
  have val_fld_588 : 1 ≤ Z := by nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  set S₁ := S.filter (fun p => p ≤ ⌊Z⌋₊) with h_step_hyp_19654
  set S₂ := S.filter (fun p => ¬ p ≤ ⌊Z⌋₊) with h_step_hyp_62014
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have hS₂ : ∀ p ∈ S₂, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have h_abs_hyp_106 : ∑ p ∈ S₂, sh c p * Real.log p *
      (integralDef_44 (x / p) / x - integralDef_44 (X / p) / X) ≤
      12 * Real.log 4 * X / Z := by
    calc ∑ p ∈ S₂, sh c p * Real.log p *
          (integralDef_44 (x / p) / x - integralDef_44 (X / p) / X)
        ≤ ∑ p ∈ S₂, Real.log p *
          (integralDef_44 (x / p) / x - integralDef_44 (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := convex_measure_le_lem_234 hx1 hX1
              (p := (p : ℝ)) (by exact_mod_cast (hS₂ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (h_step_hyp_27450 c p)
      _ = ∫ v in Set.Ioi (Real.log x),
          (convexMeasureDef_288 (Real.log x) v - convexMeasureDef_288 (Real.log X) v) * logSumIntegralDef S₂ v :=
          log_sum_integral_mem_lem (fun p hp => (hS₂ p hp).pos) hx1 hX1
      _ ≤ 12 * Real.log 4 * X / Z :=
          log_integral_le_lem_14 hx1 hX1 val_fld_588 (cont_log_le_lem_2 S₂)
            (fun v => (convex_measure_le_of_prime_lem_10 hS₂ v).trans (convex_measure_le_lem_554 v)) fun v core_arithmetic_eq_lem_15176 => by
              unfold logSumIntegralDef
              refine Finset.sum_eq_zero fun p hp => ?_
              have h_step_hyp_57490 : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
              have hlt : Real.log Z < Real.log p := Real.log_lt_log (by linarith) h_step_hyp_57490
              rw [max_eq_right (by linarith), mul_zero]
  have hsplit : ∀ p ∈ S₁, sh c p * Real.log p *
      (integralDef_44 (x / p) / x - integralDef_44 (X / p) / X) =
      sh c p * Real.log p *
        (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') +
      sh c p * Real.log p *
        (integralDef_44 (x' / p) / x' - integralDef_44 (X / p) / X) :=
    fun _ _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h_log_sum_mem_hyp_24 : ∑ p ∈ S₁, sh c p * Real.log p *
      (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh c p * Real.log p *
        (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨(Finset.mem_filter.1 hp).2, hS₁ p hp⟩
    · have hp := (Finset.mem_filter.1 hp).2
      exact mul_nonneg (mul_nonneg (h0 c p) (Real.log_natCast_nonneg p))
        (convex_measure_le_lem_234 hx1 h_step_hyp_46890 (by exact_mod_cast hp.pos))
  have h_log_sum_mem_hyp_18 : ∑ p ∈ S₁, sh c p * Real.log p *
      (integralDef_44 (x' / p) / x' - integralDef_44 (X / p) / X) ≤
      12 * Real.log 4 * (X - x') / x' := by
    calc ∑ p ∈ S₁, sh c p * Real.log p *
          (integralDef_44 (x' / p) / x' - integralDef_44 (X / p) / X)
        ≤ ∑ p ∈ S₁, Real.log p *
          (integralDef_44 (x' / p) / x' - integralDef_44 (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := convex_measure_le_lem_234 h_le_hyp_1024 h_step_hyp_13078
              (p := (p : ℝ)) (by exact_mod_cast (hS₁ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (h_step_hyp_27450 c p)
      _ = ∫ v in Set.Ioi (Real.log x'),
          (convexMeasureDef_288 (Real.log x') v - convexMeasureDef_288 (Real.log X) v) * logSumIntegralDef S₁ v :=
          log_sum_integral_mem_lem (fun p hp => (hS₁ p hp).pos) h_le_hyp_1024 h_step_hyp_13078
      _ ≤ 12 * Real.log 4 * (X - x') / x' :=
          log_integral_le_lem h_le_hyp_1024 h_step_hyp_13078 (cont_log_le_lem_2 S₁)
            fun v => (convex_measure_le_of_prime_lem_10 hS₁ v).trans (convex_measure_le_lem_554 v)
  have h_le_hyp_7406 : x⁻¹ ≤ ε := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_lt_hyp_302 : 12 * Real.log 4 * X / Z ≤ 12 * Real.log 4 * ε := by
    have hXZ : X ≤ ε * Z := by
      calc X = x⁻¹ * (X * x) := by field_simp
        _ ≤ x⁻¹ * X ^ 2 := by
            gcongr
            nlinarith
        _ ≤ ε * Z := mul_le_mul h_le_hyp_7406 IsConvexMeasureExistsPred82 (sq_nonneg _) hε0
    rw [mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    exact hXZ
  have h_step_hyp_2420 : 12 * Real.log 4 * (X - x') / x' ≤ 24 * Real.log 4 * ε := by
    rw [div_le_iff₀ h_log_height_le_hyp_4]
    have h2 : X - x' ≤ 2 * ε * x' := by nlinarith
    nlinarith
  have h_eq_hyp_6194 : (C + 36 * Real.log 4) * ε = C * ε + 36 * Real.log 4 * ε := by ring
  linarith

end AnalyticZeroFree
