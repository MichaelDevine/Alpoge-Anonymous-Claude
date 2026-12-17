module

public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.Measure.MeasureIntegrableIntegralLe37

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology NumberField

theorem aux_lem_32812 {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ} (h_step_45126 : AuxNs6334 sh)
    {𝒬 : Set ℕ} {δ : ℝ} (hδ : 0 < δ) (aux_sym_5513 : δ ≤ 1 / 2) (h : primeEventuallyFilterDef_3 sh 𝒬 δ) :
    AuxNs2067 sh 𝒬 δ := by
  obtain ⟨h0, h1, -⟩ := h_step_45126
  have h_step_24277 : ∀ c p, sh c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c' _ => h0 c' p) (Finset.mem_univ c)).trans (h1 p)
  have h_step_2231 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨A, hA, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hB B
  refine ⟨C + 36 * Real.log 4, ?_⟩
  have hε : ∀ᶠ x : ℝ in atTop, x ^ (-δ) ≤ 1 / 2 :=
    (tendsto_rpow_neg_atTop hδ).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hC, hε, eventually_ge_atTop (2 : ℝ)] with x h_step_37224 h_step_26519 hx2 q hq h_step_290 h_step_40234 c S hS
  obtain ⟨Z, aux_sym_5944, x', h_step_43394, h_step_11524, aux_sym_10764⟩ := h_step_37224 q hq h_step_290 h_step_40234 c
  set ε := x ^ (-δ) with h_step_14735
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hx0.le _
  have hxq : x ≤ (q : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 hA
    rw [Real.rpow_one] at this
    linarith
  set X := (q : ℝ) * x with hX
  have hX1 : x ≤ X := by nlinarith
  have aux_sym_1386 : 1 ≤ (q : ℝ) * (1 - ε) := by nlinarith
  have h_step_41425 : x ≤ x' := by
    calc x ≤ x * ((q : ℝ) * (1 - ε)) := le_mul_of_one_le_right hx0.le aux_sym_1386
      _ = X * (1 - ε) := by rw [hX]; ring
      _ ≤ x' := h_step_43394
  have h_step_3702 : 1 ≤ x' := hx1.trans h_step_41425
  have h_step_13186 : 0 < x' := by linarith
  have h_step_54353 : 0 < X := by linarith
  have aux_sym_1266 : 1 ≤ Z := by nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  set S₁ := S.filter (fun p => p ≤ ⌊Z⌋₊) with h_step_17407
  set S₂ := S.filter (fun p => ¬ p ≤ ⌊Z⌋₊) with h_step_54899
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have hS₂ : ∀ p ∈ S₂, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have h_step_37819 : ∑ p ∈ S₂, sh c p * Real.log p *
      (integralDef_11 (x / p) / x - integralDef_11 (X / p) / X) ≤
      12 * Real.log 4 * X / Z := by
    calc ∑ p ∈ S₂, sh c p * Real.log p *
          (integralDef_11 (x / p) / x - integralDef_11 (X / p) / X)
        ≤ ∑ p ∈ S₂, Real.log p *
          (integralDef_11 (x / p) / x - integralDef_11 (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := aux_le_lem_499 hx1 hX1
              (p := (p : ℝ)) (by exact_mod_cast (hS₂ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (h_step_24277 c p)
      _ = ∫ v in Set.Ioi (Real.log x),
          (auxDef_4552 (Real.log x) v - auxDef_4552 (Real.log X) v) * logFinsetSumDef_10 S₂ v :=
          integral_log_mem_of_finset_lem (fun p hp => (hS₂ p hp).pos) hx1 hX1
      _ ≤ 12 * Real.log 4 * X / Z :=
          integral_log_le_lem_12 hx1 hX1 aux_sym_1266 (le_of_finset_lem_70 S₂)
            (fun v => (le_of_prime_finset_lem_2 hS₂ v).trans (exp_log_le_lem_16 v)) fun v aux_sym_6589 => by
              unfold logFinsetSumDef_10
              refine Finset.sum_eq_zero fun p hp => ?_
              have h_step_50881 : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
              have hlt : Real.log Z < Real.log p := Real.log_lt_log (by linarith) h_step_50881
              rw [max_eq_right (by linarith), mul_zero]
  have hsplit : ∀ p ∈ S₁, sh c p * Real.log p *
      (integralDef_11 (x / p) / x - integralDef_11 (X / p) / X) =
      sh c p * Real.log p *
        (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') +
      sh c p * Real.log p *
        (integralDef_11 (x' / p) / x' - integralDef_11 (X / p) / X) :=
    fun _ _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h_step_52839 : ∑ p ∈ S₁, sh c p * Real.log p *
      (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh c p * Real.log p *
        (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨(Finset.mem_filter.1 hp).2, hS₁ p hp⟩
    · have hp := (Finset.mem_filter.1 hp).2
      exact mul_nonneg (mul_nonneg (h0 c p) (Real.log_natCast_nonneg p))
        (aux_le_lem_499 hx1 h_step_41425 (by exact_mod_cast hp.pos))
  have h_step_43649 : ∑ p ∈ S₁, sh c p * Real.log p *
      (integralDef_11 (x' / p) / x' - integralDef_11 (X / p) / X) ≤
      12 * Real.log 4 * (X - x') / x' := by
    calc ∑ p ∈ S₁, sh c p * Real.log p *
          (integralDef_11 (x' / p) / x' - integralDef_11 (X / p) / X)
        ≤ ∑ p ∈ S₁, Real.log p *
          (integralDef_11 (x' / p) / x' - integralDef_11 (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := aux_le_lem_499 h_step_3702 h_step_11524
              (p := (p : ℝ)) (by exact_mod_cast (hS₁ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (h_step_24277 c p)
      _ = ∫ v in Set.Ioi (Real.log x'),
          (auxDef_4552 (Real.log x') v - auxDef_4552 (Real.log X) v) * logFinsetSumDef_10 S₁ v :=
          integral_log_mem_of_finset_lem (fun p hp => (hS₁ p hp).pos) h_step_3702 h_step_11524
      _ ≤ 12 * Real.log 4 * (X - x') / x' :=
          integral_log_le_lem h_step_3702 h_step_11524 (le_of_finset_lem_70 S₁)
            fun v => (le_of_prime_finset_lem_2 hS₁ v).trans (exp_log_le_lem_16 v)
  have h_step_26519 : x⁻¹ ≤ ε := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_7756 : 12 * Real.log 4 * X / Z ≤ 12 * Real.log 4 * ε := by
    have hXZ : X ≤ ε * Z := by
      calc X = x⁻¹ * (X * x) := by field_simp
        _ ≤ x⁻¹ * X ^ 2 := by
            gcongr
            nlinarith
        _ ≤ ε * Z := mul_le_mul h_step_26519 aux_sym_5944 (sq_nonneg _) hε0
    rw [mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    exact hXZ
  have h_step_2075 : 12 * Real.log 4 * (X - x') / x' ≤ 24 * Real.log 4 * ε := by
    rw [div_le_iff₀ h_step_13186]
    have h2 : X - x' ≤ 2 * ε * x' := by nlinarith
    nlinarith
  have h_step_35653 : (C + 36 * Real.log 4) * ε = C * ε + 36 * Real.log 4 * ε := by ring
  linarith

end aux_sym_9833
