module

public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLtPart4
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1388ConvexMeasure668

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1388.ConvexMeasureNs1570

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def matrix_linear_exists_lem_612 (sc : CoreArithmeticNs3364) (k : ℕ) (hG : 4 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := sc.log_le_fld_60.trans (by linarith [sc.artin_galois_le_lem_1846])
  artin_galois_le_lem_1846 := by linarith [sc.artin_galois_le_lem_1846]
  polynomial_rings_le_lem_1844 := hG
  polynomial_rings_lt_lem_40 := by have := sc.artin_galois_le_lem_1846; positivity
  tot_deg_le_lem_36 := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.artin_galois_le_lem_1846]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244
  prop_fld_2020 := by
    have hT : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
    refine sc.prop_fld_2020.trans (pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  prop_fld_1558 := by
    have he0 := sc.polynomial_rings_lt_lem_40
    have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844, sc.artin_galois_le_lem_1846]
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by have := sc.artin_galois_le_lem_1846; positivity
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 20) sc.prop_fld_1558
    exact div_le_div_of_nonneg_left h_ne_zero_hyp_1506 he0 (by linarith)

theorem zmod_eq_lem_188 (hS : IsExpGaloisExistsPred) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (s : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      MatrixLinearNs708 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 → ∀ J : w.ConvexMeasureNs1206 s Q a,
        ∃ (hG : 4 * s.T ≤ s.G) (he : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹),
          (∃ J' : w.ConvexMeasureNs1206 (matrix_linear_exists_lem_612 s k hG he) Q a, J'.Y = J.Y) ∧
          ∃ (Q₂ : ℕ) (_ : NeZero Q₂), 4 * (Q : ℝ) ≤ s.τ * Q₂ ∧ Real.log Q₂ ≤ 2 * s.T ∧
            Nonempty (w.ConvexMeasureNs1206 (matrix_linear_exists_lem_612 s k hG he) Q₂ a) := by
  obtain ⟨cH, hH⟩ := log_card_le_of_galois_lem hS
  refine ⟨2 * cH * (2 * k + 3) + 4 * k + 40, ?_⟩
  intro w s g q₀ l L m a q _ h_closed_hyp_32 Q _ hQ h_log_hyp_64 J
  set C := 2 * cH * (2 * k + 3) + 4 * k + 40 with hC
  obtain ⟨⟨⟨he, h_mem_hyp_2884⟩, hW⟩, hG, -, -, -, -, -, -, -, hon, -, -, -⟩ := h_closed_hyp_32
  have hT := s.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ s.T := by linarith
  have val_fld_2864 : 0 < s.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hW.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ val_fld_5822
  have h_step_hyp_14712 : s.T ≤ g.β * s.T := le_mul_of_one_le_left val_fld_2864.le hβ
  have h_le_hyp_2200 : 4 * s.T ≤ s.T ^ 2 := by nlinarith
  have h_step_hyp_53676 : ∀ j : ℕ, (4 * s.T) ^ j ≤ s.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) h_le_hyp_2200 j
  have val_fld_2790 : 4 * s.T ≤ s.G := by
    calc 4 * s.T ≤ s.T ^ 2 := h_le_hyp_2200
      _ ≤ (g.β * s.T) ^ 2 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_14712 2
      _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ h_mem_hyp_3552 (by omega)
      _ ≤ s.G := hG
  have hA : 4 * (4 * s.T) ^ (k + 1) ≤ s.T ^ C := by
    calc 4 * (4 * s.T) ^ (k + 1) ≤ s.T * s.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (h_step_hyp_53676 _) (by positivity) val_fld_2864.le
      _ = s.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ s.T ^ C := pow_le_pow_right₀ val_fld_5822 (by omega)
  have hpos : 0 < 4 * (4 * s.T) ^ (k + 1) := by positivity
  have h_lt_hyp_2108 : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹ := by
    have h1 : (s.T ^ C)⁻¹ ≤ (4 * (4 * s.T) ^ (k + 1))⁻¹ := inv_anti₀ hpos hA
    have h2 : 4 * (4 * (4 * s.T) ^ (k + 1))⁻¹ = ((4 * s.T) ^ (k + 1))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_mul]
    linarith
  refine ⟨val_fld_2790, h_lt_hyp_2108, ?_, ?_⟩
  · exact AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w J (sc' := matrix_linear_exists_lem_612 s k val_fld_2790 h_lt_hyp_2108) rfl rfl rfl rfl (by show s.T ≤ 4 * s.T; linarith)
      (by show s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹; linarith [s.polynomial_rings_lt_lem_40]) le_rfl le_rfl J.hat
  have h_step_hyp_9860 : (2 * (k + 1) + 1) * cH ≤ C := by
    have e1 : (2 * (k + 1) + 1) * cH = cH * (2 * k + 3) := by ring
    have e2 : 2 * cH * (2 * k + 3) = 2 * (cH * (2 * k + 3)) := by ring
    rw [e1, hC, e2]
    generalize cH * (2 * k + 3) = x
    omega
  have h_mem_hyp_3354 : 2 * ((k + 1) * cH) ≤ C := by
    have matrix_linear_eq_lem_9940 : 2 * ((k + 1) * cH) + cH = (2 * (k + 1) + 1) * cH := by ring
    omega
  have val_fld_4140 : (C : ℝ) * Real.log (g.β * s.T) ≤ s.T := by
    have h_lt_hyp_40 : 0 < (g.β * s.T) ^ C := pow_pos (by linarith) C
    have h1 : Real.log ((g.β * s.T) ^ C) ≤ Real.log s.Y :=
      Real.log_le_log h_lt_hyp_40 (hW.2.2.2.1.trans s.combinatorics_graph_le_lem_1604)
    rw [Real.log_pow] at h1
    linarith [s.log_le_lem_88]
  have h_le_hyp_11608 : 0 ≤ Real.log (g.β * s.T) := Real.log_nonneg h_mem_hyp_3552
  have h_log_le_hyp_372 : Real.log g.β ≤ Real.log (g.β * s.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) val_fld_5822)
  have h_log_le_hyp_1088 : 0 ≤ Real.log g.β := Real.log_nonneg hβ
  have h_le_hyp_9218 : (20 : ℝ) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 20 ≤ C by omega)) h_le_hyp_11608
  have h_le_hyp_9776 : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; push_cast; linarith) h_le_hyp_11608
  have h_step_hyp_49958 : 4 * s.T ≤ (4 * s.T) ^ (k + 1) := le_self_pow₀ (by linarith) (by omega)
  have h_log_le_hyp_1004 : Real.log (4 * s.T) ≤ 2 * Real.log (g.β * s.T) := by
    calc Real.log (4 * s.T) ≤ Real.log (s.T ^ 2) := Real.log_le_log (by positivity) h_le_hyp_2200
      _ = 2 * Real.log s.T := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.log (g.β * s.T) := by linarith [Real.log_le_log val_fld_2864 h_step_hyp_14712]
  have h_log_hyp_412 : Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (g.β * s.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  set MatrixLinearNs328 : ℝ := 4 * Q * g.β with hM1
  set M2 : ℝ := s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH with hM2
  have h_le_hyp_834 : 1 ≤ MatrixLinearNs328 := by rw [hM1]; nlinarith
  have h_log_hyp_494 : Real.log MatrixLinearNs328 ≤ 3 * s.T / 2 := by
    rw [hM1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 4 ≤ 3 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    linarith
  have h_log_hyp_120 : Real.log M2 ≤ 3 * s.T / 2 := by
    have h_mem_hyp_2608 : 0 < s.Y := by linarith [s.combinatorics_graph_le_lem_1878]
    rw [hM2, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (cH : ℝ) * ((2 * k + 3) * Real.log (g.β * s.T)) :=
      mul_le_mul_of_nonneg_left h_log_hyp_412 (Nat.cast_nonneg _)
    have h2 := s.log_le_fld_60
    nlinarith
  set M : ℝ := max MatrixLinearNs328 M2 with hM
  have h_le_hyp_13892 : 1 ≤ M := h_le_hyp_834.trans (le_max_left _ _)
  have h_le_hyp_3986 : Real.log M ≤ 3 * s.T / 2 := by
    rcases le_total MatrixLinearNs328 M2 with h | h
    · rw [hM, max_eq_right h]; exact h_log_hyp_120
    · rw [hM, max_eq_left h]; exact h_log_hyp_494
  have h_step_hyp_11076 : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  haveI : NeZero ⌈M⌉₊ := ⟨h_step_hyp_11076.ne'⟩
  have h_le_hyp_12220 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_le_hyp_8614 : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_log_hyp_436 : Real.log (⌈M⌉₊ : ℝ) ≤ 2 * s.T := by
    have h1 := Real.log_le_log (by positivity) h_le_hyp_8614
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    linarith
  refine ⟨⌈M⌉₊, inferInstance, ?_, h_log_hyp_436, ?_⟩
  · have h1 : MatrixLinearNs328 ≤ (⌈M⌉₊ : ℝ) := (le_max_left _ _).trans h_le_hyp_12220
    have h_step_hyp_38728 : 1 ≤ s.τ * g.β := by
      have := mul_le_mul_of_nonneg_right h_mem_hyp_2884 (by linarith : (0 : ℝ) ≤ g.β)
      rwa [inv_mul_cancel₀ (by linarith)] at this
    calc 4 * (Q : ℝ) ≤ 4 * Q * (s.τ * g.β) := le_mul_of_one_le_right (by positivity) h_step_hyp_38728
      _ = s.τ * MatrixLinearNs328 := by rw [hM1]; ring
      _ ≤ s.τ * ⌈M⌉₊ := mul_le_mul_of_nonneg_left h1 s.core_arithmetic_lt_lem_244.le
  · have deriv_coeff_nat_deg_le_lem_6 : ((4 * s.T) ^ (k + 1)) ^ cH ≤ s.T ^ C := by
      rw [← pow_mul]; exact (h_step_hyp_53676 _).trans (pow_le_pow_right₀ val_fld_5822 h_mem_hyp_3354)
    have hb : (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (g.β * s.T) ^ C := by
      calc (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ ((g.β * s.T) ^ (2 * (k + 1) + 1)) ^ cH := by
            apply pow_le_pow_left₀ (by positivity)
            calc g.β * (4 * s.T) ^ (k + 1) ≤ g.β * s.T ^ (2 * (k + 1)) :=
                  mul_le_mul_of_nonneg_left (h_step_hyp_53676 _) (by linarith)
              _ ≤ g.β ^ (2 * (k + 1) + 1) * s.T ^ (2 * (k + 1) + 1) :=
                  mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ val_fld_5822 (by omega)) (by positivity)
                    (by positivity)
              _ = (g.β * s.T) ^ (2 * (k + 1) + 1) := (mul_pow _ _ _).symm
        _ = (g.β * s.T) ^ ((2 * (k + 1) + 1) * cH) := by rw [← pow_mul]
        _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ h_mem_hyp_3552 h_step_hyp_9860
    have he1 : s.e ≤ 1 := s.tot_deg_le_lem_36.trans (by rw [div_le_one val_fld_2864]; exact val_fld_5822)
    have hτ : s.τ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := by
      have h1 : s.e / s.T ≤ s.e := div_le_self s.polynomial_rings_lt_lem_40.le val_fld_5822
      have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
        pow_le_of_le_one (div_nonneg s.polynomial_rings_lt_lem_40.le val_fld_2864.le) (h1.trans he1) (by norm_num)
      have h3 : (s.T ^ C)⁻¹ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6
      exact s.prop_fld_2020.trans (h2.trans (h1.trans (he.trans h3)))
    have matrix_linear_eq_lem_5150 : (⌈M⌉₊ : ℝ) ≤ Real.exp (4 * s.T) := by
      rw [← Real.exp_log (by exact_mod_cast h_step_hyp_11076 : (0 : ℝ) < ⌈M⌉₊)]
      exact Real.exp_le_exp.2 (by linarith)
    have hQb : s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans h_le_hyp_12220
    have h_eq_hyp_6304 : ArtinGaloisNs1314 cH s g ((4 * s.T) ^ (k + 1)) :=
      convex_measure_prop_lem_668 hW ((by linarith : s.T ≤ 4 * s.T).trans h_step_hyp_49958) deriv_coeff_nat_deg_le_lem_6 hb
    exact hH w (matrix_linear_exists_lem_612 s k val_fld_2790 h_lt_hyp_2108) g ((4 * s.T) ^ (k + 1)) h_step_hyp_49958 le_rfl h_eq_hyp_6304 (hb.trans hG) hτ h_mem_hyp_2884 a ⌈M⌉₊
      J.convex_measure_eq_lem_2594 hon J.le_one hQb matrix_linear_eq_lem_5150

end ArtinDedekindLSeries.ConvexMeasureNs1388.ConvexMeasureNs1570
