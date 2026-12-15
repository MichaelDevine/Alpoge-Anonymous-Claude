import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart17
import Proofs.ConvexMeasure.CoreArithmeticNs3364ZmodPrime4Part2

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

namespace CoreArithmeticNs1506
variable {R : CoreArithmeticLawsNs4 K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem core_arithmetic_le_lem_6456 (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two Q).le 19

private theorem core_arithmetic_le_lem_4836 {Q : ℕ} (hQ : 16 ≤ Q) :
    2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h₁ : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h₂ : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [← pow_mul]; ring_nf
    _ ≤ (2 * Q) ^ 38 * 2 := by gcongr
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := by gcongr
    _ = Q ^ 50 := by ring

theorem core_arithmetic_prop_lem_940 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (hg : CoreArithmeticNs1506 R q m) :
    IsCoreArithmeticLePred196 K q (R.submodule_eq_lem_8 q m) R.matrixDef_10 := by
  intro y e hy he h_eq_hyp_2968
  set Λ := R.submodule_eq_lem_8 q m
  obtain ⟨g, hoff, hdist⟩ := hg.core_arithmetic_prop_lem_474 h hs
  obtain ⟨-, -, -, -, val_fld_5448, -, -, core_arithmetic_eq_lem_9794, -⟩ := CoreArithmeticNs60.core_arithmetic_prop_lem_3226 core_arithmetic_eq_lem_20226
      core_arithmetic_eq_lem_12288 CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  have hsym : CoreArithmeticNs60.IsCoreArithmeticExistsPred368 K.level R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    simpa using core_arithmetic_eq_lem_9794 K.level R.I R.matrixDef_10 g⁻¹ y e _ _ 1 h_eq_hyp_2968
      (convex_measure_prop_of_prime_lem_40 h hs R q m g hoff)
  have hgy := hy.smul h g
  have hnorm : norm_integral_eq_of_measurable_lem (g • y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := CombinatoricsGraphNs514.core_arithmetic_eq_lem_25076 g hy.1
  have hY : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := convex_measure_eq_zero_lem_728 _
  have hQ : 16 ≤ K.Q := le_trans (by norm_num) h.prop_fld_278
  have hk₁ := core_arithmetic_le_lem_6456 K.Q
  have hk₂ := core_arithmetic_le_lem_4836 hQ
  have hk₃ : 2 * (19 * (Nat.log 2 K.Q + 1)) ≤ 38 * K.Q := by
    have := Nat.log_lt_self 2 (show K.Q ≠ 0 by omega)
    omega
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk₁ hk₂ hk₃
  have h_ne_zero_hyp_200 : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hk₁
  have h_tot_deg_hyp_8 : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk₂
  have h_le_hyp_12438 : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hk₃
  have h_le_hyp_15132 : √2 ^ (2 * k) = 2 ^ k := by rw [pow_mul, Real.sq_sqrt zero_le_two]
  have h_le_hyp_14146 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.level.core_arithmetic_le_lem_1038 :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ two_pos).trans hk₂)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.level.core_arithmetic_le_lem_1038 := h.low.1
  have hD := h.core_arithmetic_le_lem_4090
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.convex_measure_le_lem_3906
  have hX : (1 : ℝ) ≤ (K.Q : ℝ) ^ 10 * K.ρ :=
    one_le_mul_of_one_le_of_one_le (h.core_arithmetic_le_lem_3050 10) hρ
  have hc : 2 * K.level.schemesCurvesDef_788 * (K.level.core_arithmetic_le_lem_1038 : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ *
      K.D₀ :=
    calc _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.matrix_linear_le_lem_536
      _ ≤ K.J := div_le_self h.core_arithmetic_le_lem_4924.le (h.core_arithmetic_le_lem_3050 60)
      _ ≤ K.D₀ := h.low.2.2.1
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := le_mul_of_one_le_left hD.le hX
  have h_eq_hyp_8532 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ +
      2 * K.level.schemesCurvesDef_788 * (K.level.core_arithmetic_le_lem_1038 : ℝ) ^ 2) ≤ K.level.abelianHeightsDef_622 :=
    calc _ ≤ (2 : ℝ) ^ (2 * k) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) := by gcongr; linarith
      _ = (2 : ℝ) ^ (2 * k) * 2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.level.abelianHeightsDef_622 := h.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.level.coreArithmeticDef_304 <
      K.level.IsDisjointAbsPrimeEventuallyPred.card := by
    apply h.card_le_lem_716
    have e₁ := h.core_arithmetic_le_lem_3370 (i := 1) (j := 10) (by norm_num)
    have e₂ := h.core_arithmetic_le_lem_3370 (i := 10) (j := 60) (by norm_num)
    have e₃ : 2 * ((2 * k : ℕ) : ℝ) * K.level.coreArithmeticDef_304 ≤ 2 * (38 * K.Q) * K.μ := by
      gcongr
      exacts [h.coreArithmeticDef_1400.1, h.coreArithmeticDef_1400.2.1]
    rw [pow_one] at e₁
    nlinarith [h.core_arithmetic_le_lem_3050 10, h.card_le_lem_364, h.core_arithmetic_le_lem_6550]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J := by
    have := h.core_arithmetic_le_lem_2562; have := h.core_arithmetic_le_lem_4924; positivity
  have ha' : 0 ≤ K.mvpolyPolyFinrankDef 60 * K.J := mul_nonneg (h.core_arithmetic_le_lem_6698 60).le h.core_arithmetic_le_lem_4924.le
  have main := val_fld_5448 K.level R.I _ _ _ _ (hg.MatrixLinearNs108 h hs) ha ha'
    (div_nonneg h.core_arithmetic_le_lem_4924.le (h.core_arithmetic_le_lem_914 60).le) h.coreArithmeticDef_1400.1 (2 * k) (g • y) _ _ e _
    hgy.1 hgy.2.1 hgy.2.2 h_le_hyp_14146 h_eq_hyp_8532 hsym he hcard
  rw [h_le_hyp_15132, hnorm] at main
  have hvol : (A.pl q).convex_measure_eq_lem_7024 Λ = 0 := ((A.pl q).abs_eq_zero_lem_218 ((m : ℝ≥0) • R.y₀) 0).2.1
  have h_eq_zero_hyp_114 : (A.pl q).convex_measure_eq_lem_7024 (g • Λ) = 0 := (A.witt_subspace_eq_lem_2598 q g _).1.trans hvol
  have hinv : CoreArithmeticNs2618.logPrimePrimeDef d q (g • Λ) (g • y) = CoreArithmeticNs2618.logPrimePrimeDef d q Λ y :=
    (CoreArithmeticNs2618.prime_eq_lem_146 A d q g Λ).2.2.1 y hy.1
  have hlip := (abs_le.1 ((CoreArithmeticNs2618.core_arithmetic_eq_lem_24046 A d q _ _ h_eq_zero_hyp_114 hvol).2.1 (g • y))).1
  rw [hinv, hnorm] at hlip
  have matrix_linear_mem_of_ideal_lem_42 : Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist (g • Λ) Λ) ≤
      2 * K.mvpolyPolyFinrankDef 11 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
    calc _ ≤ Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (m * (2 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152))) := by
          gcongr
      _ = (m * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by ring
      _ ≤ K.coreArithmeticDef_2540 * (2 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
          have := h.core_arithmetic_le_lem_2562
          gcongr
          linarith [hg.hi, h.abelian_heights_le_lem_248.1]
      _ = 2 * K.mvpolyPolyFinrankDef 11 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
          have h₁ := K.core_arithmetic_eq_lem_19818 0
          rw [zero_add, K.core_arithmetic_eq_lem_9314] at h₁
          rw [← h.core_arithmetic_eq_lem_7064 (a := 2) (i := 11) (j := 13) rfl]
          linear_combination (2 * (K.Q : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) * h₁
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have hE : ∀ {i j : ℕ}, i ≤ j → K.mvpolyPolyFinrankDef j * K.J ≤ K.mvpolyPolyFinrankDef i * K.J :=
    fun hij => mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_1632 hij) matrix_eq_zero_lem_168.le
  have h_exp_le_hyp_114 : ∀ {i j : ℕ}, i < j → 100 * (K.mvpolyPolyFinrankDef j * K.J) ≤ K.mvpolyPolyFinrankDef i * K.J :=
    fun hij => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_548 hij) matrix_eq_zero_lem_168.le
  have c₀ : (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J / 2 ^ k ≤ K.mvpolyPolyFinrankDef 11 * K.J :=
    calc _ ≤ (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (h.core_arithmetic_le_lem_914 19) h_ne_zero_hyp_200
      _ = K.mvpolyPolyFinrankDef 11 * K.J := by
          have := h.core_arithmetic_le_lem_6550.ne'
          rw [K.core_arithmetic_eq_lem_1796]
          field_simp
  have c₁ : ((K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J / 2 ^ k + 2 * (K.mvpolyPolyFinrankDef 60 * K.J) +
      2 * K.mvpolyPolyFinrankDef 11 * K.J) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ K.mvpolyPolyFinrankDef 10 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    gcongr
    linarith [hE (i := 11) (j := 60) (by norm_num), h_exp_le_hyp_114 (i := 10) (j := 11) (by norm_num),
      mul_pos (h.core_arithmetic_le_lem_6698 11) matrix_eq_zero_lem_168]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J +
      2 * (K.mvpolyPolyFinrankDef 60 * K.J)) ≤ (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_152 * K.J := by
    have hP : 0 < K.coreArithmeticDef_152 * K.J := mul_pos h.core_arithmetic_le_lem_2562 matrix_eq_zero_lem_168
    have b₁ : K.mvpolyPolyFinrankDef 60 * K.J ≤ (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J := by
      have := hE (Nat.zero_le 60)
      rw [K.core_arithmetic_eq_lem_9314] at this
      exact (this.trans (le_mul_of_one_le_left hP.le (h.core_arithmetic_le_lem_3050 8))).trans_eq (by ring)
    have b₂ := h.core_arithmetic_le_lem_3370 (i := 9) (j := 10) (by norm_num)
    have b₃ := h.core_arithmetic_le_lem_3370 (i := 10) (j := 11) (by norm_num)
    calc _ ≤ (152 * K.Q) * (3 * ((K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.coreArithmeticDef_152 * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.coreArithmeticDef_152 * K.J) := by
          gcongr
          linarith [h.core_arithmetic_le_lem_914 9]
      _ = (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_152 * K.J := by ring
  have c₂ : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J +
      2 * (K.mvpolyPolyFinrankDef 60 * K.J)) * K.level.coreArithmeticDef_2036 ≤ K.mvpolyPolyFinrankDef 49 * K.J :=
    calc _ ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J +
          2 * (K.mvpolyPolyFinrankDef 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left h.trace.1 (mul_nonneg (by positivity) (by linarith))
      _ ≤ (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_152 * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.mvpolyPolyFinrankDef 49 * K.J := by
          have := h.core_arithmetic_le_lem_6550.ne'
          rw [K.core_arithmetic_eq_lem_1796]
          field_simp
  have c₃ : K.mvpolyPolyFinrankDef 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.mvpolyPolyFinrankDef 40 * K.J := by
    have f : K.J / (K.Q : ℝ) ^ 60 ≤ K.mvpolyPolyFinrankDef 60 * K.J := by
      rw [K.core_arithmetic_eq_lem_1796, div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left matrix_eq_zero_lem_168.le h.core_arithmetic_le_lem_2964
    linarith [hE (i := 41) (j := 49) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
      h_exp_le_hyp_114 (i := 40) (j := 41) (by norm_num), mul_pos (h.core_arithmetic_le_lem_6698 41) matrix_eq_zero_lem_168]
  linarith [mul_le_mul_of_nonneg_right hB he]

end CoreArithmeticNs1506

end ExplicitBounds.CoreArithmeticNs3364
