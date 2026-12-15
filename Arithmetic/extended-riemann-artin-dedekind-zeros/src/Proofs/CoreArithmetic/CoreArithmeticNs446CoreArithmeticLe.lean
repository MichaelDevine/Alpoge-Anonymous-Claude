module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CombinatoricsGraphNs678MatrixLinearNs104
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogExpIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs446

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

theorem core_arithmetic_le_lem_410 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (σ : Type) [Fintype σ]
      (q q₁ q₁' q₂ q₃ : ℕ) (a b : σ → AbelianHeightsNs136) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ (α : σ) (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → (Q : ℝ) ≤ q → Nonempty (w.ConvexMeasureNs1206 sc Q ((b α).convex_measure_eq_lem_2594 h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 hH ce
  refine ⟨cF + 3, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em hy α Q _ h_le_hyp_13352 hQq
  have hS := hy.prime_val_lt_lem_2
  have hst := hy.step
  have val_fld_5822 : 1 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have hη : 0 < η := hst.coeff_eq_lem_930
  have val_fld_128 : η ≤ 1 / 50 := by linarith [hst.convex_measure_le_lem_2342]
  have hh : 0 < h := lt_of_lt_of_le (pow_pos val_fld_2864 c) hS.prop_fld_1688
  have h_mem_hyp_2814 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hS.prop_fld_1688
  have h_le_hyp_4734 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_mem_hyp_2814 val_fld_5822
  have hΘ : 100 ≤ Θ := hst.ge
  have h_le_hyp_2042 : Θ ^ 3 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 3 ≤ c)) hst.pow_le
  have h_step_hyp_36490 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
  have h_step_hyp_57098 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
  have h_step_hyp_56404 : 100 * (Θ * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have prop_fld_1586 : Θ ≤ sc.T := by nlinarith
  have core_arithmetic_exists_lem_758 : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hy.prop_fld_1722
  set k₁ : ℤ := ⌈Real.log 2 / η⌉ with hk₁
  have hb := hy.prop_fld_1058 α
  obtain ⟨hsr, h_val_hyp_138, h_mem_hyp_1824, -⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.convex_measure_ne_zero_of_cont_mono_lem (b α) hb hh hη val_fld_128
  set g := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 k₀ k₁ with hg
  have hβ : g.β = h * Real.exp (k₀ * η) := rfl
  have val_fld_2826 : Real.exp (k₀ * η) ≤ 1 := by
    calc Real.exp (k₀ * η) ≤ Real.exp 0 := Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg core_arithmetic_exists_lem_758 hη.le)
      _ = 1 := Real.exp_zero
  have h_log_le_hyp_640 : 1 ≤ Real.exp (k₀ * η) * Θ := by
    have e1 : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
      rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := e1.symm
      _ ≤ Real.exp (k₀ * η) * Θ := mul_le_mul_of_nonneg_left hy.exp_le_of_log_lem_10 (Real.exp_pos _).le
  have h_lt_hyp_2036 : 0 < g.β := g.val_fld_5168
  have h_step_hyp_57952 : g.β ≤ h := by
    rw [hβ]
    calc h * Real.exp (k₀ * η) ≤ h * 1 := mul_le_mul_of_nonneg_left val_fld_2826 hh.le
      _ = h := mul_one h
  have h_le_hyp_7538 : h ≤ g.β * Θ := by
    rw [hβ]
    calc h = h * 1 := (mul_one h).symm
      _ ≤ h * (Real.exp (k₀ * η) * Θ) := mul_le_mul_of_nonneg_left h_log_le_hyp_640 hh.le
      _ = h * Real.exp (k₀ * η) * Θ := by ring
  have h_le_hyp_13958 : h ≤ sc.T * g.β := by
    calc h ≤ g.β * Θ := h_le_hyp_7538
      _ ≤ g.β * sc.T := mul_le_mul_of_nonneg_left prop_fld_1586 h_lt_hyp_2036.le
      _ = sc.T * g.β := mul_comm _ _
  have h_mem_hyp_3552 : g.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right h_step_hyp_57952 val_fld_2864.le
  have h_le_hyp_11338 : (g.β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by positivity) h_mem_hyp_3552 cF).trans (pow_le_pow_right₀ h_le_hyp_4734 (by omega))
  have h_le_hyp_12076 : 0 ≤ k₁ := Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le)
  have h_le_hyp_916 : 0 ≤ k₁ - k₀ := by have := hy.prop_fld_1722; omega
  have hKr : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg h_le_hyp_916
    exact_mod_cast h1
  have h_log_lt_hyp_48 : (k₁ : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_lt_d9
  have h_log_eq_hyp_10 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_le_hyp_12432 : (k₁ : ℝ) ≤ Θ + 1 := by
    have log_height_le_lem_26 : Real.log 2 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      have : Real.log 2 ≤ 1 := by linarith
      nlinarith [inv_pos.2 hη]
    linarith [hst.eta]
  have h_le_hyp_5296 : (k₁ : ℝ) * η ≤ 1 := by
    have h1 := mul_lt_mul_of_pos_right h_log_lt_hyp_48 hη
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith [hst.convex_measure_le_lem_2342]
  have h_step_hyp_54092 : -((k₀ : ℝ) * η) ≤ Θ := by
    linarith [Real.add_one_le_exp (-((k₀ : ℝ) * η)), hy.exp_le_of_log_lem_10]
  have h_step_hyp_26706 : -(k₀ : ℝ) ≤ Θ * Θ := by
    have e : -(k₀ : ℝ) = -((k₀ : ℝ) * η) * η⁻¹ := by
      rw [neg_mul, mul_assoc, mul_inv_cancel₀ hη.ne', mul_one]
    rw [e]
    calc -((k₀ : ℝ) * η) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right h_step_hyp_54092 (inv_pos.2 hη).le
      _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left hst.eta (by linarith)
  have h_abs_le_hyp_20 : ((g.K : ℕ) : ℝ) ≤ sc.T := by
    show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKr]
    linarith
  have h_exp_le_hyp_98 : Real.exp ((g.K : ℕ) * g.η) ≤ sc.T := by
    show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKr, sub_mul, sub_eq_add_neg, Real.exp_add]
    have h1 : Real.exp ((k₁ : ℝ) * η) ≤ 3 := by
      calc Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 h_le_hyp_5296
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp ((k₁ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) ≤ 3 * Θ :=
          mul_le_mul h1 hy.exp_le_of_log_lem_10 (Real.exp_pos _).le (by norm_num)
      _ ≤ sc.T := by linarith
  have h_step_hyp_55652 : sc.T ^ cF ≤ g.β := by
    have h1 : sc.T ^ cF * Θ ≤ g.β * Θ := by
      calc sc.T ^ cF * Θ ≤ sc.T ^ cF * sc.T := mul_le_mul_of_nonneg_left prop_fld_1586 (by positivity)
        _ = sc.T ^ (cF + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
        _ ≤ h := hS.prop_fld_1688
        _ ≤ g.β * Θ := h_le_hyp_7538
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hW : ArtinGaloisNs1314 cF sc g sc.T := by
    refine ⟨h_abs_le_hyp_20, h_exp_le_hyp_98, h_step_hyp_55652, h_le_hyp_11338.trans hS.convex_measure_le_lem_1784, h_le_hyp_11338.trans hS.prop_fld_1558, hS.prop_fld_1294, ?_, hS.artin_galois_le_lem_1012⟩
    intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
    gcongr
  have hτ : g.β⁻¹ ≤ sc.τ := by
    refine le_trans ?_ hS.prop_fld_2040
    rw [inv_eq_one_div, div_le_iff₀ h_lt_hyp_2036]
    calc (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh.ne').symm
      _ ≤ h⁻¹ * (sc.T * g.β) := mul_le_mul_of_nonneg_left h_le_hyp_13958 (inv_pos.2 hh).le
      _ = sc.T * h⁻¹ * g.β := by ring
  have hm : r ≤ sc.n := by exact_mod_cast hy.r_le
  have h_step_hyp_19264 : ConvexMeasureNs1910 sc.n ((b α).convex_measure_eq_lem_2594 h η) :=
    ⟨hsr.1, hsr.2.1, hsr.2.2.1, fun j hj => hsr.2.2.2 j (hm.trans hj)⟩
  have hY : 0 ≤ sc.Y ^ sc.n := by
    obtain ⟨CoreArithmeticInjNs2, h_prod_le_hyp_18⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
    have h_le_hyp_11400 : sc.lo ≤ sc.Y := ((sc.computable_exists_lem_38 CoreArithmeticInjNs2 h_prod_le_hyp_18).1).trans (sc.computable_exists_lem_38 CoreArithmeticInjNs2 h_prod_le_hyp_18).2
    have h_le_hyp_15048 : 0 ≤ sc.lo := le_trans (by positivity) hS.convex_measure_le_lem_1784
    exact pow_nonneg (h_le_hyp_15048.trans h_le_hyp_11400) _
  have h_step_hyp_34450 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    (mul_le_mul_of_nonneg_left h_le_hyp_11338 hY).trans (hy.val_fld_6168.trans h_le_hyp_13352)
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_log_hyp_64 : Real.log Q ≤ sc.T :=
    ((Real.log_le_log h_ne_zero_hyp_604 hQq).trans hy.log_le_fld_12).trans prop_fld_1586
  exact hF w sc g hW (h_le_hyp_11338.trans hS.prop_fld_2206) hS.polynomial_rings_iff_lem_178 hτ ((b α).convex_measure_eq_lem_2594 h η) Q h_step_hyp_19264 h_mem_hyp_1824 h_val_hyp_138 h_step_hyp_34450 h_log_hyp_64

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs446
