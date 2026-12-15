import Proofs.WittSubspace.WittSubspaceNs612DescentMvpolyPolyIdeal

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open NumberField Height Module
open AbcStatement (ht)
open scoped nonZeroDivisors

namespace WittSubspaceNs380

theorem fin_place_prod_le_lem {α : Type*} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) : ∏ᶠ a, f a ≤ 1 := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _
  · rw [finprod_of_infinite_mulSupport hf]

theorem fin_place_ideal_le_lem {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (x : 𝓞 F) : v (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal v) x

theorem log_le_of_inf_place_lem_20 {F : Type} [Field F] [NumberField F] (a : 𝓞 F) {m : ℕ} (hm : 0 < m)
    (ha : ∀ w : InfinitePlace F, w (a : F) ≤ m) : ht ((a : F) / m) ≤ Real.log m := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hm0 : (m : F) ≠ 0 := by exact_mod_cast hm.ne'
  have hx : ![(a : F), (m : F)] ≠ 0 := fun h => hm0 (by simpa using congrFun h 1)
  have h_step_hyp_54466 : ∀ w : InfinitePlace F, 0 ≤ ⨆ i, w (![(a : F), (m : F)] i) := fun w =>
    Real.iSup_nonneg fun _ => apply_nonneg _ _
  have hinf : ∀ w : InfinitePlace F, (⨆ i, w (![(a : F), (m : F)] i)) ≤ m := fun w =>
    ciSup_le fun i => by fin_cases i <;> simp [ha w, InfinitePlace.map_natCast]
  have h_step_hyp_31564 : ∀ v : FinitePlace F, 0 ≤ ⨆ i, v (![(a : F), (m : F)] i) := fun v =>
    Real.iSup_nonneg fun _ => apply_nonneg _ _
  have hfin : ∀ v : FinitePlace F, (⨆ i, v (![(a : F), (m : F)] i)) ≤ 1 := fun v =>
    ciSup_le fun i => by
      fin_cases i
      · exact fin_place_ideal_le_lem v a
      · simpa using fin_place_ideal_le_lem v (m : 𝓞 F)
  have hH : mulHeight ![(a : F), (m : F)] ≤ (m : ℝ) ^ finrank ℚ F := by
    rw [NumberField.mulHeight_eq hx, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    calc _ ≤ (∏ w : InfinitePlace F, (m : ℝ) ^ w.mult) * 1 :=
          mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (h_step_hyp_54466 w) _)
            fun w _ => pow_le_pow_left₀ (h_step_hyp_54466 w) (hinf w) _) (fin_place_prod_le_lem h_step_hyp_31564 hfin)
            (finprod_nonneg h_step_hyp_31564) (Finset.prod_nonneg fun _ _ => by positivity)
      _ = _ := mul_one _
  have diff_on_diff_exists_lem_8 : logHeight₁ ((a : F) / m) ≤ finrank ℚ F * Real.log m := by
    rw [logHeight₁_div_eq_logHeight, logHeight_eq_log_mulHeight, ← Real.log_pow]
    exact Real.log_le_log (mulHeight_pos _) hH
  unfold AbcStatement.ht
  rw [div_le_iff₀ hd]
  linarith

end WittSubspaceNs380

open WittSubspaceNs380 in
theorem witt_subspace_eq_lem_3042 : WittSubspaceNs380 := by
  intro hB F _ _ n hn
  set d : ℝ := (finrank ℚ F : ℝ) with h_abs_hyp_130
  set M : ℝ := (∑ w : InfinitePlace F, w.mult * n w) / d with h_step_hyp_46418
  set μ : ℝ := finrankExpDef_4 F with h_step_hyp_22160
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by
    have : 1 ≤ finrank ℚ F := Module.finrank_pos
    rw [h_abs_hyp_130]
    exact_mod_cast this
  have core_arithmetic_exists_lem_828 : 0 < d := by linarith
  have h_log_le_hyp_836 : 0 ≤ Real.log d := Real.log_nonneg core_arithmetic_eq_lem_3242
  have hD : 0 ≤ discrFinrankLogDef_4 F := by
    unfold discrFinrankLogDef_4
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
      have h := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  have h_log_hyp_194 : Real.log μ = Real.log 2 + 2 * Real.log d + discrFinrankLogDef_4 F := by
    rw [h_step_hyp_22160, finrankExpDef_4, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num)
      (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hμ0 : 0 < μ := by rw [h_step_hyp_22160, finrankExpDef_4]; positivity
  have hμ1 : 1 ≤ μ := by
    have : 0 ≤ Real.log μ := by rw [h_log_hyp_194]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
    rwa [Real.log_nonneg_iff hμ0] at this
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = d := by
    rw [h_abs_hyp_130]; exact_mod_cast InfinitePlace.sum_mult_eq
  have prop_fld_1538 : 0 ≤ M := div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hn w)) core_arithmetic_exists_lem_828.le
  have hnorm : ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (M - n w) ^ w.mult := by
    rw [FractionalIdeal.absNorm_one]
    have h : ∏ w : InfinitePlace F, Real.exp (M - n w) ^ w.mult = 1 := by
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum]
      rw [Real.exp_eq_one_iff]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, h_step_hyp_46418]
      field_simp
      ring
    rw [h]; simp
  obtain ⟨u₁, hu₁, hu⟩ := hB F 1 (fun w => Real.exp (M - n w)) one_ne_zero (fun _ => Real.exp_pos _) hnorm
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu₁
  set m : ℕ := ⌈3 * μ * Real.exp (M + 1)⌉₊
  have h_exp_hyp_46 : 3 * μ * Real.exp (M + 1) ≤ m := Nat.le_ceil _
  have hm_lt : (m : ℝ) < 3 * μ * Real.exp (M + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) h_exp_hyp_46
  have hm_pos : 0 < m := by exact_mod_cast hm0
  have h_exp_le_hyp_42 : 1 ≤ μ * Real.exp (M + 1) := by
    have : 1 ≤ Real.exp (M + 1) := Real.one_le_exp (by linarith)
    nlinarith
  have h_log_hyp_318 : Real.log 3 + Real.log μ + (M + 1) ≤ Real.log m := by
    have h := Real.log_le_log (by positivity) h_exp_hyp_46
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne', Real.log_exp] at h
  have h_log_le_hyp_1118 : Real.log m ≤ Real.log 4 + Real.log μ + (M + 1) := by
    have h4 : (m : ℝ) ≤ 4 * μ * Real.exp (M + 1) := by nlinarith
    have h := Real.log_le_log hm0 h4
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne', Real.log_exp] at h
  have h_log_le_hyp_508 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h_log_eq_hyp_6 := Real.log_two_lt_d9
  refine ⟨(algebraMap (𝓞 F) F a) / m, ?_, fun w => ?_⟩
  ·
    have ha : ∀ w : InfinitePlace F, w (algebraMap (𝓞 F) F a) ≤ m := by
      intro w
      refine (hu w).2.trans (le_trans ?_ h_exp_hyp_46)
      have : Real.exp (M - n w) ≤ Real.exp (M + 1) := Real.exp_le_exp.2 (by linarith [hn w])
      change 3 * μ * Real.exp (M - n w) ≤ _
      gcongr
    have h_eq_hyp_7622 := log_le_of_inf_place_lem_20 a hm_pos ha
    have hE : 1 + Real.log d + discrFinrankLogDef_4 F ≤ finrankLogDef_14 F := by
      unfold finrankLogDef_14
      nlinarith [mul_nonneg h_log_le_hyp_836 hD]
    exact h_eq_hyp_7622.trans (by linarith)
  ·
    have h_lt_hyp_1196 : 0 < w (algebraMap (𝓞 F) F a) :=
      lt_of_lt_of_le (by change 0 < μ * Real.exp (M - n w); positivity) (hu w).1
    have h_log_hyp_452 : Real.log μ + (M - n w) ≤ Real.log (w (algebraMap (𝓞 F) F a)) := by
      have h := Real.log_le_log (by change 0 < μ * Real.exp (M - n w); positivity) (hu w).1
      change Real.log (μ * Real.exp (M - n w)) ≤ _ at h
      rwa [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    have h_log_hyp_166 : Real.log (w (algebraMap (𝓞 F) F a)) ≤ Real.log 3 + Real.log μ + (M - n w) := by
      have h := Real.log_le_log h_lt_hyp_1196 (hu w).2
      change _ ≤ Real.log (3 * μ * Real.exp (M - n w)) at h
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hμ0.ne',
        Real.log_exp] at h
    rw [map_div₀, InfinitePlace.map_natCast, Real.log_div h_lt_hyp_1196.ne' hm0.ne']
    constructor <;> linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs612
