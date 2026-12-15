module

public import Mathlib

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

noncomputable def logPrimeDef (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0

noncomputable def IsNormLePred28 : ℕ → ℂ :=
  (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) - logPrimeDef

lemma norm_le_lem_342 (n : ℕ) :
    ‖logPrimeDef n‖ ≤ ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ := by
  unfold logPrimeDef
  split_ifs with hn
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp

lemma lseries_log_prime_eq_lem {s : ℂ} (hs : 1 < s.re) : LSeriesSummable logPrimeDef s :=
  Summable.of_norm_bounded (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
    fun n => LSeries.norm_term_le s (norm_le_lem_342 n)

lemma lseries_log_eq_of_sum_lem (s : ℂ) :
    ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-s) = LSeries logPrimeDef s := by
  rw [LSeries]
  rw [← Function.Injective.tsum_eq (g := fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective]
  · congr 1 with p
    rw [LSeries.term_of_ne_zero p.prop.ne_zero, logPrimeDef, ite_eq_left p.prop, Complex.cpow_neg,
      div_eq_mul_inv]
  · intro n hn
    refine ⟨⟨n, ?_⟩, rfl⟩
    by_contra hp
    apply hn
    rcases eq_or_ne n 0 with rfl | h0
    · exact LSeries.term_zero _ _
    · rw [LSeries.term_of_ne_zero h0, logPrimeDef, ite_eq_right hp, zero_div]

lemma log_eq_of_prime_lem_10 (p : Nat.Primes) (k : ℕ) :
    IsNormLePred28 ((p : ℕ) ^ (k + 2)) = (Real.log p : ℂ) := by
  have hnp : ¬ ((p : ℕ) ^ (k + 2)).Prime := Nat.Prime.not_prime_pow (by omega)
  simp [IsNormLePred28, logPrimeDef, hnp, ArithmeticFunction.vonMangoldt_apply_pow,
    ArithmeticFunction.vonMangoldt_apply_prime p.prop]

lemma zeta_lseries_eq_zero_of_prime_lem {n : ℕ}
    (hn : n ∉ Set.range fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 2)) :
    IsNormLePred28 n = 0 := by
  by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
  · have hnp : ¬ n.Prime := fun hp => by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hΛ
      have : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
      exact (Real.log_pos this).ne' hΛ
    simp [IsNormLePred28, logPrimeDef, hΛ, hnp]
  · obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | core_arithmetic_eq_lem_1694
    · simp [IsNormLePred28, logPrimeDef, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · exact absurd ⟨(⟨p, hp⟩, k - 2), by simp only; congr 1; omega⟩ hn

lemma lseries_prop_lem_6 {y : ℝ} (hy : 1 / 2 < y) :
    LSeriesSummable IsNormLePred28 y := by
  have hy0 : 0 < y := by linarith
  refine Summable.of_norm ?_
  set g : Nat.Primes × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 2) with hg
  have hginj : Function.Injective g := by
    rintro ⟨p, k⟩ ⟨q, j⟩ h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj (m := k + 1) (n := j + 1) p.prop q.prop h
    simp only [Prod.mk.injEq]
    exact ⟨Subtype.ext h1, by omega⟩
  refine (hginj.summable_iff fun n hn => ?_).mp ?_
  · rcases eq_or_ne n 0 with rfl | h0
    · simp
    · rw [LSeries.term_of_ne_zero h0, zeta_lseries_eq_zero_of_prime_lem hn, zero_div, norm_zero]
  set a : Nat.Primes → ℝ := fun p => ‖LSeries.term logPrimeDef ((2 * y : ℝ) : ℂ) p‖
  set r : ℝ := (2 : ℝ) ^ y
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hy0
  have ha : Summable a :=
    (lseries_log_prime_eq_lem (by simp; linarith)).norm.comp_injective Subtype.val_injective
  have hb : Summable fun k : ℕ => r⁻¹ ^ k :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
    (ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => by positivity))
  obtain ⟨p, k⟩ := x
  have hp0 : (p : ℕ) ≠ 0 := p.prop.ne_zero
  have h_ne_zero_hyp_1686 : (p : ℕ) ^ (k + 2) ≠ 0 := pow_ne_zero _ hp0
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (p : ℕ) := Real.log_nonneg (by linarith)
  set q : ℝ := ((p : ℕ) : ℝ) ^ y
  have hq : r ≤ q := Real.rpow_le_rpow (by norm_num) hp2 hy0.le
  have hr0 : 0 < r := by linarith
  simp only [Function.comp, g, a, LSeries.norm_term_eq, ite_eq_right h_ne_zero_hyp_1686, ite_eq_right hp0,
    log_eq_of_prime_lem_10, logPrimeDef, ite_eq_left p.prop, Complex.ofReal_re, Complex.norm_real,
    Real.norm_of_nonneg diff_on_diff_exists_lem_8]
  have e1 : (((p : ℕ) ^ (k + 2) : ℕ) : ℝ) ^ y = q ^ 2 * q ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_pow_comm (by positivity), ← pow_add, add_comm]
  have e2 : ((p : ℕ) : ℝ) ^ (2 * y) = q ^ 2 := by
    rw [mul_comm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast (by positivity)]
  rw [e1, e2, inv_pow, ← div_eq_mul_inv, div_div]
  have norm_le_lem_540 : 0 < q ^ 2 := by positivity
  exact div_le_div_of_nonneg_left diff_on_diff_exists_lem_8 (mul_pos norm_le_lem_540 (pow_pos hr0 k))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hq k) norm_le_lem_540.le)

theorem riemann_zeta_deriv_eq_of_analytic_abs_lem :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re} ∧
      ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
        -deriv riemannZeta w / riemannZeta w - h w := by
  have habs : LSeries.abscissaOfAbsConv IsNormLePred28 ≤ (1 / 2 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      lseries_prop_lem_6 hy
  refine ⟨LSeries IsNormLePred28, (LSeries_analyticOnNhd _).mono fun w hw => ?_, fun w hw => ?_⟩
  · exact habs.trans_lt (by exact_mod_cast hw)
  · rw [lseries_log_eq_of_sum_lem, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw,
      IsNormLePred28, LSeries_sub (ArithmeticFunction.LSeriesSummable_vonMangoldt hw)
        (lseries_log_prime_eq_lem hw)]
    ring

theorem riemann_zeta_deriv_eq_lem {w : ℂ} (hw : w ≠ 1) (h0 : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => deriv riemannZeta z / riemannZeta z) w := by
  have hζ : AnalyticAt ℂ riemannZeta w :=
    (DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
      isOpen_compl_singleton) w hw
  exact hζ.deriv.div hζ h0

theorem riemann_zeta_deriv_eventually_lem :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧
      ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w := by
  set Z : ℂ → ℂ := Function.update (fun w => (w - 1) * riemannZeta w) 1 1 with h_step_hyp_32496
  have h_step_hyp_1654 : ∀ w : ℂ, w ≠ 1 → Z =ᶠ[𝓝 w] fun u => (u - 1) * riemannZeta u := by
    intro w hw
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with u hu
    exact Function.update_of_ne hu _ _
  have hZc : ContinuousAt Z 1 := by
    rw [h_step_hyp_32496, continuousAt_update_same]
    exact riemannZeta_residue_one
  have h_step_hyp_42240 : AnalyticAt ℂ Z 1 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hZc
    filter_upwards [self_mem_nhdsWithin] with w hw
    refine ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq
      (h_step_hyp_1654 w hw)
  have val_fld_588 : Z 1 ≠ 0 := by simp [h_step_hyp_32496]
  refine ⟨fun w => -(deriv Z w / Z w), (h_step_hyp_42240.deriv.div h_step_hyp_42240 val_fld_588).neg, ?_⟩
  have hZne : ∀ᶠ w in 𝓝[≠] (1 : ℂ), Z w ≠ 0 :=
    nhdsWithin_le_nhds (hZc.eventually_ne val_fld_588)
  filter_upwards [hZne, self_mem_nhdsWithin] with w h_eq_hyp_1896 hw
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have h_step_hyp_23670 : Z w = (w - 1) * riemannZeta w := (h_step_hyp_1654 w hw).eq_of_nhds
  have h_step_hyp_11184 : riemannZeta w ≠ 0 := by
    intro h
    rw [h_step_hyp_23670, h, mul_zero] at h_eq_hyp_1896
    exact h_eq_hyp_1896 rfl
  have hd : deriv Z w = riemannZeta w + (w - 1) * deriv riemannZeta w := by
    rw [(h_step_hyp_1654 w hw).deriv_eq]
    have h1 : HasDerivAt (fun u : ℂ => u - 1) 1 w := (hasDerivAt_id w).sub_const 1
    have h2 : HasDerivAt (fun u : ℂ => (u - 1) * riemannZeta u)
        (1 * riemannZeta w + (w - 1) * deriv riemannZeta w) w :=
      h1.mul (differentiableAt_riemannZeta hw).hasDerivAt
    rw [h2.deriv]
    ring
  rw [hd, h_step_hyp_23670]
  field_simp
  ring

end AnalyticZeroFree
