import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Topology.Separation.CompletelyRegular
import Proofs.WittSubspace.WittSubspaceNs914InfPlaceNorm
import Proofs.ConvexMeasure.ConvexMeasureNs1662DiffDiffOn
import Proofs.AbelianHeights.CombinatoricsGraphNs334Sum510Part2

section

open ExplicitBounds.WittSubspaceNs914
namespace CombinatoricsGraphNs334

open MvPolynomial Height Module

theorem coeff_le_of_mvpoly_poly_lem_28 {K κ : Type} [Field K] [Fintype κ] (v : AbsoluteValue K ℝ)
    {P : MvPolynomial (Option κ) K}
    {n : ℕ} (hP : P.IsHomogeneous n) {u : K} {w : κ → K} (h : eval (fun o => o.elim u w) P = 0)
      {b l : ℝ}
    (hb : ∀ d, v (P.coeff d) ≤ b) (hl : 1 ≤ l) (core_arithmetic_eq_lem_15176 : ∀ s ⊆ P.support, ∀ (x : (Option κ →₀ ℕ) →
      K) (r : ℝ), 0 ≤ r →
      (∀ d ∈ s, v (x d) ≤ r) → v (∑ d ∈ s, x d) ≤ l * r) :
    v (P.coeff (Finsupp.single none n)) * v u ≤ l * b * ⨆ i, v (w i) := by
  classical
  set W := ⨆ i, v (w i) with hW
  have CoreArithmeticNs2152 : 0 ≤ W := Real.iSup_nonneg fun i => v.nonneg _
  have hw : ∀ i, v (w i) ≤ W := fun i => Finite.le_ciSup_of_le (f := fun i => v (w i)) i le_rfl
  have matrix_linear_eq_lem_4104 : 0 ≤ b := (v.nonneg _).trans (hb 0)
  by_cases hc : P.coeff (Finsupp.single none n) = 0
  · rw [hc, map_zero, zero_mul]
    positivity
  rcases le_or_gt (v u) W with hu | hu
  · refine (mul_le_mul (hb _) hu (v.nonneg _) matrix_linear_eq_lem_4104).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hl
  have IsArtinGaloisEqPred1428 : 0 < v u := CoreArithmeticNs2152.trans_lt hu
  rw [eval_eq', ← Finset.add_sum_erase _ _ (mem_support_iff.2 hc)] at h
  have e : ∏ o : Option κ, (o.elim u w) ^ (Finsupp.single none n : Option κ →₀ ℕ) o = u ^ n := by
    simp [Fintype.prod_option]
  have := core_arithmetic_eq_lem_15176 _ (Finset.erase_subset (Finsupp.single none n) _)
    (fun d => P.coeff d * ∏ o : Option κ, (o.elim u w) ^ d o) (b * W * v u ^ n / v u) (by
      positivity)
    fun d hd => by
      obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := Finset.mem_erase.1 hd
      have IsPolyCoeffNatDegLePred6 : d none + ∑ i, d (some i) = n := by
        by_contra coeff_ne_zero_of_val_lem
        refine mem_support_iff.1 has_deriv_eq_lem_62 (hP.coeff_eq_zero ?_)
        rwa [Finsupp.degree_eq_sum, Fintype.sum_option]
      have hk : ∑ i, d (some i) ≠ 0 := fun hk => core_arithmetic_eq_lem_3242 (Finsupp.ext fun o => by
        cases o with
        | none => simpa [hk] using IsPolyCoeffNatDegLePred6
        | some i => simpa using Finset.sum_eq_zero_iff.1 hk i (Finset.mem_univ _))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have h1 : v (∏ i, w i ^ d (some i)) ≤ v u ^ k * W := by
        rw [map_prod]
        refine (Finset.prod_le_prod₀ (g := fun i => W ^ d (some i)) (fun _ _ => v.nonneg _)
          fun i _ => ?_).trans ?_
        · rw [map_pow]
          exact pow_le_pow_left₀ (v.nonneg _) (hw i) _
        · rw [Finset.prod_pow_eq_pow_sum, hk, pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ CoreArithmeticNs2152 hu.le _) CoreArithmeticNs2152
      rw [Fintype.prod_option, map_mul, map_mul, map_pow, ← IsPolyCoeffNatDegLePred6, hk]
      refine (mul_le_mul (hb d) (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        matrix_linear_eq_lem_4104).trans_eq ?_
      simp only [Option.elim_none, Nat.succ_eq_add_one]
      field_simp
      ring
  rw [eq_neg_of_add_eq_zero_right h, v.map_neg, e, map_mul, map_pow, ← mul_div_assoc,
    le_div_iff₀ IsArtinGaloisEqPred1428] at this
  refine le_of_mul_le_mul_right ?_ (pow_pos IsArtinGaloisEqPred1428 n)
  linarith

theorem log_height_prop_of_mvpoly_poly_lem {K κ J : Type} [Field K] [NumberField K] [Fintype κ]
    [Fintype J]
    {P : J → MvPolynomial (Option κ) K} {n l b B : ℕ} (matrix_eq_zero_lem_168 : Fintype.card J ≤ B) (hP : ∀ j,
      (P j).IsHomogeneous n)
    (hn : ∀ j, (P j).coeff (Finsupp.single none n) ≠ 0) (hl : ∀ j, (P j).support.card ≤ l)
    (hb : ∀ (v : AbsoluteValue K ℝ) j d, v ((P j).coeff d) ≤ b ∧ (IsNonarchimedean v →
      v ((P j).coeff d) ≤ 1))
    {u : J → K} {w : κ → K} (h : ∀ j, eval (fun o => o.elim (u j) w) (P j) = 0) :
    logHeight u ≤ logHeight w + (l + b * B : ℕ) * finrank ℚ K := by
  classical
  rcases isEmpty_or_nonempty J with hE | ⟨⟨j₀⟩⟩
  · rw [Subsingleton.elim u 0, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  have l1 : 1 ≤ l := (Finset.card_pos.2 ⟨_, mem_support_iff.2 (hn j₀)⟩).trans_le (hl j₀)
  have key : ∀ (v : AbsoluteValue K ℝ) (j : J),
      v ((P j).coeff (Finsupp.single none n)) * v (u j) ≤ l * b * ⨆ i, v (w i) := fun v j =>
    coeff_le_of_mvpoly_poly_lem_28 v (hP j) (h j) (fun d => (hb v j d).1) (by exact_mod_cast l1)
      fun s hs x r abelianHeightsDef_526 hx => by
        refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r hx).trans ?_)
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_card hs).trans (hl j)) abelianHeightsDef_526
  have mvpoly_poly_eq_lem_1986 : 1 ≤ b := by
    have := (AbsoluteValue.trivial.pos (hn j₀)).trans_le
      (hb (AbsoluteValue.trivial (S := ℝ)) j₀ _).1
    exact_mod_cast this
  rcases eq_or_ne w 0 with rfl | hw
  · have : u = 0 := funext fun j => by
      have h1 := key AbsoluteValue.trivial j
      simp only [Pi.zero_apply, map_zero, Real.iSup_const_zero, mul_zero] at h1
      rw [← map_mul] at h1
      exact (mul_eq_zero.1 ((AbsoluteValue.nonpos_iff _).1 h1)).resolve_left (hn j)
    rw [this, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  have C0 : ∏ j, (P j).coeff (Finsupp.single none n) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => hn j
  have split : ∀ (v : AbsoluteValue K ℝ) (j : J) (c : ℝ), 1 ≤ c → (∀ i d, v ((P i).coeff d) ≤ c) →
      v (((∏ j, (P j).coeff (Finsupp.single none n)) • u) j) ≤
        c ^ (B - 1) * (v ((P j).coeff (Finsupp.single none n)) * v (u j)) := fun v j c hc H => by
    rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), map_mul,
      map_mul,
      mul_assoc, map_prod]
    refine mul_le_mul_of_nonneg_right ((Finset.prod_le_prod₀ (g := fun _ => c)
      (fun _ _ => v.nonneg _) fun i _ => H i _).trans
      ((Finset.prod_const c).trans_le (pow_le_pow_right₀ hc ?_))) (by positivity)
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    exact Nat.sub_le_sub_right matrix_eq_zero_lem_168 1
  have WittSubspaceNs1172 : 1 ≤ B := (Fintype.card_pos_iff.2 ⟨j₀⟩).trans_le matrix_eq_zero_lem_168
  have h_eq_hyp_8362 : (1 : ℝ) ≤ l := by exact_mod_cast l1
  have h_le_hyp_13800 : (1 : ℝ) ≤ b := by exact_mod_cast mvpoly_poly_eq_lem_1986
  have main := log_height_finrank_log_le_lem_18 (x := (∏ j, (P j).coeff (Finsupp.single none n)) • u) hw
    (N := (l : ℝ) * b ^ B) (one_le_mul_of_one_le_of_one_le h_eq_hyp_8362 (one_le_pow₀ h_le_hyp_13800))
    (fun v j => by
      refine (split v j b h_le_hyp_13800 fun i d => (hb v i d).1).trans
        ((mul_le_mul_of_nonneg_left (key v j) (by positivity)).trans_eq ?_)
      obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' WittSubspaceNs1172
      rw [Nat.add_sub_cancel]
      ring)
    fun v core_arithmetic_eq_lem_15176 j => by
      refine (split v j 1 le_rfl fun i d => (hb v i d).2 core_arithmetic_eq_lem_15176).trans ?_
      simpa using coeff_le_of_mvpoly_poly_lem_28 v (hP j) (h j) (fun d => (hb v j d).2 core_arithmetic_eq_lem_15176) le_rfl
        fun s _ x r abelianHeightsDef_526 hx => by
          rcases s.eq_empty_or_nonempty with rfl | hs
          · simpa using abelianHeightsDef_526
          · obtain ⟨d, hd, H⟩ := core_arithmetic_eq_lem_15176.finset_image_add_of_nonempty x hs
            simpa using H.trans (hx d hd)
  rw [logHeight_smul_eq_logHeight _ C0, Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at main
  have h1 : Real.log l ≤ l := Real.log_le_self (by positivity)
  have h2 : Real.log b ≤ b := Real.log_le_self (by positivity)
  have h3 : Real.log l + B * Real.log b ≤ (l + b * B : ℕ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  have h4 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith

end CombinatoricsGraphNs334

end

section

open ExplicitBounds.ConvexMeasureNs1662
namespace CombinatoricsGraphNs334

open Complex MvPolynomial

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {a b : MvPowerSeries σ ℂ} {F G : (σ → ℂ) → ℂ}

private theorem complex_analytic_eq_lem_904 (ξ : σ → ℂ) : sumDef_510 0 ξ = 1 := by
  simp [sumDef_510]

private theorem deg_eq_lem_40 (d e : σ →₀ ℕ) (ξ : σ → ℂ) :
    sumDef_510 (d + e) ξ = sumDef_510 d ξ * sumDef_510 e ξ := by
  simp only [sumDef_510, ← exp_add, ← mul_add, ← Finset.sum_add_distrib, Finsupp.add_apply,
    Nat.cast_add, add_mul]

theorem deg_eq_lem_96 (d : σ →₀ ℕ) (ξ : σ → ℂ) (t : ℂ) :
    sumDef_510 d (fun j => ξ j + t) = sumDef_510 d ξ * exp (Real.pi * I * t) ^ d.degree := by
  simp only [sumDef_510, ← exp_nat_mul, ← exp_add, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul,
    Finsupp.degree_eq_sum, Nat.cast_sum]
  congr 1
  ring

theorem PolynomialRingsNs2194.const (c : ℂ) : PolynomialRingsNs2194 H (MvPowerSeries.C c) fun _ => c := by
  classical
  intro ξ _
  have := hasSum_single (f := fun d : σ →₀ ℕ =>
    MvPowerSeries.coeff d (MvPowerSeries.C c) * sumDef_510 d ξ) 0
    fun d hd => by simp [MvPowerSeries.coeff_C, hd]
  simpa [complex_analytic_eq_lem_904] using this

theorem PolynomialRingsNs2194.add (ha : PolynomialRingsNs2194 H a F) (hb : PolynomialRingsNs2194 H b G) :
    PolynomialRingsNs2194 H (a + b) fun ξ => F ξ + G ξ := by
  intro ξ hξ
  simpa only [map_add, add_mul] using (ha ξ hξ).add (hb ξ hξ)

private theorem has_sum_sum_mem_lem_2 {A : Type} [AddCommMonoid A] [Finset.HasAntidiagonal A]
    {f g : A → ℂ} {s t : ℂ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * g p.2) (s * t) := by
  have h : Summable fun p : A × A => f p.1 * g p.2 :=
    summable_mul_of_summable_norm (summable_norm_iff.2 hf.summable)
      (summable_norm_iff.2 hg.summable)
  rw [← hf.tsum_eq, ← hg.tsum_eq, hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable h]
  exact (summable_sum_mul_antidiagonal_of_summable_mul h).hasSum

theorem PolynomialRingsNs2194.mul (ha : PolynomialRingsNs2194 H a F) (hb : PolynomialRingsNs2194 H b G) :
    PolynomialRingsNs2194 H (a * b) fun ξ => F ξ * G ξ := by
  classical
  intro ξ hξ
  convert has_sum_sum_mem_lem_2 (ha ξ hξ) (hb ξ hξ) using 2 with d
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, deg_eq_lem_40]
  ring

theorem PolynomialRingsNs2194.aeval {ι : Type} {a : ι → MvPowerSeries σ ℂ} {F : (σ → ℂ) → ι → ℂ}
    (h : ∀ i, PolynomialRingsNs2194 H (a i) fun ξ => F ξ i) (P : MvPolynomial ι ℂ) :
    PolynomialRingsNs2194 H (aeval a P) fun ξ => eval (F ξ) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPowerSeries.algebraMap_apply] using PolynomialRingsNs2194.const c
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (h i)

private theorem norm_le_lem_794 (d : σ →₀ ℕ) {ξ η : σ → ℂ} (h : ∀ j, (η j).im ≤ (ξ j).im) :
    ‖sumDef_510 d ξ‖ ≤ ‖sumDef_510 d η‖ := by
  simp only [sumDef_510, norm_exp, Real.exp_le_exp, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
    I_im, im_sum,
    natCast_re, natCast_im, mul_zero, zero_mul, add_zero, mul_one, sub_zero, zero_sub,
      neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _))
    Real.pi_pos.le

theorem PolynomialRingsNs2194.analytic_coeff_sum_eq_lem (ha : PolynomialRingsNs2194 H a F) (hH : IsOpen H) :
    AnalyticOnNhd ℂ F H := by
  have h1 : AnalyticOnNhd ℂ (fun ξ => ∑' d, MvPowerSeries.coeff d a * sumDef_510 d ξ) H := by
    refine analytic_sum_eq_of_diff_on_diff_lem_2 hH (fun d =>
      Differentiable.differentiableOn ?_) fun ξ hξ => ?_
    · unfold sumDef_510
      fun_prop
    · have hc : Continuous fun t : ℝ => fun j => ξ j - t * I := by fun_prop
      have hm : ∀ᶠ t : ℝ in nhds 0, (fun j => ξ j - t * I) ∈ H :=
        hc.continuousAt.eventually (hH.mem_nhds (by simpa using hξ))
      obtain ⟨t, ht, t0⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      refine ⟨_, summable_norm_iff.2 (ha _ ht).summable, ?_⟩
      have hx : ∀ᶠ x : σ → ℂ in nhds ξ, ∀ j, (ξ j).im - t < (x j).im :=
        Filter.eventually_all.2 fun j => ContinuousAt.eventually_lt continuousAt_const
          (continuous_im.comp (continuous_apply j)).continuousAt (sub_lt_self _ t0)
      filter_upwards [hx] with x hx d
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_lem_794 d fun j => by
        simpa using (hx j).le) (norm_nonneg _)
  exact h1.congr hH fun ξ hξ => (ha ξ hξ).tsum_eq

end CombinatoricsGraphNs334

end

namespace CombinatoricsGraphNs334

open Complex MvPolynomial

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {a : MvPowerSeries σ ℂ} {F : (σ → ℂ) → ℂ}

private theorem integral_eq_zero_lem_36 (n : ℤ) :
    ∫ t in (0 : ℝ)..2, exp (Real.pi * I * n * t) = if n = 0 then 2 else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : (Real.pi * I * n : ℂ) ≠ 0 := by simp [h, Real.pi_ne_zero]
    rw [integral_exp_mul_complex hc, show (Real.pi * I * n * (2 : ℝ) : ℂ) = n * (2 * Real.pi * I) by
      push_cast; ring,
      exp_int_mul_two_pi_mul_I]
    simp

private theorem has_sum_norm_sum_iff_lem (n : ℤ) (t : ℝ) : ‖exp (Real.pi * I * n * t)‖ = 1 := by
  rw [show (Real.pi * I * n * t : ℂ) = (Real.pi * n * t : ℝ) * I by
    push_cast; ring, norm_exp_ofReal_mul_I]

theorem norm_sum_le_of_has_sum_lem {ι : Type} [Countable ι] {c : ι → ℂ} {n : ι → ℕ} {h : ℝ → ℂ} {m : ℝ}
    (hs : ∀ t : ℝ, HasSum (fun i => c i * exp (Real.pi * I * t) ^ n i) (h t)) (hm : ∀ t,
      ‖h t‖ ≤ m) {k : ℕ}
    {s : Finset ι} (hk : ∀ i, i ∈ s ↔ n i = k) : ‖∑ i ∈ s, c i‖ ≤ m := by
  have hc : Summable fun i => ‖c i‖ := summable_norm_iff.2 (by simpa using (hs 0).summable)
  have h1 (t : ℝ) : ∑' i, c i * exp (Real.pi * I * ((n i : ℤ) - k : ℤ) * t) =
      h t * exp (Real.pi * I * (-k : ℤ) * t) := by
    refine HasSum.tsum_eq (((hs t).mul_right _).congr_fun fun i => ?_)
    rw [mul_assoc (c i), ← exp_nat_mul, ← exp_add]
    congr 2
    push_cast
    ring
  have h2 := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 2))
    (F := fun i (t : ℝ) => c i * exp (Real.pi * I * ((n i : ℤ) - k : ℤ) * t))
    (fun i => (Continuous.integrableOn_Ioc (by fun_prop))) (by
      simp only [norm_mul, has_sum_norm_sum_iff_lem, mul_one, MeasureTheory.integral_const, smul_eq_mul]
      exact hc.mul_left _)
  simp only [← intervalIntegral.integral_of_le (zero_le_two (α := ℝ)), h1,
    intervalIntegral.integral_const_mul,
    integral_eq_zero_lem_36, sub_eq_zero, Nat.cast_inj] at h2
  have h3 := h2.unique (hasSum_sum_of_ne_finset_zero (s := s) fun i hi => by simp [← hk, hi])
  rw [Finset.sum_congr rfl (g := fun i => c i * 2) fun i hi => by
    rw [ite_eq_left ((hk i).1 hi)], ← Finset.sum_mul] at h3
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2) (C := m)
    (f := fun t : ℝ => h t * exp (Real.pi * I * (-k : ℤ) * t)) fun t _ => by
      rw [norm_mul, has_sum_norm_sum_iff_lem, mul_one]
      exact hm t
  rw [h3, norm_mul] at h4
  norm_num at h4
  exact h4

private theorem PolynomialRingsNs2194.coeff_deg_norm_le_lem (ha : PolynomialRingsNs2194 H a F) {ξ : σ → ℂ} {m : ℝ}
    (hm : ∀ t : ℝ, (fun j => ξ j + t) ∈ H ∧ ‖F fun j => ξ j + t‖ ≤ m) (k : ℕ) :
    ‖∑ d ∈ (Finsupp.finite_of_degree_eq k).toFinset,
      MvPowerSeries.coeff d a * sumDef_510 d ξ‖ ≤ m :=
  norm_sum_le_of_has_sum_lem (n := fun d : σ →₀ ℕ => d.degree) (k := k)
    (fun t => by simpa only [deg_eq_lem_96, mul_assoc] using ha _ (hm t).1) (fun t =>
      (hm t).2) (by simp)

private theorem polynomial_rings_eq_lem_4910 (d : σ →₀ ℕ) (ξ : σ → ℂ) :
    sumDef_510 d ξ = d.prod fun j e => exp (Real.pi * I * ξ j) ^ e := by
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, sumDef_510, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← exp_nat_mul, mul_left_comm]

theorem PolynomialRingsNs2194.polynomial_rings_eq_zero_lem_8 (ha : PolynomialRingsNs2194 H a fun _ => 0) (hH : IsOpen H) (coeff_ne_zero_of_val_lem : H.Nonempty)
    (hs : ∀ ξ ∈ H, ∀ t : ℝ, (fun j => ξ j + t) ∈ H) : a = 0 := by
  classical
  obtain ⟨ξ, hξ⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hH ξ hξ
  ext e
  have h : ∑ d ∈ (Finsupp.finite_of_degree_eq e.degree).toFinset,
    monomial d (MvPowerSeries.coeff d a) =
      (0 : MvPolynomial σ ℂ) := by
    refine funext_set (fun j => (fun t : ℝ => exp (Real.pi * I * (ξ j + t * I))) '' Set.Ioo 0 r)
      (fun j => ?_)
      fun x hx => ?_
    · refine (Set.Ioo_infinite hr).image fun t _ u _ htu => ?_
      simpa [norm_exp, Real.pi_ne_zero] using congrArg norm htu
    · choose t ht hx using fun j => hx j (Set.mem_univ j)
      have hm : (fun j => ξ j + t j * I) ∈ H := hb ((dist_pi_lt_iff hr).2 fun j => by
        simpa [abs_of_pos (ht j).1] using (ht j).2)
      have h0 := ha.coeff_deg_norm_le_lem (m := 0) (fun u => ⟨hs _ hm u, norm_zero.le⟩) e.degree
      rw [map_zero, map_sum, ← norm_le_zero_iff]
      simpa only [eval_monomial, polynomial_rings_eq_lem_4910, ← funext hx] using h0
  simpa [coeff_sum, coeff_monomial] using congrArg (fun P : MvPolynomial σ ℂ => P.coeff e) h

theorem PolynomialRingsNs2194.exp_norm_le_of_coeff_deg_lem (ha : PolynomialRingsNs2194 H a F) {k : ℕ}
    (hk : ∀ d : σ →₀ ℕ, d.degree < k → MvPowerSeries.coeff d a = 0) {ξ : σ →
      ℂ} (hξ : ξ ∈ H) {ε m : ℝ} (hε : 0 < ε)
    (hm : ∀ t : ℂ, t.im = -ε → (fun j => ξ j + t) ∈ H ∧ ‖F fun j => ξ j + t‖ ≤ m) :
    ‖F ξ‖ ≤ m * Real.exp (-(Real.pi * ε)) ^ k / (1 - Real.exp (-(Real.pi * ε))) := by
  have h1 (n : ℕ) : ∑' d :
    (fun d : σ →₀ ℕ => d.degree) ⁻¹' {n}, MvPowerSeries.coeff d.1 a * sumDef_510 d.1 ξ =
      ∑ d ∈ (Finsupp.finite_of_degree_eq n).toFinset,
        MvPowerSeries.coeff d a * sumDef_510 d ξ := by
    rw [← Finset.tsum_subtype', Set.Finite.coe_toFinset]
    rfl
  have h2 := (ha ξ hξ).tsum_fiberwise fun d : σ →₀ ℕ => d.degree
  simp only [h1] at h2
  have h3 (n : ℕ) :
    ‖∑ d ∈ (Finsupp.finite_of_degree_eq n).toFinset, MvPowerSeries.coeff d a * sumDef_510 d ξ‖ ≤
      m * Real.exp (-(Real.pi * ε)) ^ n := by
    have h4 := ha.coeff_deg_norm_le_lem (ξ := fun j => ξ j + -(ε * I)) (m := m)
      (fun t => by simpa only [add_assoc] using hm (-(ε * I) + t) (by simp)) n
    have h5 (d : σ →₀ ℕ) (hd : d ∈ (Finsupp.finite_of_degree_eq n).toFinset) :
        MvPowerSeries.coeff d a * sumDef_510 d ξ = MvPowerSeries.coeff d a *
          sumDef_510 d (fun j => ξ j + -(ε * I)) * exp (Real.pi * I * (ε * I)) ^ n := by
      rw [mul_assoc, ← show d.degree = n by simpa using hd, ← deg_eq_lem_96]
      simp
    rw [Finset.sum_congr rfl h5, ← Finset.sum_mul, norm_mul, norm_pow, norm_exp]
    simpa using mul_le_mul_of_nonneg_right h4 (pow_nonneg (Real.exp_pos (-(Real.pi * ε))).le n)
  have core_arithmetic_eq_lem_23628 := (hasSum_nat_add_iff' k).2 h2
  rw [Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun d hd => by
    rw [hk d (by simpa [show d.degree = n by simpa using hd] using hn), zero_mul], sub_zero] at core_arithmetic_eq_lem_23628
  refine core_arithmetic_eq_lem_23628.norm_le_of_bounded ((hasSum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos hε)))).mul_left _) fun n =>
      (h3 _).trans_eq ?_
  ring

end CombinatoricsGraphNs334

section

namespace CombinatoricsGraphNs334

open Complex MvPolynomial

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_688 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (c : ℂ) (p : ι → ℂ) : eval (c • p) P = c ^ k * eval p P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : d.degree = k := by_contra fun n => mem_support_iff.1 hd (hP.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, e]
  ring

private theorem mvpoly_poly_tot_deg_le_lem_186 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k)
    (p : ι → ℂ) : ‖eval p P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * ‖p‖ ^ k := by
  rw [eval_eq', Finset.sum_mul]
  refine norm_sum_le_of_le _ fun d hd => ?_
  have e : d.degree = k := by_contra fun n => mem_support_iff.1 hd (hP.coeff_eq_zero n)
  rw [norm_mul, norm_prod, ← e, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  gcongr
  exact norm_le_pi_norm p i

private theorem exp_le_lem_314 {B k : ℕ} (hB : 0 < B) (hk : k ≠ 0) :
    (B : ℝ) ^ k * Real.exp (-(Real.pi * (1 / B))) ^ (B ^ 2 * k + 1) /
      (1 - Real.exp (-(Real.pi * (1 / B)))) ≤
      1 / 2 := by
  have mvpoly_poly_eq_lem_1986 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have matrix_linear_eq_lem_4104 : (0 : ℝ) < B := by linarith
  have pi := Real.pi_gt_three
  set q := Real.exp (-(Real.pi * (1 / B))) with hq
  have q0 : 0 < q := Real.exp_pos _
  have h₁ : q * (Real.pi * (1 / B) + 1) ≤ 1 := by
    calc _ ≤ q * Real.exp (Real.pi * (1 / B)) := by gcongr; exact Real.add_one_le_exp _
      _ = 1 := by rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h₂ : q * Real.pi ≤ B * (1 - q) := by
    have : q * Real.pi = B * (q * (Real.pi * (1 / B))) := by field_simp
    rw [this]
    gcongr
    linarith
  have witt_subspace_eq_lem_336 : 0 < 1 - q := pos_of_mul_pos_left (a := 1 - q) (b := B) (by nlinarith) matrix_linear_eq_lem_4104.le
  have h₃ : B * q ^ (B ^ 2) ≤ 1 / B := by
    have e : q ^ (B ^ 2) = Real.exp (-(Real.pi * B)) := by
      rw [hq, ← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have l : (B : ℝ) ≤ Real.exp B := by linarith [Real.add_one_le_exp (B : ℝ)]
    have l₂ : (B : ℝ) * B ≤ Real.exp (Real.pi * B) := by
      calc _ ≤ Real.exp B * Real.exp B := by gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    rw [e, Real.exp_neg, le_div_iff₀ matrix_linear_eq_lem_4104, mul_right_comm, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact l₂
  have h₄ : (B * q ^ (B ^ 2)) ^ k ≤ 1 / B :=
    (pow_le_of_le_one (by positivity) (h₃.trans ((div_le_one matrix_linear_eq_lem_4104).2 mvpoly_poly_eq_lem_1986)) hk).trans h₃
  rw [div_le_iff₀ witt_subspace_eq_lem_336, pow_succ, pow_mul, ← mul_assoc, ← mul_pow]
  calc _ ≤ 1 / B * q := by gcongr
    _ ≤ _ := by
      rw [one_div_mul_eq_div, div_le_iff₀ matrix_linear_eq_lem_4104]
      nlinarith

namespace System

variable {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)

noncomputable def core_arithmetic_eq_lem_24118 (s : S) (i : ι) : MvPowerSeries σ ℂ := (X.combinatorics_graph_exists_lem_66 s i).choose

theorem coeff_deg_eq_lem_10 (s : S) (i : ι) :
    PolynomialRingsNs2194 X.domain (X.core_arithmetic_eq_lem_24118 s i) fun ξ => X.value s ξ i :=
  (X.combinatorics_graph_exists_lem_66 s i).choose_spec.1

theorem coeff_deg_prop_lem (s : S) (i : ι) (d : σ →₀ ℕ) :
    CombinatoricsGraphNs712 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d (X.core_arithmetic_eq_lem_24118 s i)) :=
  (X.combinatorics_graph_exists_lem_66 s i).choose_spec.2 d

private theorem mvpoly_poly_coeff_ne_zero_lem_16 (s : S) {ξ : σ → ℂ} (h : ξ ∈ X.domain) : X.value s ξ ∈ X.cone_2 :=
  ⟨s, ξ, h, 1, one_ne_zero, (one_smul _ _).symm⟩

private theorem norm_le_of_mvpoly_poly_lem_20 {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (hk : k ≠ 0)
    (h : ∀ s (d : σ →₀ ℕ), d.degree ≤ B ^ 2 * k → MvPowerSeries.coeff d (aeval (X.core_arithmetic_eq_lem_24118 s) P) = 0)
      {m : ℝ}
    (m0 : 0 ≤ m) (hm : ∀ p ∈ X.cone_2, ‖eval p P‖ ≤ m * ‖p‖ ^ k) :
    ∀ p ∈ X.cone_2, ‖eval p P‖ ≤ m * (1 / 2) * ‖p‖ ^ k := by
  rintro _ ⟨s, ξ, hξ, c, -, rfl⟩
  obtain ⟨s', η, hη, c', -, e⟩ := X.reduce s ξ hξ
  have matrix_linear_eq_lem_4104 : (0 : ℝ) < B := by exact_mod_cast X.pos
  have key := (PolynomialRingsNs2194.aeval (X.coeff_deg_eq_lem_10 s') P).exp_norm_le_of_coeff_deg_lem (k := B ^ 2 * k + 1)
    (fun d hd => h s' d (Nat.lt_succ_iff.1 hd)) (X.val_fld_4358 hη) (ε := 1 / B)
    (m := m * (B * ‖X.value s' η‖) ^ k) (by positivity) fun t ht => by
      obtain ⟨l₁, l₂⟩ := X.lower η hη t (by rw [ht, neg_div])
      refine ⟨l₁, (hm _ (X.mvpoly_poly_coeff_ne_zero_lem_16 s' l₁)).trans ?_⟩
      gcongr
      exact l₂ s'
  have wittSubspaceDef_534 := exp_le_lem_314 X.pos hk
  have fin : ‖eval (X.value s' η) P‖ ≤ m * (1 / 2) * ‖X.value s' η‖ ^ k := by
    refine key.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left wittSubspaceDef_534 m0)
      (by positivity)))
    ring
  rw [e, smul_smul, polynomial_rings_eq_of_mvpoly_poly_lem_688 hP, norm_mul, norm_pow, norm_smul, mul_pow,
    mul_left_comm]
  gcongr

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_94 {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (h : ∀ s (d : σ →₀ ℕ), d.degree ≤ B ^ 2 * k →
      MvPowerSeries.coeff d (aeval (X.core_arithmetic_eq_lem_24118 s) P) = 0) :
    ∀ p ∈ X.cone_2, eval p P = 0 := by
  by_cases hk : k = 0
  · rintro _ ⟨s, -⟩
    rw [hk, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
    have := h s 0 (by simp)
    rw [hP, aeval_C] at this
    rw [hP, eval_C]
    simpa [MvPowerSeries.algebraMap_apply] using this
  have all (n : ℕ) :
    ∀ p ∈ X.cone_2, ‖eval p P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * (1 / 2) ^ n * ‖p‖ ^ k := by
    induction n with
    | zero => simpa using fun p _ => mvpoly_poly_tot_deg_le_lem_186 hP p
    | succ n ih =>
      simpa only [pow_succ, mul_assoc] using X.norm_le_of_mvpoly_poly_lem_20 hP hk h (by positivity) ih
  intro p hp
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by
    norm_num)).const_mul
    (∑ d ∈ P.support, ‖P.coeff d‖)).mul_const (‖p‖ ^ k)
  simpa using ge_of_tendsto' lim fun n => all n p hp

theorem mvpoly_poly_iff_lem_6 (coeff_ne_zero_of_val_lem : X.cone_2.Nonempty) {P : MvPolynomial ι ℂ} (h : ∀ p ∈ X.cone_2,
    eval p P = 0) (s : S) :
    aeval (X.core_arithmetic_eq_lem_24118 s) P = 0 := by
  obtain ⟨-, -, ξ, hξ, -⟩ := coeff_ne_zero_of_val_lem
  refine PolynomialRingsNs2194.polynomial_rings_eq_zero_lem_8 (fun η hη => ?_) X.isOpen ⟨ξ, hξ⟩ fun η hη t => X.abelian_heights_mem_lem_42 η hη t (by
    simp)
  simpa only [h _ (X.mvpoly_poly_coeff_ne_zero_lem_16 s hη)] using PolynomialRingsNs2194.aeval (X.coeff_deg_eq_lem_10 s) P η hη

end System

end CombinatoricsGraphNs334

end
