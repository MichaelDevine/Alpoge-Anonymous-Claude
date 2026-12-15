import Mathlib
import Proofs.ArtinGalois.WInt

set_option autoImplicit false

noncomputable section

namespace PureShimura.W

open MvPolynomial MeasureTheory
open scoped Nat

def IsLogAbsLePred4 : ℝ := Real.log 12 + 1

theorem abs_le_lem_382 (s t : ℝ) (hst : s ≤ t) :
    volume {z : ℂ | s < z.re ∧ z.re ≤ t ∧ -1 ≤ z.im ∧ z.im ≤ 1} = ENNReal.ofReal (2 * (t - s)) := by
  have h : {z : ℂ | s < z.re ∧ z.re ≤ t ∧ -1 ≤ z.im ∧ z.im ≤ 1} =
      Complex.measurableEquivRealProd ⁻¹' (Set.Ioc s t ×ˢ Set.Icc (-1) 1) := by
    ext z
    simp [Complex.measurableEquivRealProd_apply, and_assoc]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem norm_abs_le_lem_20 (E : Set ℂ) (h_step_hyp_53932 : E ⊆ Metric.closedBall 0 1) (h_step_hyp_61088 : 2 ≤ volume E) (N : ℕ) :
    ∃ a : ℕ → ℂ, (∀ k ≤ N, a k ∈ E) ∧
      ∀ k ≤ N, ∀ l ≤ N, |(k : ℝ) - l| * (1 / (2 * N + 1)) ≤ ‖a k - a l‖ := by
  have hnorm : ∀ z ∈ E, ‖z‖ ≤ 1 := fun z hz => by simpa using h_step_hyp_53932 hz
  have hball : volume (Metric.closedBall (0 : ℂ) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hfin : ∀ s : ℝ, volume (E ∩ {z : ℂ | z.re ≤ s}) ≠ ⊤ := fun s =>
    ne_top_of_le_ne_top hball (measure_mono (Set.inter_subset_left.trans h_step_hyp_53932))
  set F : ℝ → ℝ := fun s => (volume (E ∩ {z : ℂ | z.re ≤ s})).toReal with hF
  have hmono : Monotone F := by
    intro s t hst
    exact ENNReal.toReal_mono (hfin t)
      (measure_mono (Set.inter_subset_inter_right _ fun z (hz : z.re ≤ s) => hz.trans hst))
  have hlip : ∀ s t, s ≤ t → F t ≤ F s + 2 * (t - s) := by
    intro s t hst
    have sub : E ∩ {z : ℂ | z.re ≤ t} ⊆
        (E ∩ {z : ℂ | z.re ≤ s}) ∪ {z : ℂ | s < z.re ∧ z.re ≤ t ∧ -1 ≤ z.im ∧ z.im ≤ 1} := by
      rintro z ⟨h_abs_hyp_52, hzt⟩
      have h_le_hyp_9554 : z.re ≤ t := hzt
      by_cases hzs : z.re ≤ s
      · exact Or.inl ⟨h_abs_hyp_52, hzs⟩
      · have core_arithmetic_eq_of_has_deriv_lem := (Complex.abs_im_le_norm z).trans (hnorm z h_abs_hyp_52)
        exact Or.inr ⟨not_le.1 hzs, h_le_hyp_9554, (abs_le.1 core_arithmetic_eq_of_has_deriv_lem).1, (abs_le.1 core_arithmetic_eq_of_has_deriv_lem).2⟩
    have h1 := (measure_mono (μ := volume) sub).trans (measure_union_le _ _)
    rw [abs_le_lem_382 s t hst] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin s, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (hfin s) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h2
    exact h2
  have hcont : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun s t => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s t with h | h
    · have e1 : |F s - F t| = F t - F s := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hmono h])
      have e2 : |s - t| = t - s := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [e1, e2]; push_cast; linarith [hlip s t h]
    · have e1 : |F s - F t| = F s - F t := abs_of_nonneg (by linarith [hmono h])
      have e2 : |s - t| = s - t := abs_of_nonneg (by linarith)
      rw [e1, e2]; push_cast; linarith [hlip t s h]
  have hF0 : F (-2) = 0 := by
    have h0 : E ∩ {z : ℂ | z.re ≤ -2} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz core_arithmetic_eq_of_has_deriv_lem_2
      have := (Complex.abs_re_le_norm z).trans (hnorm z hz)
      linarith [(abs_le.1 this).1]
    show (volume (E ∩ {z : ℂ | z.re ≤ -2})).toReal = 0
    rw [h0, measure_empty, ENNReal.toReal_zero]
  have val_fld_2760 : 2 ≤ F 2 := by
    have h2 : E ∩ {z : ℂ | z.re ≤ 2} = E := Set.inter_eq_left.2 fun z hz => by
      have := (Complex.re_le_norm z).trans (hnorm z hz)
      show z.re ≤ 2
      linarith
    show 2 ≤ (volume (E ∩ {z : ℂ | z.re ≤ 2})).toReal
    rw [h2]
    have hEfin : volume E ≠ ⊤ := ne_top_of_le_ne_top hball (measure_mono h_step_hyp_53932)
    have := ENNReal.toReal_mono hEfin h_step_hyp_61088
    simpa using this
  have coreArithmeticDef_2740 : ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ F 2 → ∃ z ∈ E, α ≤ F z.re ∧ F z.re ≤ β := by
    intro α β hα hαβ hβ
    have h_card_eq_hyp_50 : ContinuousOn F (Set.Icc (-2) 2) := hcont.continuousOn
    obtain ⟨polynomialRingsDef_692, -, hsa⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2) h_card_eq_hyp_50
      ⟨by rw [hF0]; exact hα, hαβ.le.trans hβ⟩
    obtain ⟨artin_galois_le_lem_2234, -, finrank_le_lem_260⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2) h_card_eq_hyp_50
      ⟨by rw [hF0]; exact hα.trans hαβ.le, hβ⟩
    have hex : ∃ z ∈ E, polynomialRingsDef_692 < z.re ∧ z.re ≤ artin_galois_le_lem_2234 := by
      by_contra H
      push Not at H
      have hsub : E ∩ {z : ℂ | z.re ≤ artin_galois_le_lem_2234} ⊆ E ∩ {z : ℂ | z.re ≤ polynomialRingsDef_692} := by
        rintro z ⟨hz, hzb⟩
        have h_mem_hyp_976 : z.re ≤ artin_galois_le_lem_2234 := hzb
        refine ⟨hz, ?_⟩
        show z.re ≤ polynomialRingsDef_692
        by_contra h'
        exact absurd h_mem_hyp_976 (not_le.2 (H z hz (not_le.1 h')))
      have hle : F artin_galois_le_lem_2234 ≤ F polynomialRingsDef_692 := ENNReal.toReal_mono (hfin polynomialRingsDef_692) (measure_mono hsub)
      linarith
    obtain ⟨z, hz, h1, h2⟩ := hex
    refine ⟨z, hz, ?_, ?_⟩
    · rw [← hsa]; exact hmono h1.le
    · rw [← finrank_le_lem_260]; exact hmono h2
  set δ : ℝ := 1 / (2 * N + 1) with hδ
  have hpos : 0 < δ := by positivity
  have h_step_hyp_2592 : ∀ k, k ≤ N → ∃ z ∈ E, 2 * k * (2 * δ) ≤ F z.re ∧ F z.re ≤ (2 * k + 1) * (2 * δ) := by
    intro k hk
    refine coreArithmeticDef_2740 _ _ (by positivity) (by nlinarith) ?_
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
    have h_step_hyp_18246 : (2 * (N : ℝ) + 1) * (2 * δ) = 2 := by
      rw [hδ]; field_simp
    calc (2 * (k : ℝ) + 1) * (2 * δ) ≤ (2 * N + 1) * (2 * δ) := by gcongr
      _ = 2 := h_step_hyp_18246
      _ ≤ F 2 := val_fld_2760
  choose! a h_mem_hyp_4078 hlo hhi using h_step_hyp_2592
  refine ⟨a, h_mem_hyp_4078, ?_⟩
  have key : ∀ k l, k ≤ N → l ≤ N → k < l → ((l : ℝ) - k) * δ ≤ ‖a l - a k‖ := by
    intro k l hk hl artin_galois_exists_lem_838
    have h_le_hyp_2592 : (k : ℝ) + 1 ≤ l := by exact_mod_cast artin_galois_exists_lem_838
    have hm := mul_nonneg (sub_nonneg.2 h_le_hyp_2592) hpos.le
    have hdiff : ((l : ℝ) - k) * (2 * δ) ≤ F (a l).re - F (a k).re := by
      nlinarith [hlo l hl, hhi k hk]
    have core_arithmetic_eq_of_has_deriv_lem_2 : (a k).re < (a l).re := by
      by_contra H
      push Not at H
      have := hmono H
      nlinarith
    have h3 := hlip _ _ core_arithmetic_eq_of_has_deriv_lem_2.le
    have hn : (a l).re - (a k).re ≤ ‖a l - a k‖ := by
      rw [← Complex.sub_re]; exact Complex.re_le_norm _
    nlinarith
  intro k hk l hl
  rcases lt_trichotomy k l with artin_galois_exists_lem_838 | rfl | artin_galois_exists_lem_838
  · have h1 := key k l hk hl artin_galois_exists_lem_838
    have h_le_hyp_2592 : (k : ℝ) ≤ l := by exact_mod_cast artin_galois_exists_lem_838.le
    rw [abs_sub_comm, abs_of_nonneg (by linarith), norm_sub_rev]
    exact h1
  · simp
  · have h1 := key l k hl hk artin_galois_exists_lem_838
    have h_le_hyp_2592 : (l : ℝ) ≤ k := by exact_mod_cast artin_galois_exists_lem_838.le
    rw [abs_of_nonneg (by linarith)]
    exact h1

theorem abs_prod_mem_lem_4 (n : ℕ) : ∏ j ∈ Finset.range n, |(n : ℝ) - j| = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ, Nat.cast_mul]
    have h : ∀ j ∈ Finset.range n, |((n + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)| = |(n : ℝ) - j| := by
      intro j _
      congr 1
      push_cast
      ring
    rw [Finset.prod_congr rfl h, ih, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    ring

theorem abs_prod_le_lem_10 (N : ℕ) : ∀ i ≤ N,
    ∏ j ∈ (Finset.range (N + 1)).erase i, |(i : ℝ) - j| = (i ! : ℝ) * ((N - i) ! : ℝ) := by
  induction N with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp
  | succ N ih =>
    intro i hi
    rcases Nat.lt_or_ge i (N + 1) with h | h
    · have convexMeasureDef_912 : i ≤ N := by omega
      rw [Finset.range_add_one,   Finset.erase_insert_of_ne (by omega : N + 1 ≠ i),
        Finset.prod_insert (by    simp), ih i convexMeasureDef_912]
      rw [show N + 1 - i = (N     - i) + 1 by omega, Nat.factorial_succ]
      have hi' : (i : ℝ) ≤ N :=   by exact_mod_cast convexMeasureDef_912
      rw [abs_of_nonpos (by push_cast; linarith)]
      push_cast [Nat.cast_sub     convexMeasureDef_912]
      ring
    · obtain rfl : i = N + 1 := by omega
      rw [Finset.range_add_one, Finset.erase_insert (by simp), abs_prod_mem_lem_4]
      simp

theorem sum_mem_lem_1698 (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (1 : ℝ) / ((i ! : ℝ) * ((N - i) ! : ℝ)) = 2 ^ N / (N ! : ℝ) := by
  have h : ∀ i ∈ Finset.range (N + 1),
      (1 : ℝ) / ((i ! : ℝ) * ((N - i) ! : ℝ)) = (N.choose i : ℝ) / (N ! : ℝ) := by
    intro i hi
    have convexMeasureDef_912 : i ≤ N := by simp at hi; omega
    rw [Nat.cast_choose (K := ℝ) convexMeasureDef_912]
    have h1 : (i ! : ℝ) ≠ 0 := by positivity
    have h2 : ((N - i) ! : ℝ) ≠ 0 := by positivity
    have h3 : (N ! : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

theorem norm_le_of_poly_nat_deg_lem_2 (N : ℕ) (q : Polynomial ℂ) (a : ℕ → ℂ) (δ C : ℝ) (x : ℂ) (hδ : 0 < δ)
    (hq : q.natDegree ≤ N) (ha : ∀ k ≤ N, ∀ l ≤ N, |(k : ℝ) - l| * δ ≤ ‖a k - a l‖)
    (hC : ∀ k ≤ N, ‖q.eval (a k)‖ ≤ C) (hx : ∀ l ≤ N, ‖x - a l‖ ≤ 2) :
    ‖q.eval x‖ ≤ C * ((2 / δ) ^ N * (2 ^ N / (N ! : ℝ))) := by
  classical
  have hmem : ∀ k, k ∈ Finset.range (N + 1) ↔ k ≤ N := fun k => by simp
  have hinj : Set.InjOn a (Finset.range (N + 1) : Set ℕ) := by
    intro k hk l hl artin_galois_exists_lem_838
    by_contra coeff_ne_zero_of_val_lem
    have h1 := ha k ((hmem k).1 hk) l ((hmem l).1 hl)
    rw [artin_galois_exists_lem_838, sub_self, norm_zero] at h1
    have h2 : (0 : ℝ) < |(k : ℝ) - l| * δ :=
      mul_pos (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast coeff_ne_zero_of_val_lem))) hδ
    linarith
  have IsPolyCoeffNatDegLePred6 : q.degree < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]
    exact (Polynomial.degree_le_of_natDegree_le hq).trans_lt (by exact_mod_cast Nat.lt_succ_self N)
  have hq' := Lagrange.eq_interpolate hinj IsPolyCoeffNatDegLePred6
  have hbasis : ∀ i, (Lagrange.basis (Finset.range (N + 1)) a i).eval x =
      ∏ j ∈ (Finset.range (N + 1)).erase i, ((a i - a j)⁻¹ * (x - a j)) := by
    intro i
    rw [Lagrange.basis, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Lagrange.basisDivisor]
  have heval : q.eval x = ∑ i ∈ Finset.range (N + 1),
      q.eval (a i) * ∏ j ∈ (Finset.range (N + 1)).erase i, ((a i - a j)⁻¹ * (x - a j)) := by
    conv_lhs => rw [hq']
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hbasis]
  have val_fld_5594 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (N + 1),
      ‖q.eval (a i) * ∏ j ∈ (Finset.range (N + 1)).erase i, ((a i - a j)⁻¹ * (x - a j))‖ ≤
        C * ∏ j ∈ (Finset.range (N + 1)).erase i, (2 / δ / |(i : ℝ) - j|) := by
    intro i hi
    have convexMeasureDef_912 := (hmem i).1 hi
    rw [norm_mul, norm_prod]
    refine mul_le_mul (hC i convexMeasureDef_912) (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j hj => ?_)
      (Finset.prod_nonneg fun j _ => norm_nonneg _) val_fld_5594
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have h_le_hyp_8252 := (hmem j).1 (Finset.mem_of_mem_erase hj)
    have hpos : 0 < |(i : ℝ) - j| * δ :=
      mul_pos (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hji.symm))) hδ
    have hsep := ha i convexMeasureDef_912 j h_le_hyp_8252
    rw [norm_mul, norm_inv, ← div_eq_inv_mul, div_div, mul_comm δ]
    gcongr
    exact hx j h_le_hyp_8252
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ i ∈ Finset.range (N + 1),
      ∏ j ∈ (Finset.range (N + 1)).erase i, (2 / δ / |(i : ℝ) - j|) =
        (2 / δ) ^ N * (1 / ((i ! : ℝ) * ((N - i) ! : ℝ))) := by
    intro i hi
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_range,
      abs_prod_le_lem_10 N i ((hmem i).1 hi), Nat.add_sub_cancel]
    ring
  calc ‖q.eval x‖ ≤ ∑ i ∈ Finset.range (N + 1),
        ‖q.eval (a i) * ∏ j ∈ (Finset.range (N + 1)).erase i, ((a i - a j)⁻¹ * (x - a j))‖ := by
        rw [heval]; exact norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (N + 1), C * ∏ j ∈ (Finset.range (N + 1)).erase i, (2 / δ / |(i : ℝ) - j|) :=
        Finset.sum_le_sum h_abs_hyp_36
    _ = ∑ i ∈ Finset.range (N + 1), C * (2 / δ) ^ N * (1 / ((i ! : ℝ) * ((N - i) ! : ℝ))) :=
        Finset.sum_congr rfl fun i hi => by rw [mvpoly_poly_tot_deg_le_lem_206 i hi]; ring
    _ = C * ((2 / δ) ^ N * (2 ^ N / (N ! : ℝ))) := by
        rw [← Finset.mul_sum, sum_mem_lem_1698]; ring

theorem exp_le_lem_224 (N : ℕ) :
    (2 * (2 * (N : ℝ) + 1)) ^ N * (2 ^ N / (N ! : ℝ)) ≤ Real.exp (IsLogAbsLePred4 * N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have log_le_fld_16 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [mul_div_assoc', ← mul_pow]
    have he : Real.exp (IsLogAbsLePred4 *     N) = 12 ^ N * Real.exp N := by
      rw [show IsLogAbsLePred4 * N = N *      Real.log 12 + N by simp only [IsLogAbsLePred4]; ring, Real.exp_add,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [he]
    calc (2 * (2 * (N : ℝ) + 1) *     2) ^ N / (N ! : ℝ) ≤ (12 * N) ^ N / (N ! : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ (by  positivity) (by linarith) N
      _ = 12 ^ N * ((N : ℝ) ^ N /     (N ! : ℝ)) := by rw [mul_pow, mul_div_assoc]
      _ ≤ 12 ^ N * Real.exp N := by
          gcongr; exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N

theorem exp_norm_le_of_poly_nat_deg_lem_2 (q : Polynomial ℂ) (E : Set ℂ) (C : ℝ) (N : ℕ) (hq : q.natDegree ≤ N)
    (h_step_hyp_53932 : E ⊆ Metric.closedBall 0 1) (h_step_hyp_61088 : 2 ≤ volume E) (hC : ∀ z ∈ E, ‖q.eval z‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖q.eval z‖ ≤ Real.exp (IsLogAbsLePred4 * N) * C := by
  obtain ⟨a, h_mem_hyp_4078, hsep⟩ := norm_abs_le_lem_20 E h_step_hyp_53932 h_step_hyp_61088 N
  have hnorm : ∀ w ∈ E, ‖w‖ ≤ 1 := fun w hw => by simpa using h_step_hyp_53932 hw
  have hC' : ∀ k ≤ N, ‖q.eval (a k)‖ ≤ C := fun k hk => hC _ (h_mem_hyp_4078 k hk)
  have hx : ∀ l ≤ N, ‖z - a l‖ ≤ 2 := fun l hl =>
    (norm_sub_le _ _).trans (by linarith [hnorm _ (h_mem_hyp_4078 l hl)])
  have hδ : (0 : ℝ) < 1 / (2 * N + 1) := by positivity
  have hL := norm_le_of_poly_nat_deg_lem_2 N q a _ C z hδ hq hsep hC' hx
  have val_fld_5594 : 0 ≤ C := (norm_nonneg _).trans (hC' 0 (Nat.zero_le _))
  have h_step_hyp_41138 : 2 / (1 / (2 * (N : ℝ) + 1)) = 2 * (2 * N + 1) := by field_simp
  rw [h_step_hyp_41138] at hL
  calc ‖q.eval z‖ ≤ C * ((2 * (2 * (N : ℝ) + 1)) ^ N * (2 ^ N / (N ! : ℝ))) := hL
    _ ≤ C * Real.exp (IsLogAbsLePred4 * N) := mul_le_mul_of_nonneg_left (exp_le_lem_224 N) val_fld_5594
    _ = Real.exp (IsLogAbsLePred4 * N) * C := mul_comm _ _

theorem exp_norm_le_of_poly_nat_deg_lem (q : Polynomial ℂ) (T : Set ℂ) (C : ℝ) (N : ℕ) (hq : q.natDegree ≤ N)
    (hT : volume T ≤ 1) (hC : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ T → ‖q.eval z‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖q.eval z‖ ≤ Real.exp (IsLogAbsLePred4 * N) * C := by
  have h_step_hyp_53932 : Metric.closedBall (0 : ℂ) 1 \ toMeasurable volume T ⊆ Metric.closedBall 0 1 :=
    Set.sdiff_subset
  have h_step_hyp_61088 : 2 ≤ volume (Metric.closedBall (0 : ℂ) 1 \ toMeasurable volume T) := by
    have h1 : volume (Metric.closedBall (0 : ℂ) 1) - volume (toMeasurable volume T) ≤
        volume (Metric.closedBall (0 : ℂ) 1 \ toMeasurable volume T) := le_measure_sdiff
    have h2 : volume (toMeasurable volume T) = volume T := measure_toMeasurable T
    have h3 : (3 : ENNReal) ≤ volume (Metric.closedBall (0 : ℂ) 1) := by
      rw [Complex.volume_closedBall]
      have h_eq_hyp_9622 : (3 : NNReal) ≤ NNReal.pi := by
        rw [← NNReal.coe_le_coe, NNReal.coe_real_pi]
        have := Real.pi_gt_three
        push_cast
        linarith
      simpa using (ENNReal.coe_le_coe.2 h_eq_hyp_9622)
    have coeff_ne_zero_of_val_lem : volume (toMeasurable volume T) ≠ ⊤ := by
      rw [h2]; exact (hT.trans_lt ENNReal.one_lt_top).ne
    have matrix_linear_le_lem_250 : volume (toMeasurable volume T) + 2 ≤ volume (Metric.closedBall (0 : ℂ) 1) := by
      calc volume (toMeasurable volume T) + 2 ≤ 1 + 2 := by rw [h2]; gcongr
        _ = 3 := by norm_num
        _ ≤ _ := h3
    exact (ENNReal.le_sub_of_add_le_left coeff_ne_zero_of_val_lem matrix_linear_le_lem_250).trans h1
  refine exp_norm_le_of_poly_nat_deg_lem_2 q _ C N hq h_step_hyp_53932 h_step_hyp_61088 (fun w hw => ?_) z hz
  obtain ⟨hw1, core_arithmetic_exists_lem_718⟩ := (Set.mem_sdiff w).1 hw
  exact hC w (by simpa using hw1) fun h => core_arithmetic_exists_lem_718 (subset_toMeasurable _ _ h)

theorem exp_norm_le_of_mvpoly_poly_lem_6 (e : ℕ) : ∀ (p : MvPolynomial (Fin e) ℂ) (S : Set (Fin e → ℂ)) (C : ℝ) (N : ℕ),
    p.totalDegree ≤ N → 2 * volume S ≤ 1 →
    (∀ x : Fin e → ℂ, ‖x‖ ≤ 1 → x ∉ S → ‖eval x p‖ ≤ C) →
    ∀ x : Fin e → ℂ, ‖x‖ ≤ 1 → ‖eval x p‖ ≤ Real.exp ((e : ℝ) * IsLogAbsLePred4 * N) * C := by
  induction e with
  | zero =>
    intro p S C N _ hS hC x hx
    have hxS : x ∉ S := by
      intro hxS
      have h_mvpoly_poly_hyp_42 : S = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hxS
      have hpi : (Set.univ : Set (Fin 0 → ℂ)) = Set.pi Set.univ (fun _ => Set.univ) :=
        (Set.pi_univ _).symm
      have core_arithmetic_eq_lem_15176 : volume (Set.univ : Set (Fin 0 → ℂ)) = 1 := by
        rw [hpi, volume_pi_pi]; simp
      rw [h_mvpoly_poly_hyp_42, core_arithmetic_eq_lem_15176, mul_one] at hS
      exact absurd hS (by norm_num)
    simpa using hC x hx hxS
  | succ n ih =>
    intro p S C N hN hS hC x hx
    classical
    have hφ := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    have hcons : ∀ w : ℂ × (Fin n → ℂ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm w = Fin.cons w.1 w.2 := by
      intro w
      simp [MeasurableEquiv.piFinSuccAbove]
      try rfl
    set S₁ : Set (ℂ × (Fin n → ℂ)) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm ⁻¹' toMeasurable volume S
      with hS₁
    have h_measurable_hyp_104 : MeasurableSet S₁ :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm.measurable
        (measurableSet_toMeasurable _ _)
    have h_step_hyp_17982 : volume S₁ = volume S := by
      rw [hS₁, (MeasurePreserving.symm _ hφ).measure_preimage_equiv]
      exact measure_toMeasurable S
    have hf : Measurable fun x' : Fin n → ℂ => volume ((fun y : ℂ => (y, x')) ⁻¹' S₁) :=
      measurable_measure_prodMk_right h_measurable_hyp_104
    have hint : ∫⁻ x' : Fin n → ℂ, volume ((fun y : ℂ => (y, x')) ⁻¹' S₁) = volume S := by
      rw [← Measure.prod_apply_symm h_measurable_hyp_104, ← Measure.volume_eq_prod]; exact h_step_hyp_17982
    set S' : Set (Fin n → ℂ) := {x' | 1 < volume ((fun y : ℂ => (y, x')) ⁻¹' S₁)} with h_step_hyp_11308
    have hS' : 2 * volume S' ≤ 1 := by
      have hm := mul_meas_ge_le_lintegral₀ (μ := volume) hf.aemeasurable 1
      rw [one_mul, hint] at hm
      calc 2 * volume S' ≤ 2 * volume {x' : Fin n → ℂ | 1 ≤ volume ((fun y : ℂ => (y, x')) ⁻¹' S₁)} :=
            mul_le_mul_of_nonneg_left (measure_mono fun x' hx' =>
              show 1 ≤ volume ((fun y : ℂ => (y, x')) ⁻¹' S₁) from
                le_of_lt (show 1 < volume ((fun y : ℂ => (y, x')) ⁻¹' S₁) from hx')) (zero_le)
        _ ≤ 2 * volume S := mul_le_mul_of_nonneg_left hm (zero_le)
        _ ≤ 1 := hS
    have IsPolyCoeffNatDegLePred6 : ∀ x' : Fin n → ℂ,
        (Polynomial.map (eval x') (finSuccEquiv ℂ n p)).natDegree ≤ N := fun x' =>
      Polynomial.natDegree_map_le.trans
        ((natDegree_finSuccEquiv p).le.trans ((degreeOf_le_totalDegree p 0).trans hN))
    have hnorm : ∀ (y : ℂ) (x' : Fin n → ℂ), ‖y‖ ≤ 1 → ‖x'‖ ≤ 1 →
        ‖(Fin.cons y x' : Fin (n + 1) → ℂ)‖ ≤ 1 := by
      intro y x' hy hx'
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hy
      · simpa using (norm_le_pi_norm x' j).trans hx'
    have h_step_hyp_58940 : ∀ x' : Fin n → ℂ, ‖x'‖ ≤ 1 → x' ∉ S' → ∀ y : ℂ, ‖y‖ ≤ 1 →
        ‖eval (Fin.cons y x' : Fin (n + 1) → ℂ) p‖ ≤ Real.exp (IsLogAbsLePred4 * N) * C := by
      intro x' hx' h_eq_hyp_4190 y hy
      rw [eval_eq_eval_mv_eval']
      have hT : volume ((fun y : ℂ => (y, x')) ⁻¹' S₁) ≤ 1 := not_lt.1 h_eq_hyp_4190
      refine exp_norm_le_of_poly_nat_deg_lem _ ((fun y : ℂ => (y, x')) ⁻¹' S₁) C N (IsPolyCoeffNatDegLePred6 x') hT ?_ y hy
      intro z hz h_eq_hyp_6356
      rw [← eval_eq_eval_mv_eval']
      refine hC _ (hnorm z x' hz hx') ?_
      intro hmem
      apply h_eq_hyp_6356
      show (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm (z, x') ∈
        toMeasurable volume S
      rw [hcons]
      exact subset_toMeasurable _ _ hmem
    have polynomial_rings_eq_lem_1442 : ∀ x' : Fin n → ℂ,
        eval x' (Polynomial.eval (MvPolynomial.C (x 0)) (finSuccEquiv ℂ n p)) =
          eval (Fin.cons (x 0) x' : Fin (n + 1) → ℂ) p := by
      intro x'
      have h1 := Polynomial.eval₂_at_apply (p := finSuccEquiv ℂ n p) (eval x') (MvPolynomial.C (x 0))
      rw [eval_C] at h1
      rw [eval_eq_eval_mv_eval', Polynomial.eval_map, h1]
    have h_mvpoly_poly_le_hyp : (Polynomial.eval (MvPolynomial.C (x 0)) (finSuccEquiv ℂ n p)).totalDegree ≤ N := by
      rw [Polynomial.eval_eq_sum_range]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [← C_pow, totalDegree_C, add_zero]
      by_cases hc : (finSuccEquiv ℂ n p).coeff i = 0
      · rw [hc, totalDegree_zero]; exact Nat.zero_le _
      · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_finSuccEquiv_add_le p i hc).trans hN)
    have hy0 : ‖x 0‖ ≤ 1 := (norm_le_pi_norm x 0).trans hx
    have hx0 : ‖Fin.tail x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      exact (norm_le_pi_norm x j.succ).trans hx
    have h1 := ih _ S' (Real.exp (IsLogAbsLePred4 * N) * C) N h_mvpoly_poly_le_hyp hS'
      (fun x' hx' h_eq_hyp_4190 => by rw [polynomial_rings_eq_lem_1442]; exact h_step_hyp_58940 x' hx' h_eq_hyp_4190 (x 0) hy0) (Fin.tail x) hx0
    rw [polynomial_rings_eq_lem_1442, Fin.cons_self_tail] at h1
    calc ‖eval x p‖ ≤ Real.exp ((n : ℝ) * IsLogAbsLePred4 * N) * (Real.exp (IsLogAbsLePred4 * N) * C) := h1
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * IsLogAbsLePred4 * N) * C := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring

theorem tot_deg_eq_lem_38 : IsMvpolyPolyExpExistsPred12 := by
  intro e
  refine ⟨(e : ℝ) * IsLogAbsLePred4, ?_⟩
  intro p S C hS hC x hx
  exact exp_norm_le_of_mvpoly_poly_lem_6 e p S C p.totalDegree le_rfl hS hC x hx

end PureShimura.W
