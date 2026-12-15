import Proofs.CoreArithmetic.CoreArithmeticNs138DefsCoeffEqZeroPart2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
open Polynomial PolynomialRingsNs1930.AbelianHeightsNs338

namespace LinearRecurrenceValuesNs

section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem linear_recurrence_eq_of_prime_lem (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : ¬ q ∣ m) : w (m : L) = 1 := by
  have hint : ∀ k : ℤ, w (k : L) ≤ 1 := fun k =>
    hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
  refine le_antisymm (hw.apply_natCast_le_one (by simp) (by simp)) (le_of_not_gt fun hlt => ?_)
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hb := Nat.gcd_eq_gcd_ab m q
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : L) = (m : L) * (m.gcdA q : L) + (q : L) * (m.gcdB q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hb
    push_cast at h
    exact h
  have polynomial_rings_eq_lem_774 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  have hmax := hw ((m : L) * (m.gcdA q : L)) ((q : L) * (m.gcdB q : L))
  rw [← h1, map_one, map_mul, map_mul, hwq] at hmax
  have ha : w (m : L) * w (m.gcdA q : L) < 1 :=
    calc _ ≤ w (m : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have hb' : (q : ℝ)⁻¹ * w (m.gcdB q : L) < 1 :=
    calc _ ≤ (q : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hint _) (by positivity)
      _ < 1 := by rw [mul_one]; exact polynomial_rings_eq_lem_774
  exact absurd hmax (not_le.mpr (max_lt ha hb'))

theorem core_arithmetic_le_of_prime_lem_36 [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹)
    {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, linear_recurrence_eq_of_prime_lem w hw hq hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

theorem core_arithmetic_eq_of_prime_lem (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : m < q) : w (m.factorial : L) = 1 :=
  linear_recurrence_eq_of_prime_lem w hw hq hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)

end Values

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem coeff_mem_lem_144 {n k : ℕ} (g : R[X]) (hk : k ≤ n) : g.coeff k ∈ AbelianHeightsNs338.coeffAbsDef (n + 1) g :=
    by
  rw [AbelianHeightsNs338.coeffAbsDef]
  exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩))

theorem linear_recurrence_mem_lem_154 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ AbelianHeightsNs338.coeffAbsDef n (derivDef_54 n g)) :
    s ∈ AbelianHeightsNs338.coeffAbsDef (n + 1) g := by
  rw [AbelianHeightsNs338.coeffAbsDef]
  exact List.mem_append_left _ (List.mem_append_right _ hs)

theorem linear_recurrence_mem_lem_108 {n k : ℕ} {g : R[X]} (hk : k ≤ n) {s : R}
    (hs : s ∈ AbelianHeightsNs338.coeffAbsDef n (coeffAbsDef_4 n k g)) : s ∈ AbelianHeightsNs338.coeffAbsDef (n + 1) g := by
  rw [AbelianHeightsNs338.coeffAbsDef]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), hs⟩)

theorem nat_deg_eq_lem_164 [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivDef_54 n g).Monic ∧ (derivDef_54 n g).natDegree = n := by
  have hcoeff : ∀ m, (derivDef_54 n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * (m + 1)) := fun m => by
    rw [derivDef_54, coeff_smul, coeff_derivative]
  have htop : (derivDef_54 n g).coeff n = 1 := by
    rw [hcoeff, ← hd, hg.coeff_natDegree, one_mul, Algebra.smul_def,
      show ((n : R) + 1) = algebraMap ℚ R (n + 1) by
        simp, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (derivDef_54 n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
        zero_mul, smul_zero]
  have IsPolyCoeffNatDegLePred6 : (derivDef_54 n g).natDegree = n :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, IsPolyCoeffNatDegLePred6, htop], IsPolyCoeffNatDegLePred6⟩

theorem nat_deg_eq_lem_214 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (coeffAbsDef_4 n k g).Monic ∧ (coeffAbsDef_4 n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [coeffAbsDef_4, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

end Symbols

section Hasse
variable {R : Type} [CommRing R]

theorem coeff_nat_deg_abs_eq_lem {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  ext m
  rw [hasseDeriv_coeff, coeff_one]
  rcases m with _ | m
  · simp [← hd, hg.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem coeff_le_lem_150 (k : ℕ) (g : R[X]) : (hasseDeriv k g).eval 0 = g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp

end Hasse

section IsMatrixLinearExistsPred34
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem linear_recurrence_le_lem_2 {u v : L} (hu : w u ≤ 1) (core_arithmetic_eq_lem_15176 : w v < 1) : w (u * v) < 1 := by
  rw [map_mul]
  calc w u * w v ≤ 1 * w v := mul_le_mul_of_nonneg_right hu (w.nonneg _)
    _ < 1 := by rw [one_mul]; exact core_arithmetic_eq_lem_15176

theorem deriv_coeff_mem_of_nat_deg_lem {G : L[X]} {N : ℕ} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ i ∈ Finset.range (N + 1), (i : L) * G.coeff i := by
  rw [derivative_eval, sum_over_range' G (fun _ => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun i _ => by simp only [one_pow, mul_one]; ring

theorem core_arithmetic_dvd_of_prime_lem_28 [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {ρ : L}
    (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {matrix_linear_eq_lem_13958 f : ℚ} (h_dvd_hyp_70 : ¬ q ∣ matrix_linear_eq_lem_13958.den) (hf : ¬ q ∣ f.den)
    (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = (q : ℝ) ^ (-(matrix_linear_eq_lem_13958 : ℝ)))
    (hy : w y₀ = (q : ℝ) ^ (-(f : ℝ)))
    (h_ne_hyp_46 : w (a₁ / a₀ - ρ * matrix_linear_eq_lem_13958) < 1) (h_step_hyp_25694 : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = (q : ℝ) ^ (-(e : ℝ)) ∧
        w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have polynomial_rings_eq_lem_774 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos polynomial_rings_eq_lem_1442 _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos polynomial_rings_eq_lem_1442 _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * matrix_linear_eq_lem_13958) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (matrix_linear_eq_lem_13958 - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have core_arithmetic_eq_lem_15176 : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (core_arithmetic_le_of_prime_lem_36 w hw hq hwq hr)
        (by rw [w.map_neg]; exact core_arithmetic_le_of_prime_lem_36 w hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have h_step_hyp_48096 : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← h_step_hyp_48096]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (linear_recurrence_le_lem_2 w hu h_ne_hyp_46) (linear_recurrence_le_lem_2 w core_arithmetic_eq_lem_15176 h_step_hyp_25694) (linear_recurrence_le_lem_2 w hρ ?_)
    rw [mul_comm]
    exact linear_recurrence_le_lem_2 w (hdiff matrix_linear_eq_lem_13958 f h_dvd_hyp_70 hf) hu'
  · refine ⟨matrix_linear_eq_lem_13958, h_dvd_hyp_70, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (linear_recurrence_le_lem_2 w hu h_ne_hyp_46) (linear_recurrence_le_lem_2 w core_arithmetic_eq_lem_15176 h_step_hyp_25694) (linear_recurrence_le_lem_2 w hρ ?_)
    rcases hyx.lt_or_eq with hylt | h_step_hyp_48096
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact linear_recurrence_le_lem_2 w (hdiff f matrix_linear_eq_lem_13958 hf h_dvd_hyp_70) hv'
    · have hfe : (q : ℝ) ^ (-(f : ℝ)) = (q : ℝ) ^ (-(matrix_linear_eq_lem_13958 : ℝ)) := by rw [← hy, ← ha, h_step_hyp_48096, heq]
      have h := congrArg (Real.logb q) hfe
      rw [Real.logb_rpow polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774.ne', Real.logb_rpow polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774.ne', neg_inj] at h
      have h' : f = matrix_linear_eq_lem_13958 := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos

end IsMatrixLinearExistsPred34

end LinearRecurrenceValuesNs

open LinearRecurrenceValuesNs in
theorem linear_recurrence_lt_lem_30 : LinearRecurrenceValuesNs := by
  intro hB hU hT hN hP h2 matrix_eq_zero_lem_168 L _ _ _ w q n ρ hq hnq hw hwq hρ ih g hg hd finrank_le_lem_260 mvpoly_poly_supp_mem_lem_114 x hx hx0
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have log_height_finrank_log_le_lem_8 : ∀ s ∈ AbelianHeightsNs338.coeffAbsDef (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 :=
      fun s hs => (finrank_le_lem_260 s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, h_exp_le_hyp_16⟩ := hP L w n g x hg hd log_height_finrank_log_le_lem_8 hx
  have matrix_linear_mem_lem_2736 := nat_deg_eq_lem_164 hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (coeffDef_40 a - ρ * e) < 1 := fun ha0 =>
    ih _ matrix_linear_mem_lem_2736.1 matrix_linear_mem_lem_2736.2 (fun s hs => finrank_le_lem_260 s (linear_recurrence_mem_lem_154 hs))
      (fun s hs => mvpoly_poly_supp_mem_lem_114 s (linear_recurrence_mem_lem_154 hs)) a (ha.resolve_left ha0) ha0
  have hC : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (coeffDef_40 ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, coeff_le_lem_150] at hc0 ⊢
        obtain ⟨e, he1, matrix_linear_eq_lem_6442⟩ := mvpoly_poly_supp_mem_lem_114 _ (coeff_mem_lem_144 g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using matrix_linear_eq_lem_6442⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have matrix_eq_lem_588 := nat_deg_eq_lem_214 n k g
        exact ih _ matrix_eq_lem_588.1 matrix_eq_lem_588.2 (fun s hs => finrank_le_lem_260 s (linear_recurrence_mem_lem_108 (by omega) hs))
          (fun s hs => mvpoly_poly_supp_mem_lem_114 s (linear_recurrence_mem_lem_108 (by omega) hs)) _
              (h_exp_le_hyp_16 ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [coeff_nat_deg_abs_eq_lem hg hd, coeffDef_40]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with h_step_hyp_12596
  have h_step_hyp_61908 : x = a + y := by rw [h_step_hyp_12596]; ring
  obtain ⟨hsum, h_eq_hyp_5496⟩ := hT L g a y (by rw [← h_step_hyp_61908]; exact hx) hy1 hcz
  rw [hd] at hsum h_eq_hyp_5496
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) =
          PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map, eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨val_fld_2938, h_eq_hyp_7670, hgx, h_norm_le_hyp_172, h_cont_hyp_150⟩ := hN L w (g.map PowerSeries.constantCoeff)
      (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have h_supp_le_hyp_2 : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have h_coeff_hyp_30 : ∀ k, G.coeff k = PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [h_cont_hyp_150 k, hasseDeriv_map, matrix_linear_eq_of_mvpoly_poly_lem_12, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [deriv_coeff_mem_of_nat_deg_lem h_supp_le_hyp_2]
    simp_rw [h_coeff_hyp_30]
  have h_sum_mem_hyp_110 : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0
          y ^ i) ≠ 0 := by
    rw [← hG', h_eq_hyp_7670]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have h_le_hyp_11138 : ∀ k ≤ n + 1, w (PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤ w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k h_supp_le_hyp_2 val_fld_2938 h_norm_le_hyp_172).2 hw
    rwa [core_arithmetic_eq_of_prime_lem w hw hq hwq hnq, inv_one, one_mul, h_coeff_hyp_30, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 →
      ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (coeffDef_40 ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := hC k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by
    simp [coeff_nat_deg_abs_eq_lem hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1)
      (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk core_arithmetic_exists_lem_758 => ⟨(he k hk core_arithmetic_exists_lem_758).1, (he k hk core_arithmetic_exists_lem_758).2.1⟩)
  have h_coeff_le_hyp_4 : ∀ k ≤ n + 1, PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 → ¬ q ∣ (e k).den ∧
        w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
            (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
                w (coeffDef_40 ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk h_step_hyp_21172
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul h_step_hyp_21172)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul polynomial_rings_eq_lem_1442.le, ← Real.rpow_add polynomial_rings_eq_lem_1442]
    congr 1
    push_cast
    ring
  have h_step_hyp_25694 := matrix_eq_zero_lem_168 L w q (n + 1) ρ (coeffDef_40 y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => coeffDef_40 ((hasseDeriv k g).eval a)) e f hq hw hwq hρ hf1 hsum h_sum_mem_hyp_110 h_le_hyp_11138 h_coeff_le_hyp_4 h_eq_hyp_5496
  by_cases ha0 : a = 0
  · rw [h_step_hyp_61908, ha0, zero_add]
    exact ⟨f, hf1, hf2, h_step_hyp_25694⟩
  obtain ⟨matrix_linear_eq_lem_13958, h_step_hyp_7402, h_step_hyp_54222, h_step_hyp_46474⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← h_step_hyp_61908]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := core_arithmetic_dvd_of_prime_lem_28 w hw hq hwq hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) h_step_hyp_7402 hf1 hyx' h_step_hyp_54222 hf2 h_step_hyp_46474 h_step_hyp_25694
  refine ⟨ex, h1, by rw [h_step_hyp_61908, map_add]; exact h2, ?_⟩
  rw [coeffDef_40, h_step_hyp_61908, map_add, map_add]
  exact h3

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
