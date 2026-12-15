module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

namespace PolynomialRingsNs2104

theorem poly_coeff_mem_of_supp_lem (g : BinaryPolynomial) (lam ν : ℚ) (s : Finset (Fin 2 →₀ ℕ)) (hs : g.support ⊆ s) :
    core_arithmetic_eq_lem_258 g lam ν = ∑ m ∈ s, if wt lam m = ν then Polynomial.monomial (m 0) (g.coeff m) else 0 := by
  unfold core_arithmetic_eq_lem_258
  rw [Finset.sum_filter]
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  simp

theorem poly_supp_lt_lem (g h : BinaryPolynomial) (lam ν : ℚ) : core_arithmetic_eq_lem_258 (g + h) lam ν = core_arithmetic_eq_lem_258 g lam ν + core_arithmetic_eq_lem_258 h lam ν := by
  classical
  rw [poly_coeff_mem_of_supp_lem (g + h) lam ν _ support_add, poly_coeff_mem_of_supp_lem g lam ν _ Finset.subset_union_left,
    poly_coeff_mem_of_supp_lem h lam ν _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

theorem poly_eq_lem_276 (n : Fin 2 →₀ ℕ) (c lam ν : ℚ) :
    core_arithmetic_eq_lem_258 (monomial n c) lam ν = if wt lam n = ν then Polynomial.monomial (n 0) c else 0 := by
  rw [poly_coeff_mem_of_supp_lem _ lam ν {n} support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem polynomial_rings_ne_zero_of_supp_lem (f : BinaryPolynomial) (lam ν : ℚ) (h : ∃ m ∈ f.support, wt lam m = ν) :
    core_arithmetic_eq_lem_258 f lam ν ≠ 0 := by
  intro hE
  obtain ⟨m, hm, hw⟩ := h
  have hc := congrArg (fun p => Polynomial.coeff p (m 0)) hE
  simp only [Polynomial.coeff_zero] at hc
  rw [poly_coeff_mem_of_supp_lem f lam ν f.support subset_rfl, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single m] at hc
  · simp only [hw, ↓reduceIte, Polynomial.coeff_monomial_same] at hc
    exact (mem_support_iff.mp hm) hc
  · intro m' _ coeff_ne_zero_of_val_lem
    split_ifs with hw'
    · rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro h0
      exfalso
      apply coeff_ne_zero_of_val_lem
      have h1 : (m' 1 : ℚ) = m 1 := by
        unfold wt at hw hw'
        rw [h0] at hw'
        linarith
      ext i
      fin_cases i
      · exact h0
      · exact_mod_cast h1
    · simp
  · intro h
    exact absurd hm h

theorem supp_exists_of_deriv_lem (i : Fin 2) (g : BinaryPolynomial) (m : Fin 2 →₀ ℕ) (h : m ∈ (pderiv i g).support) :
    ∃ n ∈ g.support, 1 ≤ n i ∧ m = n - Finsupp.single i 1 := by
  classical
  rw [g.as_sum, map_sum] at h
  obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp (support_sum h)
  rw [pderiv_monomial, support_monomial] at hmn
  split_ifs at hmn with h0
  · simp at hmn
  · refine ⟨n, hn, ?_, Finset.mem_singleton.mp hmn⟩
    have h_deriv_hyp_28 := mul_ne_zero_iff.mp h0
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h_deriv_hyp_28.2)

theorem polynomial_rings_eq_lem_3698 (lam : ℚ) (n : Fin 2 →₀ ℕ) (h : 1 ≤ n 0) :
    wt lam (n - Finsupp.single 0 1) = wt lam n - lam := by
  simp [wt, Nat.cast_sub h]
  ring

theorem polynomial_rings_eq_lem_5982 (lam : ℚ) (n : Fin 2 →₀ ℕ) (h : 1 ≤ n 1) :
    wt lam (n - Finsupp.single 1 1) = wt lam n - 1 := by
  simp [wt, Nat.cast_sub h]
  ring

theorem poly_deriv_eq_lem_94 (g : BinaryPolynomial) (lam ν : ℚ) :
    core_arithmetic_eq_lem_258 (pderiv 0 g) lam (ν - lam) = Polynomial.derivative (core_arithmetic_eq_lem_258 g lam ν) := by
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [pderiv_monomial, poly_eq_lem_276, poly_eq_lem_276]
    rcases Nat.eq_zero_or_pos (n 0) with h0 | h0
    · split_ifs <;> simp [h0]
    · rw [polynomial_rings_eq_lem_3698 lam n h0]
      by_cases hw : wt lam n = ν
      · simp [hw, Polynomial.derivative_monomial]
      · have hw' : wt lam n - lam ≠ ν - lam := fun h => hw (by linarith)
        simp [hw, hw']
  | add p q hp hq => rw [map_add, poly_supp_lt_lem, poly_supp_lt_lem, hp, hq, map_add]

theorem poly_deriv_eq_lem_34 (j : ℕ) (b : ℚ) :
    Polynomial.X * Polynomial.derivative (Polynomial.monomial j b) =
      Polynomial.monomial j (b * j) := by
  cases j with
  | zero => simp
  | succ j => rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.X_mul_monomial]

theorem poly_deriv_eq_lem_92 (n : Fin 2 →₀ ℕ) (c lam ν : ℚ) :
    core_arithmetic_eq_lem_258 (pderiv 1 (monomial n c)) lam (ν - 1) =
      if wt lam n = ν then Polynomial.monomial (n 0) (c * n 1) else 0 := by
  rw [pderiv_monomial, poly_eq_lem_276]
  rcases Nat.eq_zero_or_pos (n 1) with h1 | h1
  · split_ifs <;> simp [h1]
  · rw [polynomial_rings_eq_lem_5982 lam n h1]
    by_cases hw : wt lam n = ν
    · simp [hw]
    · have hw' : wt lam n - 1 ≠ ν - 1 := fun h => hw (by linarith)
      simp [hw, hw']

theorem poly_deriv_eq_lem_68 (g : BinaryPolynomial) (lam ν : ℚ) :
    core_arithmetic_eq_lem_258 (pderiv 1 g) lam (ν - 1) = Polynomial.C ν * core_arithmetic_eq_lem_258 g lam ν -
      Polynomial.C lam * (Polynomial.X * Polynomial.derivative (core_arithmetic_eq_lem_258 g lam ν)) := by
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [poly_deriv_eq_lem_92, poly_eq_lem_276]
    split_ifs with hw
    · rw [poly_deriv_eq_lem_34, Polynomial.C_mul_monomial, Polynomial.C_mul_monomial,
        ← map_sub]
      congr 1
      unfold wt at hw
      linear_combination c * hw
    · simp
  | add p q hp hq =>
    rw [map_add, poly_supp_lt_lem, poly_supp_lt_lem, hp, hq, Polynomial.derivative_add]
    ring

theorem matrix_linear_eq_lem_192 (a α : ℝ) (β G : ℝ[X]) (r : ℕ) (hβ : β.eval a ≠ 0) (hG : G.eval a ≠ 0) :
    ∃ G' : ℝ[X], Polynomial.C α * ((Polynomial.X - Polynomial.C a) ^ (r + 1) * G) +
        β * Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ (r + 1) * G) =
        (Polynomial.X - Polynomial.C a) ^ r * G' ∧ G'.eval a ≠ 0 := by
  refine ⟨Polynomial.C α * (Polynomial.X - Polynomial.C a) * G +
    β * (Polynomial.C (((r + 1 : ℕ) : ℝ)) * G +
      (Polynomial.X - Polynomial.C a) * Polynomial.derivative G),
    ?_, ?_⟩
  · rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C_pow, Nat.add_sub_cancel]
    ring
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, mul_zero, zero_add, add_zero]
    exact mul_ne_zero hβ (mul_ne_zero (by positivity) hG)

theorem deriv_supp_le_lem (f : BinaryPolynomial) (lam μ : ℚ) (h : ∀ m ∈ f.support, wt lam m ≤ μ) (i : ℕ) :
    ∀ m ∈ ((pderiv 0)^[i] f).support, wt lam m ≤ μ - i * lam := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro m hm
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨n, hn, h1, rfl⟩ := supp_exists_of_deriv_lem 0 _ m hm
    rw [polynomial_rings_eq_lem_3698 lam n h1]
    have := ih n hn
    push_cast
    linarith

theorem deriv_supp_le_lem_2 (f : BinaryPolynomial) (lam μ : ℚ) (h : ∀ m ∈ f.support, wt lam m ≤ μ) (i : ℕ) :
    ∀ m ∈ ((pderiv 1)^[i] f).support, wt lam m ≤ μ - i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro m hm
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨n, hn, h1, rfl⟩ := supp_exists_of_deriv_lem 1 _ m hm
    rw [polynomial_rings_eq_lem_5982 lam n h1]
    have := ih n hn
    push_cast
    linarith

theorem polynomial_rings_eq_zero_lem_334 (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ) (k : ℕ) (G : ℝ[X])
    (hE : (core_arithmetic_eq_lem_258 f lam μ).map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C a) ^ k * G)
    (hG : G.eval a ≠ 0) (i : ℕ) (hi : i ≤ k) :
    ∃ G' : ℝ[X], (core_arithmetic_eq_lem_258 ((pderiv 0)^[i] f) lam (μ - i * lam)).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C a) ^ (k - i) * G' ∧ G'.eval a ≠ 0 := by
  induction i with
  | zero => exact ⟨G, by simpa using hE, hG⟩
  | succ i ih =>
    obtain ⟨G', h1, h2⟩ := ih (by omega)
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    obtain ⟨G'', h3, h4⟩ := matrix_linear_eq_lem_192 a 0 1 G' (k - (i + 1)) (by simp) h2
    refine ⟨G'', ?_, h4⟩
    rw [Function.iterate_succ_apply', show μ - ((i + 1 : ℕ) : ℚ) * lam = (μ - i * lam) - lam by
      push_cast; ring, poly_deriv_eq_lem_94, ← Polynomial.derivative_map, h1, hki, ← h3]
    simp

theorem poly_deriv_ne_zero_lem_14 (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ) (val_fld_4140 : 0 < lam) (ha : 0 < a) (k : ℕ) (G : ℝ[X])
    (hE : (core_arithmetic_eq_lem_258 f lam μ).map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C a) ^ k * G)
    (hG : G.eval a ≠ 0) (i : ℕ) (hi : i ≤ k) :
    ∃ G' : ℝ[X], (core_arithmetic_eq_lem_258 ((pderiv 1)^[i] f) lam (μ - i)).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C a) ^ (k - i) * G' ∧ G'.eval a ≠ 0 := by
  induction i with
  | zero => exact ⟨G, by simpa using hE, hG⟩
  | succ i ih =>
    obtain ⟨G', h1, h2⟩ := ih (by omega)
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    have hβ : (-(Polynomial.C (algebraMap ℚ ℝ lam) * Polynomial.X)).eval a ≠ 0 := by
      have : (algebraMap ℚ ℝ lam) ≠ 0 := by simpa using val_fld_4140.ne'
      simpa using mul_ne_zero this ha.ne'
    obtain ⟨G'', h3, h4⟩ := matrix_linear_eq_lem_192 a (algebraMap ℚ ℝ (μ - i)) _ G' (k - (i + 1)) hβ h2
    refine ⟨G'', ?_, h4⟩
    rw [Function.iterate_succ_apply', show μ - ((i + 1 : ℕ) : ℚ) = (μ - i) - 1 by push_cast; ring,
      poly_deriv_eq_lem_68, ← h3, ← hki, ← h1]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.derivative_map]
    ring

theorem sum_le_lem_4 (IsPolynomialRingsLePred180 : IsPolySuppAbsExistsPred) (g : BinaryPolynomial) (lam ν : ℚ) (a : ℝ) (ha : 0 < a)
    (hw : ∀ m ∈ g.support, wt lam m ≤ ν)
    (hP : ((core_arithmetic_eq_lem_258 g lam ν).map (algebraMap ℚ ℝ)).eval a ≠ 0) :
    ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ,
      |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
        e * v ^ (ν : ℝ) ≤ |aeval ![u, v] g| := by
  set P := (core_arithmetic_eq_lem_258 g lam ν).map (algebraMap ℚ ℝ)
  have hPa : 0 < |P.eval a| := abs_pos.mpr hP
  obtain ⟨δ, hδ, h_le_hyp_7578⟩ := Metric.continuous_iff.mp P.continuous a (|P.eval a| / 2) (by linarith)
  set κ := min (δ / 2) (a / 4)
  have h_le_hyp_5262 : 0 < κ := lt_min (by linarith) (by linarith)
  have h_step_hyp_49788 : κ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h_step_hyp_23748 : κ < a / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨c, hc1, hc⟩ := IsPolynomialRingsLePred180 g lam ν (a + κ) (|P.eval a| / 4) hw (by linarith)
  refine ⟨κ, c, |P.eval a| / 4, h_le_hyp_5262, h_step_hyp_23748, hc1, by linarith, fun u v huv core_arithmetic_eq_lem_15176 => ?_⟩
  have abs_sum_le_lem_246 : 0 < v := by linarith
  have hs : 0 < v ^ (lam : ℝ) := Real.rpow_pos_of_pos abs_sum_le_lem_246 _
  have hV : 0 < v ^ (ν : ℝ) := Real.rpow_pos_of_pos abs_sum_le_lem_246 _
  have hu : |u| ≤ (a + κ) * v ^ (lam : ℝ) := by
    have := abs_sub_abs_le_abs_sub u (a * v ^ (lam : ℝ))
    rw [abs_of_pos (mul_pos ha hs)] at this
    nlinarith
  have key := hc u v hu core_arithmetic_eq_lem_15176
  have hwa : dist (u / v ^ (lam : ℝ)) a < δ := by
    rw [Real.dist_eq]
    have : u / v ^ (lam : ℝ) - a = (u - a * v ^ (lam : ℝ)) / v ^ (lam : ℝ) := by
      field_simp
    rw [this, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
    nlinarith
  have h_eq_hyp_998 := h_le_hyp_7578 _ hwa
  rw [Real.dist_eq] at h_eq_hyp_998
  have h_abs_le_hyp_38 : |P.eval a| / 2 ≤ |P.eval (u / v ^ (lam : ℝ))| := by
    have := abs_sub_abs_le_abs_sub (P.eval a) (P.eval (u / v ^ (lam : ℝ)))
    rw [abs_sub_comm] at h_eq_hyp_998
    linarith
  have h_step_hyp_23690 : Polynomial.aeval (u / v ^ (lam : ℝ)) (core_arithmetic_eq_lem_258 g lam ν) = P.eval (u / v ^ (lam : ℝ)) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [h_step_hyp_23690] at key
  have h1 := abs_sub_abs_le_abs_sub (v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ))) (aeval ![u, v] g)
  have h2 : |v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ)) - aeval ![u, v] g| =
      |aeval ![u, v] g - v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ))| := abs_sub_comm _ _
  rw [abs_mul, abs_of_pos hV] at h1
  nlinarith [mul_le_mul_of_nonneg_left h_abs_le_hyp_38 hV.le]

end PolynomialRingsNs2104

open PolynomialRingsNs2104 in
theorem polynomial_rings_eq_lem_1728 : IsPolynomialRingsEqPred394 := by
  intro IsPolynomialRingsLePred180 f lam μ a hTop val_fld_4140 ha
  set k := sumDef_10 f lam μ a
  have hE : (core_arithmetic_eq_lem_258 f lam μ).map (algebraMap ℚ ℝ) ≠ 0 :=
    Polynomial.map_ne_zero (polynomial_rings_ne_zero_of_supp_lem f lam μ hTop.2)
  obtain ⟨G, hG, h_dvd_hyp_104⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hE a
  have h_le_hyp_4510 : G.eval a ≠ 0 := fun h => h_dvd_hyp_104 (Polynomial.dvd_iff_isRoot.mpr h)
  obtain ⟨MatrixLinearNs1222, h_ne_zero_hyp_1506, h_step_hyp_26186⟩ := polynomial_rings_eq_zero_lem_334 f lam μ a k G hG h_le_hyp_4510 k le_rfl
  obtain ⟨CoreArithmeticNs3954, val_fld_2938, h_step_hyp_1704⟩ := poly_deriv_ne_zero_lem_14 f lam μ a val_fld_4140 ha k G hG h_le_hyp_4510 k le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h_ne_zero_hyp_1506 val_fld_2938
  obtain ⟨h_ne_zero_hyp_520, c0, e0, h_le_hyp_5262, h_step_hyp_62714, hc0, he0, h0⟩ :=
    sum_le_lem_4 IsPolynomialRingsLePred180 _ lam _ a ha (deriv_supp_le_lem f lam μ hTop.1 k) (by rw [h_ne_zero_hyp_1506]; exact h_step_hyp_26186)
  obtain ⟨h_mem_hyp_2270, c1, e1, h_le_hyp_2576, -, -, he1, h1⟩ :=
    sum_le_lem_4 IsPolynomialRingsLePred180 _ lam _ a ha (deriv_supp_le_lem_2 f lam μ hTop.1 k) (by rw [val_fld_2938]; exact h_step_hyp_1704)
  refine ⟨min h_ne_zero_hyp_520 h_mem_hyp_2270, max c0 c1, min e0 e1, lt_min h_le_hyp_5262 h_le_hyp_2576, lt_of_le_of_lt (min_le_left _ _) h_step_hyp_62714,
    le_max_of_le_left hc0, lt_min he0 he1, fun u v huv core_arithmetic_eq_lem_15176 => ⟨?_, ?_⟩⟩
  · have abs_sum_le_lem_246 : 0 < v := by linarith [le_max_left c0 c1]
    have hs := Real.rpow_pos_of_pos abs_sum_le_lem_246 (lam : ℝ)
    have := h0 u v (huv.trans   (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le))
      (lt_of_le_of_lt (le_max_left _ _) core_arithmetic_eq_lem_15176)
    have hcast : (((μ - k *     lam : ℚ)) : ℝ) = (μ : ℝ) - k * lam := by push_cast; ring
    rw [hcast] at this
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos abs_sum_le_lem_246 _).le) this
  · have abs_sum_le_lem_246 : 0 < v := by linarith [le_max_left c0 c1]
    have hs := Real.rpow_pos_of_pos abs_sum_le_lem_246 (lam : ℝ)
    have := h1 u v (huv.trans   (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le))
      (lt_of_le_of_lt (le_max_right _ _) core_arithmetic_eq_lem_15176)
    have hcast : (((μ - k :     ℚ)) : ℝ) = (μ : ℝ) - k := by push_cast; ring
    rw [hcast] at this
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos abs_sum_le_lem_246 _).le) this

end Arithmetic2.Deduction.BinaryValues
