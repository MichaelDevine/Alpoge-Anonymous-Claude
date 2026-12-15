module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial Filter Topology

namespace PolynomialRingsNs770

theorem supp_coeff_mem_of_mvpoly_poly_lem_156 (g : BinaryPolynomial) (u v : ℝ) :
    aeval ![u, v] g = ∑ m ∈ g.support, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
  rw [aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two]

theorem poly_supp_coeff_mem_lem_4 (g : BinaryPolynomial) (lam ν : ℚ) (x : ℝ) :
    Polynomial.aeval x (core_arithmetic_eq_lem_258 g lam ν) =
      ∑ m ∈ g.support.filter (fun m => wt lam m = ν), (g.coeff m : ℝ) * x ^ m 0 := by
  simp [core_arithmetic_eq_lem_258, map_sum, Polynomial.aeval_monomial]

theorem polynomial_rings_lt_lem_108 (lam : ℚ) (m : Fin 2 →₀ ℕ) : ((wt lam m : ℚ) : ℝ) = (lam : ℝ) * m 0 + m 1 := by
  simp only [wt]; push_cast; ring

theorem polynomial_rings_eq_lem_6728 {v : ℝ} (core_arithmetic_eq_lem_15176 : 0 < v) (lam : ℚ) (m : Fin 2 →₀ ℕ) :
    (v ^ (lam : ℝ)) ^ m 0 * v ^ m 1 = v ^ ((wt lam m : ℚ) : ℝ) := by
  rw [polynomial_rings_lt_lem_108, Real.rpow_add core_arithmetic_eq_lem_15176, Real.rpow_mul_natCast core_arithmetic_eq_lem_15176.le, Real.rpow_natCast]

theorem coeff_exists_lem_80 {v : ℝ} (core_arithmetic_eq_lem_15176 : 0 < v) (u : ℝ) {lam ν : ℚ} {m : Fin 2 →₀ ℕ} (h : wt lam m = ν) :
    v ^ (ν : ℝ) * (u / v ^ (lam : ℝ)) ^ m 0 = u ^ m 0 * v ^ m 1 := by
  have hp : 0 < (v ^ (lam : ℝ)) ^ m 0 := pow_pos (Real.rpow_pos_of_pos core_arithmetic_eq_lem_15176 _) _
  rw [← h, ← polynomial_rings_eq_lem_6728 core_arithmetic_eq_lem_15176, div_pow]
  field_simp

theorem abs_le_lem_2388 {u v A : ℝ} (core_arithmetic_eq_lem_15176 : 0 < v) {lam : ℚ} (hu : |u| ≤ A * v ^ (lam : ℝ))
    (m : Fin 2 →₀ ℕ) :
    |u ^ m 0 * v ^ m 1| ≤ |A| ^ m 0 * v ^ ((wt lam m : ℚ) : ℝ) := by
  have hl : 0 < v ^ (lam : ℝ) := Real.rpow_pos_of_pos core_arithmetic_eq_lem_15176 _
  have hA : 0 ≤ A := by
    by_contra hA
    have : A * v ^ (lam : ℝ) < 0 := mul_neg_of_neg_of_pos (not_le.1 hA) hl
    linarith [abs_nonneg u]
  rw [← polynomial_rings_eq_lem_6728 core_arithmetic_eq_lem_15176, abs_mul, abs_pow, abs_pow, abs_of_pos core_arithmetic_eq_lem_15176, abs_of_nonneg hA, ← mul_assoc,
    ← mul_pow]
  gcongr

theorem log_exp_le_of_tendsto_lem (g : BinaryPolynomial) (lam ν : ℚ) (A ε : ℝ) (hε : 0 < ε)
    (hwt : ∀ m ∈ g.support, wt lam m ≤ ν) :
    ∀ᶠ v : ℝ in atTop, ∀ m ∈ g.support.filter (fun m => wt lam m ≠ ν),
      (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1) * v ^ (((wt lam m : ℚ) : ℝ) - ν) ≤ ε := by
  refine (eventually_all_finset _).2 fun m hm => ?_
  have hlt : wt lam m < ν :=
    lt_of_le_of_ne (hwt m (Finset.mem_filter.1 hm).1) (Finset.mem_filter.1 hm).2
  have hd : 0 < (ν : ℝ) - ((wt lam m : ℚ) : ℝ) := by
    rw [sub_pos]; exact_mod_cast hlt
  have ht := (tendsto_rpow_neg_atTop hd).const_mul (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (Iic_mem_nhds hε)] with v core_arithmetic_eq_lem_15176
  simpa [neg_sub] using core_arithmetic_eq_lem_15176

end PolynomialRingsNs770

open PolynomialRingsNs770 in
theorem polynomial_rings_eq_lem_2702 : IsPolySuppAbsExistsPred := by
  classical
  intro g lam ν A η hwt hη
  set L := g.support.filter (fun m => wt lam m ≠ ν) with hL
  set ε : ℝ := η / (L.card + 1) with h_step_hyp_16728
  have hε : 0 < ε := by positivity
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.1 (log_exp_le_of_tendsto_lem g lam ν A ε hε hwt)
  refine ⟨max c₀ 1, le_max_right _ _, fun u v hu core_arithmetic_eq_lem_15176 => ?_⟩
  have hv1 : 1 < v := lt_of_le_of_lt (le_max_right _ _) core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : 0 < v := by linarith
  have h_step_hyp_47216 := hc₀ v (le_trans (le_max_left _ _) core_arithmetic_eq_lem_15176.le)
  have hdiff : aeval ![u, v] g - v ^ (ν : ℝ) * Polynomial.aeval (u / v ^ (lam : ℝ)) (core_arithmetic_eq_lem_258 g lam ν) =
      ∑ m ∈ L, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
    rw [supp_coeff_mem_of_mvpoly_poly_lem_156, poly_supp_coeff_mem_lem_4,
      ← Finset.sum_filter_add_sum_filter_not g.support (fun m => wt lam m = ν), Finset.mul_sum]
    have htop : ∑ m ∈ g.support.filter (fun m => wt lam m = ν),
          v ^ (ν : ℝ) * ((g.coeff m : ℝ) * (u / v ^ (lam : ℝ)) ^ m 0)
        = ∑ m ∈ g.support.filter (fun m => wt lam m = ν),
          (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← coeff_exists_lem_80 abs_sum_le_lem_246 u (Finset.mem_filter.1 hm).2]
      ring
    rw [htop]
    ring
  rw [hdiff]
  have h_abs_hyp_36 : ∀ m ∈ L, |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)| ≤ ε * v ^ (ν : ℝ) := by
    intro m hm
    have hb := h_step_hyp_47216 m hm
    have hsplit : v ^ ((wt lam m : ℚ) : ℝ) = v ^ (((wt lam m : ℚ) : ℝ) - ν) * v ^ (ν : ℝ) := by
      rw [← Real.rpow_add abs_sum_le_lem_246]; ring_nf
    have hpos : 0 ≤ v ^ (((wt lam m : ℚ) : ℝ) - ν) := (Real.rpow_pos_of_pos abs_sum_le_lem_246 _).le
    have h_le_hyp_12816 : 0 ≤ v ^ (ν : ℝ) := (Real.rpow_pos_of_pos abs_sum_le_lem_246 _).le
    calc |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)|
        = |(g.coeff m : ℝ)| * |u ^ m 0 * v ^ m 1| := abs_mul _ _
      _ ≤ |(g.coeff m : ℝ)| * (|A| ^ m 0 * v ^ ((wt lam m : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_le_lem_2388 abs_sum_le_lem_246 hu m) (abs_nonneg _)
      _ ≤ (|(g.coeff m : ℝ)| * |A| ^ m 0 + 1) * v ^ (((wt lam m : ℚ) : ℝ) - ν) * v ^ (ν : ℝ) := by
          rw [hsplit]; nlinarith [mul_nonneg hpos h_le_hyp_12816]
      _ ≤ ε * v ^ (ν : ℝ) := mul_le_mul_of_nonneg_right hb h_le_hyp_12816
  calc |∑ m ∈ L, (g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)|
      ≤ ∑ m ∈ L, |(g.coeff m : ℝ) * (u ^ m 0 * v ^ m 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ L, ε * v ^ (ν : ℝ) := Finset.sum_le_sum h_abs_hyp_36
    _ = L.card * ε * v ^ (ν : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ η * v ^ (ν : ℝ) := by
        have h_le_hyp_12816 : 0 ≤ v ^ (ν : ℝ) := (Real.rpow_pos_of_pos abs_sum_le_lem_246 _).le
        have hc : (L.card : ℝ) * ε ≤ η := by
          rw [h_step_hyp_16728, mul_div_assoc']
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        exact mul_le_mul_of_nonneg_right hc h_le_hyp_12816

end Arithmetic2.Deduction.BinaryValues
