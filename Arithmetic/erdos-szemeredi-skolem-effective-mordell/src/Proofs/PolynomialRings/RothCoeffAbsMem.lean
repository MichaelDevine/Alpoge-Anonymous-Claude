module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

private theorem coeff_abs_mem_of_mvpoly_poly_lem_6 {Φ : MvPolynomial (Fin 2) ℤ} {s : Finset (Fin 2 →₀ ℕ)}
    (h : Φ.support ⊆ s) : PolynomialRingsNs2010 Φ = ∑ m ∈ s, |(Φ.coeff m : ℝ)| := by
  unfold PolynomialRingsNs2010
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem mvpoly_poly_supp_le_lem_92 (p q : MvPolynomial (Fin 2) ℤ) : PolynomialRingsNs2010 (p + q) ≤ PolynomialRingsNs2010 p + PolynomialRingsNs2010 q := by
  classical
  rw [coeff_abs_mem_of_mvpoly_poly_lem_6 (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeff_abs_mem_of_mvpoly_poly_lem_6 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeff_abs_mem_of_mvpoly_poly_lem_6 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem mvpoly_poly_supp_le_lem_142 (s : Fin 2 →₀ ℕ) : PolynomialRingsNs2010 (monomial s (1 : ℤ)) ≤ 1 := by
  rw [coeff_abs_mem_of_mvpoly_poly_lem_6 MvPolynomial.support_monomial_subset]
  simp

theorem mvpoly_poly_le_lem_116 : PolynomialRingsNs2010 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) ≤ 2 := by
  have hm : ∀ i j k : Fin 2, (X i * X j * X k : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1 := by
    intro i j k
    simp only [X, monomial_mul, mul_one]
  rw [mul_add, hm, hm]
  refine (mvpoly_poly_supp_le_lem_92 _ _).trans ?_
  linarith [mvpoly_poly_supp_le_lem_142 (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 0 1),
    mvpoly_poly_supp_le_lem_142 (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 1)]

theorem log_prod_mem_lem (n : ℕ) :
    IsPrimeSpectrumIdealNormIdealLtPred4 (2 - 1) (n : ℤ) = Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
  unfold IsPrimeSpectrumIdealNormIdealLtPred4
  rw [Int.natAbs_cast, Nat.cast_prod, Real.log_prod (fun l hl => by
    exact_mod_cast (Nat.mem_primeFactors.mp hl).1.ne_zero)]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hl
  have hpos : 0 < n.factorization l := hp.factorization_pos_of_dvd hn hd
  rw [show min (2 - 1) (n.factorization l) = 1 by omega]
  simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_912 (hX : WittSubspaceNs82 3 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) : IsPolynomialRingsEqPred810 := by
  intro C hC t a b c ha hb hab hc h_finrank_le_hyp_52
  have h_eq_hyp_2230 : (c : ℤ) = a + b := by exact_mod_cast hc.symm
  have hcR : (c : ℝ) = a + b := by exact_mod_cast hc.symm
  have h_mem_hyp_1580 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_step_hyp_29220 : (0 : ℝ) < b := by exact_mod_cast hb
  have hcpos : (0 : ℝ) < c := by rw [hcR]; linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hcop : IsCoprime (a : ℤ) (-(c : ℤ)) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
    exact ⟨u - v, -v, by rw [h_eq_hyp_2230]; linear_combination huv⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : polynomial_rings_eq_of_mvpoly_poly_lem_288 (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) = ((a * b * c : ℕ) : ℤ) := by
    simp [polynomial_rings_eq_of_mvpoly_poly_lem_288, h_eq_hyp_2230]
    try ring
  have coeff_ne_zero_of_val_lem : polynomial_rings_eq_of_mvpoly_poly_lem_288 (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) ≠ 0 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact_mod_cast (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
  have hmax : mvpolyPolyAbsDef_56 (a : ℤ) (-(c : ℤ)) = c := by
    unfold mvpolyPolyAbsDef_56
    push_cast
    rw [abs_neg, abs_of_nonneg h_mem_hyp_1580.le, abs_of_nonneg hcpos.le]
    exact max_eq_right (by rw [hcR]; linarith)
  have hLc : Real.log (PolynomialRingsNs2010 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) ≤ 1 := by
    have h0 : 0 ≤ PolynomialRingsNs2010 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]; norm_num
    · linarith [Real.log_le_sub_one_of_pos h, mvpoly_poly_le_lem_116]
  have val_fld_5594 : (0 : ℝ) ≤ (C 2 3 (40 * t + 39) : ℝ) := Nat.cast_nonneg _
  have h_log_hyp_560 : (C 2 3 (40 * t + 39) : ℝ) * (1 + Real.log (PolynomialRingsNs2010 (X 0 * X 1 * (X 0 + X 1)))) ≤
      Real.log (mvpolyPolyAbsDef_56 (a : ℤ) (-(c : ℤ))) := by
    rw [hmax]
    have h2 : ((mvpolyPolyDef_1224 C t : ℕ) : ℝ) = 2 * (C 2 3 (40 * t + 39) : ℝ) + 8 * t + 10 := by
      simp [mvpolyPolyDef_1224]
    have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + Real.log (PolynomialRingsNs2010 (X 0 * X 1 * (X 0 + X 1) :
      MvPolynomial (Fin 2) ℤ)) ≤ 2 by linarith) val_fld_5594]
  have hk : IsSqrtLePred14 2 3 (Real.sqrt 6) := Or.inr ⟨rfl, by norm_num⟩
  have main := hC 2 3 (40 * t + 39) le_rfl le_rfl (Real.sqrt 6) hk _ hX (a : ℤ) (-(c : ℤ)) hcop coeff_ne_zero_of_val_lem h_log_hyp_560
  rw [hmax, matrix_linear_eq_of_mvpoly_poly_lem_12, log_prod_mem_lem] at main
  have hβ : (1 : ℝ) / (((40 * t + 39 : ℕ) : ℝ) + 1) = 1 / ((t : ℝ) + 1) / 40 := by
    push_cast
    rw [div_div]
    congr 1
    ring
  rw [hβ] at main
  have h_integral_hyp_2 : (0 : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.mem_primeFactors.mp hp).1.ne_zero)
  rw [← Real.log_lt_log_iff hcpos (Real.rpow_pos_of_pos h_integral_hyp_2 _), Real.log_rpow h_integral_hyp_2]
  have h_le_hyp_4022 : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
  set L := Real.log (c : ℝ)
  set R := Real.log ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ)
  set e := 1 / ((t : ℝ) + 1) with he
  set s := Real.sqrt 6 with hs
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  have h_lt_hyp_2168 : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h_lt_hyp_1076 : 2.44 < s := by nlinarith
  have h_step_hyp_6086 : s < 2.45 := by nlinarith
  have main' : (3 - s - 2 * (e / 40)) * L < R := by
    have := main
    push_cast at this
    linarith
  have hθ : 0 < 3 - s := by linarith
  have core_arithmetic_prop_lem_2620 : 0 ≤ (3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20 := by
    nlinarith [mul_le_of_le_one_left hθ.le he1]
  have val_fld_2332 : 0 ≤ e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) := by
    have : e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) =
        e * ((3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20) := by ring
    rw [this]
    exact mul_nonneg he0.le core_arithmetic_prop_lem_2620
  have h_step_hyp_19634 : 0 < 1 + e * (3 - s) := by positivity
  have key : (3 - s) * L < (1 + e * (3 - s)) * R := by
    nlinarith [mul_lt_mul_of_pos_left main' h_step_hyp_19634, mul_nonneg val_fld_2332 h_le_hyp_4022]
  rw [div_add' _ _ _ hθ.ne', div_mul_eq_mul_div, lt_div_iff₀ hθ]
  linarith

end Arithmetic2.Roth
