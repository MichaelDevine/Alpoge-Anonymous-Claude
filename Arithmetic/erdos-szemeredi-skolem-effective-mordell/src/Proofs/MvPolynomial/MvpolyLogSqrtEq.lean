module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

private theorem coeff_sum_eq_of_mvpoly_lem_59 {Φ : MvPolynomial (Fin 2) ℤ} {s : Finset (Fin 2 →₀ ℕ)}
    (h : Φ.support ⊆ s) : aux_sym_9593 Φ = ∑ m ∈ s, |(Φ.coeff m : ℝ)| := by
  unfold aux_sym_9593
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem le_of_mvpoly_lem_76 (p q : MvPolynomial (Fin 2) ℤ) : aux_sym_9593 (p + q) ≤ aux_sym_9593 p + aux_sym_9593 q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_59 (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeff_sum_eq_of_mvpoly_lem_59 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeff_sum_eq_of_mvpoly_lem_59 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem aux_le_lem_8801 (s : Fin 2 →₀ ℕ) : aux_sym_9593 (monomial s (1 : ℤ)) ≤ 1 := by
  rw [coeff_sum_eq_of_mvpoly_lem_59 MvPolynomial.support_monomial_subset]
  simp

theorem mvpoly_le_lem_124 : aux_sym_9593 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) ≤ 2 := by
  have hm : ∀ i j k : Fin 2, (X i * X j * X k : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1 := by
    intro i j k
    simp only [X, monomial_mul, mul_one]
  rw [mul_add, hm, hm]
  refine (le_of_mvpoly_lem_76 _ _).trans ?_
  linarith [aux_le_lem_8801 (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 0 1),
    aux_le_lem_8801 (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 1)]

theorem log_prod_eq_lem (n : ℕ) :
    logSumDef_13 (2 - 1) (n : ℤ) = Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
  unfold logSumDef_13
  rw [Int.natAbs_cast, Nat.cast_prod, Real.log_prod (fun l hl => by
    exact_mod_cast (Nat.mem_primeFactors.mp hl).1.ne_zero)]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hl
  have hpos : 0 < n.factorization l := hp.factorization_pos_of_dvd hn hd
  rw [show min (2 - 1) (n.factorization l) = 1 by omega]
  simp

theorem of_mvpoly_lem_299 (hX : AuxNs477 3 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) : auxDef_7187 := by
  intro C hC t a b c ha hb hab hc h_step_16030
  have h_step_12891 : (c : ℤ) = a + b := by exact_mod_cast hc.symm
  have hcR : (c : ℝ) = a + b := by exact_mod_cast hc.symm
  have h_step_19706 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_step_25814 : (0 : ℝ) < b := by exact_mod_cast hb
  have hcpos : (0 : ℝ) < c := by rw [hcR]; linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hcop : IsCoprime (a : ℤ) (-(c : ℤ)) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
    exact ⟨u - v, -v, by rw [h_step_12891]; linear_combination huv⟩
  have aux_sym_398 : aux_sym_2598 (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) = ((a * b * c : ℕ) : ℤ) := by
    simp [aux_sym_2598, h_step_12891]
    try ring
  have aux_sym_8036 : aux_sym_2598 (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) ≠ 0 := by
    rw [aux_sym_398]; exact_mod_cast (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
  have hmax : auxDef_10087 (a : ℤ) (-(c : ℤ)) = c := by
    unfold auxDef_10087
    push_cast
    rw [abs_neg, abs_of_nonneg h_step_19706.le, abs_of_nonneg hcpos.le]
    exact max_eq_right (by rw [hcR]; linarith)
  have hLc : Real.log (aux_sym_9593 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) ≤ 1 := by
    have h0 : 0 ≤ aux_sym_9593 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]; norm_num
    · linarith [Real.log_le_sub_one_of_pos h, mvpoly_le_lem_124]
  have aux_sym_9176 : (0 : ℝ) ≤ (C 2 3 (40 * t + 39) : ℝ) := Nat.cast_nonneg _
  have h_step_53500 : (C 2 3 (40 * t + 39) : ℝ) * (1 + Real.log (aux_sym_9593 (X 0 * X 1 * (X 0 + X 1)))) ≤
      Real.log (auxDef_10087 (a : ℤ) (-(c : ℤ))) := by
    rw [hmax]
    have h2 : ((auxDef_11950 C t : ℕ) : ℝ) = 2 * (C 2 3 (40 * t + 39) : ℝ) + 8 * t + 10 := by
      simp [auxDef_11950]
    have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + Real.log (aux_sym_9593 (X 0 * X 1 * (X 0 + X 1) :
      MvPolynomial (Fin 2) ℤ)) ≤ 2 by linarith) aux_sym_9176]
  have hk : sqrtDef_29 2 3 (Real.sqrt 6) := Or.inr ⟨rfl, by norm_num⟩
  have main := hC 2 3 (40 * t + 39) le_rfl le_rfl (Real.sqrt 6) hk _ hX (a : ℤ) (-(c : ℤ)) hcop aux_sym_8036 h_step_53500
  rw [hmax, aux_sym_398, log_prod_eq_lem] at main
  have hβ : (1 : ℝ) / (((40 * t + 39 : ℕ) : ℝ) + 1) = 1 / ((t : ℝ) + 1) / 40 := by
    push_cast
    rw [div_div]
    congr 1
    ring
  rw [hβ] at main
  have h_step_3470 : (0 : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.mem_primeFactors.mp hp).1.ne_zero)
  rw [← Real.log_lt_log_iff hcpos (Real.rpow_pos_of_pos h_step_3470 _), Real.log_rpow h_step_3470]
  have h_step_14704 : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
  set L := Real.log (c : ℝ)
  set R := Real.log ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ)
  set e := 1 / ((t : ℝ) + 1) with he
  set s := Real.sqrt 6 with hs
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  have h_step_52984 : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h_step_26673 : 2.44 < s := by nlinarith
  have h_step_5310 : s < 2.45 := by nlinarith
  have main' : (3 - s - 2 * (e / 40)) * L < R := by
    have := main
    push_cast at this
    linarith
  have hθ : 0 < 3 - s := by linarith
  have aux_sym_7472 : 0 ≤ (3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20 := by
    nlinarith [mul_le_of_le_one_left hθ.le he1]
  have aux_sym_3898 : 0 ≤ e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) := by
    have : e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) =
        e * ((3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20) := by ring
    rw [this]
    exact mul_nonneg he0.le aux_sym_7472
  have h_step_17385 : 0 < 1 + e * (3 - s) := by positivity
  have key : (3 - s) * L < (1 + e * (3 - s)) * R := by
    nlinarith [mul_lt_mul_of_pos_left main' h_step_17385, mul_nonneg aux_sym_3898 h_step_14704]
  rw [div_add' _ _ _ hθ.ne', div_mul_eq_mul_div, lt_div_iff₀ hθ]
  linarith

end aux_sym_5167.AuxNs191
