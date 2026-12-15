module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
namespace PolynomialRingsNs784
open MvPolynomial

def coeffDegDef (a : ℝ) : BinaryPolynomial :=
  X 0 ^ 2 + C ((minpoly ℚ a).coeff 1) * X 0 * X 1 + C ((minpoly ℚ a).coeff 0) * X 1 ^ 2

theorem supp_deg_mem_lem_2 (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem linear_recurrence_eq_lem_288 (m n : Fin 2 →₀ ℕ) (h : m 0 + m 1 = n 0 + n 1) (h0 : m 0 = n 0) :
    m = n := by
  ext i
  fin_cases i
  · exact h0
  · simp only [Fin.mk_one, Fin.isValue]
    omega

theorem linear_recurrence_le_lem_30 (m : Fin 2 →₀ ℕ) (k : ℕ) (h : wt 1 m = 2 * k) : m 0 + m 1 = 2 * k := by
  simp only [wt, mul_one] at h
  exact_mod_cast h

theorem poly_le_lem_12 (m : Fin 2 →₀ ℕ) (k : ℕ) (h : wt 1 m ≤ 2 * k) : m 0 + m 1 ≤ 2 * k := by
  simp only [wt, mul_one] at h
  exact_mod_cast h

def polynomial_rings_eq_of_mvpoly_poly_lem_1040 : BinaryPolynomial →ₐ[ℚ] Polynomial ℚ := aeval ![Polynomial.X, 1]

theorem polynomial_rings_eq_lem_2890 (m : Fin 2 →₀ ℕ) (r : ℚ) :
    polynomial_rings_eq_of_mvpoly_poly_lem_1040 (monomial m r) = Polynomial.monomial (m 0) r := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1040, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem matrix_linear_mem_of_coeff_sum_lem_2 (S : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → ℚ) (d : ℕ)
    (hS : ∀ n ∈ S, n 0 + n 1 = d) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = d) :
    (∑ n ∈ S, Polynomial.monomial (n 0) (g n)).coeff (m 0) = if m ∈ S then g m else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h_le_hyp_5492
  · rw [Finset.sum_eq_single_of_mem m h_le_hyp_5492]
    · simp
    · intro n hn coeff_ne_zero_of_val_lem
      split_ifs with h0
      · exact absurd (linear_recurrence_eq_lem_288 n m (by rw [hS n hn, hm]) h0) coeff_ne_zero_of_val_lem
      · rfl
  · refine Finset.sum_eq_zero fun n hn => ?_
    split_ifs with h0
    · exact absurd (linear_recurrence_eq_lem_288 n m (by rw [hS n hn, hm]) h0 ▸ hn) h_le_hyp_5492
    · rfl

theorem supp_coeff_mem_of_mvpoly_poly_lem_144 (G : BinaryPolynomial) (d : ℕ) (hG : G.IsHomogeneous d) (m : Fin 2 →₀ ℕ)
    (hm : m 0 + m 1 = d) : (polynomial_rings_eq_of_mvpoly_poly_lem_1040 G).coeff (m 0) = G.coeff m := by
  conv_lhs => rw [G.as_sum, map_sum]
  simp only [polynomial_rings_eq_lem_2890]
  rw [matrix_linear_mem_of_coeff_sum_lem_2 G.support (fun n => G.coeff n) d _ m hm]
  · split_ifs with h
    · rfl
    · exact (notMem_support_iff.mp h).symm
  · intro n hn
    have := hG.degree_eq_sum_deg_support hn
    rw [← Finsupp.degree_apply, supp_deg_mem_lem_2] at this
    omega

theorem coeff_eq_lem_992 (f : BinaryPolynomial) (k : ℕ) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = 2 * k) :
    (core_arithmetic_eq_lem_258 f 1 (2 * k)).coeff (m 0) = f.coeff m := by
  unfold core_arithmetic_eq_lem_258
  rw [matrix_linear_mem_of_coeff_sum_lem_2 _ _ (2 * k) (fun n hn => linear_recurrence_le_lem_30 n k (Finset.mem_filter.mp hn).2)
    m hm]
  split_ifs with h
  · rfl
  · by_contra coeff_ne_zero_of_val_lem
    apply h
    refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr (Ne.symm coeff_ne_zero_of_val_lem), ?_⟩
    simp only [wt, mul_one]
    exact_mod_cast hm

theorem poly_nat_deg_le_lem_16 (f : BinaryPolynomial) (k : ℕ) : (core_arithmetic_eq_lem_258 f 1 (2 * k)).natDegree ≤ 2 * k := by
  unfold core_arithmetic_eq_lem_258
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  have := linear_recurrence_le_lem_30 n k (Finset.mem_filter.mp hn).2
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem poly_ne_zero_of_nat_deg_lem_2 (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) (i : ℕ) :
    ∀ Q : Polynomial ℚ, Q ≠ 0 → i ≤ (Q.map (algebraMap ℚ ℝ)).rootMultiplicity a →
      minpoly ℚ a ^ i ∣ Q := by
  have hint : IsIntegral ℚ a := minpoly.ne_zero_iff.mp (by intro h; simp [h] at ha)
  induction i with
  | zero => intro Q _ _; simp
  | succ i ih =>
    intro Q hQ hi
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval a Q = 0 := by
      have hpos : 0 < (Q.map (algebraMap ℚ ℝ)).rootMultiplicity a := by omega
      rw [Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hQ)] at hpos
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hpos
    obtain ⟨Q', rfl⟩ := minpoly.dvd ℚ a witt_subspace_prop_of_mvpoly_poly_lem_138
    have hQ' : Q' ≠ 0 := right_ne_zero_of_mul hQ
    have hsep : ((minpoly ℚ a).map (algebraMap ℚ ℝ)).Separable :=
      (minpoly.irreducible hint).separable.map
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable hsep a
    rw [Polynomial.map_mul, Polynomial.rootMultiplicity_mul
      (by rw [← Polynomial.map_mul]; exact Polynomial.map_ne_zero hQ)] at hi
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih Q' hQ' (by omega))

theorem poly_ne_zero_of_nat_deg_lem_4 (E : Polynomial ℚ) (a : ℝ) (k : ℕ)
    (ha : (minpoly ℚ a).natDegree = 2) (hE : E ≠ 0) (IsPolyCoeffNatDegLePred6 : E.natDegree ≤ 2 * k)
    (hm : (E.map (algebraMap ℚ ℝ)).rootMultiplicity a = k) :
    ∃ c : ℚ, c ≠ 0 ∧ E = Polynomial.C c * minpoly ℚ a ^ k := by
  obtain ⟨Q, rfl⟩ := poly_ne_zero_of_nat_deg_lem_2 a ha k E hE hm.ge
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hE
  have hp : minpoly ℚ a ^ k ≠ 0 := left_ne_zero_of_mul hE
  rw [Polynomial.natDegree_mul hp hQ, Polynomial.natDegree_pow, ha] at IsPolyCoeffNatDegLePred6
  have h0 : Q.natDegree = 0 := by omega
  refine ⟨Q.coeff 0, ?_, ?_⟩
  · intro h
    apply hQ
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero]
  · rw [mul_comm, ← Polynomial.eq_C_of_natDegree_eq_zero h0]

theorem linear_recurrence_eq_of_nat_deg_lem (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) :
    polynomial_rings_eq_of_mvpoly_poly_lem_1040 (coeffDegDef a) = minpoly ℚ a := by
  have hint : IsIntegral ℚ a := minpoly.ne_zero_iff.mp (by intro h; simp [h] at ha)
  have h_step_hyp_18768 : (minpoly ℚ a).Monic := minpoly.monic hint
  conv_rhs => rw [h_step_hyp_18768.as_sum, ha]
  simp [coeffDegDef, polynomial_rings_eq_of_mvpoly_poly_lem_1040, Finset.sum_range_succ]
  ring

theorem nat_deg_tot_deg_exists_lem (a : ℝ) : (coeffDegDef a).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow _ _).add ((isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X _ _))).add
    (isHomogeneous_C_mul_X_pow _ _ _)

theorem tot_deg_exists_of_nat_deg_lem (f : BinaryPolynomial) (k : ℕ) (a : ℝ) (hk : 1 ≤ k) (htop : CoreArithmeticNs54 f 1 (2 * k))
    (ha : (minpoly ℚ a).natDegree = 2) (hm : sumDef_10 f 1 (2 * k) a = k) :
    ∃ (c : ℚ) (R : BinaryPolynomial), c ≠ 0 ∧ R.totalDegree < 2 * k ∧ f = C c * coeffDegDef a ^ k + R := by
  have h_step_hyp_4904 : core_arithmetic_eq_lem_258 f 1 (2 * k) ≠ 0 := by
    obtain ⟨m, hm, hw⟩ := htop.2
    intro h
    have := coeff_eq_lem_992 f k m (linear_recurrence_le_lem_30 m k hw)
    rw [h, Polynomial.coeff_zero] at this
    exact (mem_support_iff.mp hm) this.symm
  obtain ⟨c, hc, h_closed_hyp_24⟩ := poly_ne_zero_of_nat_deg_lem_4 _ a k ha h_step_hyp_4904 (poly_nat_deg_le_lem_16 f k) hm
  refine ⟨c, f - C c * coeffDegDef a ^ k, hc, ?_, by ring⟩
  have hF : (C c * coeffDegDef a ^ k : BinaryPolynomial).IsHomogeneous (2 * k) :=
    ((nat_deg_tot_deg_exists_lem a).pow k).C_mul c
  have h_eq_hyp_4166 : polynomial_rings_eq_of_mvpoly_poly_lem_1040 (C c * coeffDegDef a ^ k) = core_arithmetic_eq_lem_258 f 1 (2 * k) := by
    rw [map_mul, map_pow, linear_recurrence_eq_of_nat_deg_lem a ha, h_closed_hyp_24]
    simp [polynomial_rings_eq_of_mvpoly_poly_lem_1040]
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, (f - C c * coeffDegDef a ^ k).coeff m ≠ 0 → m 0 + m 1 < 2 * k := by
    intro m hm'
    rw [coeff_sub] at hm'
    by_contra hlt
    rcases (not_lt.mp hlt).lt_or_eq with hgt | heq
    · apply hm'
      have h1 : f.coeff m = 0 := by
        by_contra h
        have := poly_le_lem_12 m k (htop.1 m (mem_support_iff.mpr h))
        omega
      have h2 : (C c * coeffDegDef a ^ k : BinaryPolynomial).coeff m = 0 :=
        hF.coeff_eq_zero (by rw [supp_deg_mem_lem_2]; omega)
      rw [h1, h2, sub_zero]
    · apply hm'
      rw [← supp_coeff_mem_of_mvpoly_poly_lem_144 _ (2 * k) hF m heq.symm, h_eq_hyp_4166, coeff_eq_lem_992 f k m heq.symm, sub_self]
  rw [totalDegree, Finset.sup_lt_iff (by rw [bot_eq_zero]; omega)]
  intro m hm'
  have := hcoeff m (mem_support_iff.mp hm')
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

end PolynomialRingsNs784
end Arithmetic2.Deduction.BinaryValues
