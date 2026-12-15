module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville154

@[expose] public section

open UniqueFactorizationMonoid

namespace PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436
variable {r m : ℕ}

def IsSubmoduleIffPred (r v : ℕ) : Fin (r ^ 2 + 1) := if h : v ≤ r ^ 2 then ⟨v, Nat.lt_succ_of_le h⟩ else 0
def matrix_linear_exists_of_poly_lem (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
def ex (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j
def poly_tot_deg_mem_of_mvpoly_lem (r m : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ :=
  ∏ l ∈ m.primeFactors with IsSubmoduleIffPred r (m.factorization l) = j, l ^ matrix_linear_exists_of_poly_lem r (m.factorization l)

theorem polynomial_rings_le_lem_380 (hr : 1 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j ∧ ex r j ≤ r ^ 2 := by
  unfold ex
  split_ifs with h
  · exact ⟨hr, Nat.le_self_pow two_ne_zero r⟩
  · exact ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), Nat.le_of_lt_succ j.2⟩

private theorem polynomial_rings_ne_zero_lem_262 {v : ℕ} (core_arithmetic_eq_lem_15176 : 0 < v) (h : v ≤ r ^ 2) : ex r (IsSubmoduleIffPred r v) = v ∧ matrix_linear_exists_of_poly_lem r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => core_arithmetic_eq_lem_15176.ne' (congrArg Fin.val e)
  simp only [ex, IsSubmoduleIffPred, matrix_linear_exists_of_poly_lem, h, ↓reduceDIte, ↓reduceIte, this, and_self]

private theorem polynomial_rings_le_lem_536 {v : ℕ} (h : r ^ 2 < v) : ex r (IsSubmoduleIffPred r v) = r ∧ matrix_linear_exists_of_poly_lem r v = v / r := by
  simp only [ex, IsSubmoduleIffPred, matrix_linear_exists_of_poly_lem, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

private theorem abs_le_lem_900 {v : ℕ} (core_arithmetic_eq_lem_15176 : 0 < v) : ex r (IsSubmoduleIffPred r v) * matrix_linear_exists_of_poly_lem r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(polynomial_rings_ne_zero_lem_262 core_arithmetic_eq_lem_15176 h).2, (polynomial_rings_ne_zero_lem_262 core_arithmetic_eq_lem_15176 h).1, mul_one]
  · rw [(polynomial_rings_le_lem_536 h).2, (polynomial_rings_le_lem_536 h).1]
    exact Nat.mul_div_le v r

private theorem polynomial_rings_le_lem_1734 (hr : 1 ≤ r) {v : ℕ} (core_arithmetic_eq_lem_15176 : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (IsSubmoduleIffPred r v) : ℝ) - 1) * matrix_linear_exists_of_poly_lem r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(polynomial_rings_ne_zero_lem_262 core_arithmetic_eq_lem_15176 h).2, (polynomial_rings_ne_zero_lem_262 core_arithmetic_eq_lem_15176 h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(polynomial_rings_le_lem_536 h).2, (polynomial_rings_le_lem_536 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

theorem polynomial_rings_lt_lem_98 (j : Fin (r ^ 2 + 1)) : 0 < poly_tot_deg_mem_of_mvpoly_lem r m j :=
  Finset.prod_pos fun _ hl => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _

private theorem supp_ne_zero_lem_4 {l : ℕ} (hl : l ∈ m.primeFactors) : 0 < m.factorization l :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)

theorem polynomial_rings_dvd_lem_24 (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : poly_tot_deg_mem_of_mvpoly_lem r m j ^ ex r j ∣ m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [poly_tot_deg_mem_of_mvpoly_lem, ← Finset.prod_pow]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.factorization l) fun l hl => ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  obtain ⟨hl', e⟩ := Finset.mem_filter.1 hl
  rw [← pow_mul, mul_comm, ← e]
  exact pow_dvd_pow _ (abs_le_lem_900 (supp_ne_zero_lem_4 hl'))

theorem coprime_ne_lem_6 (hr : 1 ≤ r) (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : poly_tot_deg_mem_of_mvpoly_lem r m j ∣ m :=
  (dvd_pow_self _ (Nat.ne_of_gt (polynomial_rings_le_lem_380 hr j).1)).trans (polynomial_rings_dvd_lem_24 hm j)

theorem coprime_eq_lem_16 {j j' : Fin (r ^ 2 + 1)} (h : j ≠ j') : Nat.Coprime (poly_tot_deg_mem_of_mvpoly_lem r m j) (poly_tot_deg_mem_of_mvpoly_lem r m j') := by
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
  obtain ⟨hl, e⟩ := Finset.mem_filter.1 hl
  obtain ⟨hl', e'⟩ := Finset.mem_filter.1 hl'
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hl) (Nat.prime_of_mem_primeFactors hl') ?_
  rintro rfl
  exact h (e.symm.trans e')

private theorem log_sum_mem_lem_12 (g : Fin (r ^ 2 + 1) → ℝ) : ∑ j, Real.log (poly_tot_deg_mem_of_mvpoly_lem r m j) * g j =
    ∑ l ∈ m.primeFactors, g (IsSubmoduleIffPred r (m.factorization l)) * matrix_linear_exists_of_poly_lem r (m.factorization l) * Real.log l := by
  rw [← Finset.sum_fiberwise m.primeFactors fun l => IsSubmoduleIffPred r (m.factorization l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [poly_tot_deg_mem_of_mvpoly_lem, Nat.cast_prod, Real.log_prod fun l hl => ?_, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2, Nat.cast_pow, Real.log_pow]
    ring
  · exact Nat.cast_ne_zero.2 (pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _).ne'

private theorem log_sum_mem_lem_6 (m : ℕ) : Real.log m = ∑ l ∈ m.primeFactors, m.factorization l * Real.log l :=
  Real.log_nat_eq_sum_factorization m

private theorem log_sum_le_lem_36 (m : ℕ) : Real.log (radical m : ℕ) = ∑ l ∈ m.primeFactors, Real.log l := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hl).ne']

theorem sum_le_lem_832 : ∑ j, Real.log (poly_tot_deg_mem_of_mvpoly_lem r m j) * ex r j ≤ Real.log m := by
  rw [log_sum_mem_lem_12, log_sum_mem_lem_6]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg l)
  exact_mod_cast abs_le_lem_900 (supp_ne_zero_lem_4 hl)

theorem log_sum_le_lem_148 (hr : 1 ≤ r) : Real.log m - Real.log (radical m : ℕ) - 2 / r * Real.log m ≤
    ∑ j, Real.log (poly_tot_deg_mem_of_mvpoly_lem r m j) * ((ex r j : ℝ) - 1) := by
  rw [log_sum_mem_lem_12, log_sum_le_lem_36, log_sum_mem_lem_6, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have := mul_le_mul_of_nonneg_right (polynomial_rings_le_lem_1734 hr (supp_ne_zero_lem_4 hl)) (Real.log_natCast_nonneg l)
  linarith

theorem log_eq_of_coprime_lem {m n : ℕ} (h : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℕ) = Real.log (radical m : ℕ) + Real.log (radical n : ℕ) := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.1 h), Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.2 (Nat.radical_pos m)).ne' (Nat.cast_pos.2 (Nat.radical_pos n)).ne']

end PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436
