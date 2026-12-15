import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : V ν → ℂ}

theorem matrix_linear_eq_lem_8396 [NeZero m] (h : MatrixLinearNs1282 Ω) (hF : ComplexAnalyticNs154 Ω 1 F) (hl : ∀ l, S ((m : ℤ) • l) F = F) (b : MatrixLinearNs1568 ν m) :
    ∃ c : ℂ, P b F = c • mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) := by
  have h₀ (l l') : S (l + (m : ℤ) • l') F = S l F := by
    conv_rhs => rw [← hl l', S, matrix_linear_eq_lem_8520, smul_smul, ← artin_galois_eq_lem_10166, ← two_mul, sum_prod_mem_lem_78, one_smul, add_comm]
  have h₁ : ComplexAnalyticNs154 Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => ComplexAnalyticNs154.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.mvpoly_poly_eq_lem_4 h _).smul _).smul _
  obtain ⟨u, hu⟩ := matrix_linear_exists_lem_1284 b
  have h₂ (l) : mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem l)) • P b F := by
    rw [P, sum_mem_lem_1646, ← matrix_linear_prop_of_sum_lem_120 (fun c => ex (-2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem c)) • S c F) (fun c c' => by
      rw [h₀]
      congr 1
      refine complex_analytic_exists_lem_2 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_lem_9632, matrix_linear_eq_lem_7888, ← matrix_linear_eq_lem_5380, Int.cast_natCast, hu, matrix_linear_eq_lem_4696]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_mem_lem_46, matrix_linear_eq_lem_8520, smul_comm, smul_smul (ex (2 * _)), ← artin_galois_eq_lem_10166, matrix_linear_lt_lem_124, matrix_linear_eq_lem_9632]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.convex_measure_mem_lem_14 (h₁.mvpoly_poly_eq_lem_4 h (-IsConvexMeasureExistsPred2 b)) fun l => by
    have e := congrArg (mvpoly_poly_eq_lem_4 1 (-IsConvexMeasureExistsPred2 b)) (h₂ l)
    rw [core_arithmetic_eq_of_matrix_lem_796, sum_mem_lem_46, sum_mem_lem_46, artin_galois_ne_zero_lem_124, smul_comm, ← inv_smul_eq_iff₀ (torus_fourier_ne_zero_lem_4 _)] at e
    rw [← e, core_arithmetic_eq_of_matrix_lem_796, add_comm, smul_smul, matrix_linear_eq_zero_lem_214 (polynomial_rings_ne_zero_of_matrix_abs_lem l), matrix_linear_eq_lem_13944]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (torus_fourier_ne_zero_lem_4 _), ← artin_galois_eq_lem_10166]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← sum_mem_lem_46, ← hc, core_arithmetic_eq_of_matrix_lem_796, matrix_linear_eq_lem_13944, matrix_linear_eq_zero_lem_1256, add_neg_cancel, matrix_linear_eq_zero_lem_934]
  simp [torus_fourier_ne_zero_lem]

omit [DecidableEq ν] in
theorem matrix_linear_eq_lem_7506 {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ∃ q : ℚ, (sym a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := matrix_linear_eq_lem_4696 l l'
  rw [← e, ← e', matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem matrix_linear_eq_lem_12716 {a : V ν} (ha : IsRat a) {n : ℕ} (n₀ : n ≠ 0) : IsRat ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem matrix_linear_ne_zero_lem_140 (t : ℂ) (r : ℕ) : ex t ^ r = ex (r * t) := by
  rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem matrix_linear_mem_lem_2670 (h : MatrixLinearNs1282 Ω) {j : ℕ} (hF : ComplexAnalyticNs154 Ω 1 F) (hl : ∀ l, S (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * CoreArithmeticNs1748 Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * CoreArithmeticNs1748 Ω (a + core_arithmetic_eq_lem_118 3 l)) = 1)
    (small : ∀ l, F (core_arithmetic_eq_lem_118 3 l) ∈ Q) {a : V ν} (ha : IsRat a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ex (k * sym a b) ∈ R := by
    obtain ⟨q, e⟩ := matrix_linear_eq_lem_7506 ha hb
    simpa [e] using root (k * q)
  have e := congrFun (card_eq_zero_of_sum_lem (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _) (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_8396 h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (matrix_linear_exists_lem_354 b)
  have u : IsRat (core_arithmetic_eq_lem_118 3 l) := matrix_linear_eq_lem_12716 (matrix_linear_eq_lem_1662 l) three_ne_zero
  have h₁ : P b F (core_arithmetic_eq_lem_118 3 l) ∈ Q := by
    rw [P, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by simpa using phase (-2) (matrix_linear_exists_lem_354 b) (matrix_linear_eq_lem_1662 _))
      (mul (by simpa using root ((up c).1 ⬝ᵥ (up c).2 : ℤ)) (mul (by simpa using phase 1 (matrix_linear_eq_lem_1662 _) u) ?_))
    convert small (l + (3 : ℤ) • up c) using 2
    rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (matrix_linear_exists_lem_354 b) ha) (int _ (matrix_linear_eq_lem_1376 ha (matrix_linear_exists_lem_354 b)))) hz)
    (phase (-1) (matrix_linear_exists_lem_354 b) u)) h₁ using 1
  have h₂ : ex ((-1 : ℤ) * sym (IsConvexMeasureExistsPred2 b) (core_arithmetic_eq_lem_118 3 l)) * ex ((1 : ℝ) * sym (IsConvexMeasureExistsPred2 b) (core_arithmetic_eq_lem_118 3 l)) = 1 := by
    simp [← artin_galois_eq_lem_10166, torus_fourier_ne_zero_lem]
  simp only [hc, Pi.smul_apply, smul_eq_mul, mvpoly_poly_eq_lem_4, add_comm _ (IsConvexMeasureExistsPred2 b), Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * ex (1 * sym (IsConvexMeasureExistsPred2 b) a) * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b + a)) * (one + z * κ * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b + core_arithmetic_eq_lem_118 3 l) * h₂)

end

theorem AbelianHeightsNs520.matrix_linear_mem_of_submodule_matrix_lem_2 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ} {G : V ν → ℂ}
    (hG : AbelianHeightsNs520 N Ω 1 G) (h : MatrixLinearNs1282 Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ} {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * CoreArithmeticNs1748 Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * CoreArithmeticNs1748 Ω (a + core_arithmetic_eq_lem_118 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • core_arithmetic_eq_lem_118 (3 ^ i) l) ∈ P) {a : V ν} (ha : IsRat a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := matrix_linear_eq_lem_12716 ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : IsRat (core_arithmetic_eq_lem_118 3 l₀) := matrix_linear_eq_lem_12716 (matrix_linear_eq_lem_1662 l₀) three_ne_zero
  have val {x} (hx : IsRat x) : κ * mvpoly_poly_eq_lem_4 1 (core_arithmetic_eq_lem_118 3 l₀) (CoreArithmeticNs1748 Ω) x ∈ R := by
    obtain ⟨q, e⟩ := matrix_linear_eq_lem_7506 c hx
    rw [mvpoly_poly_eq_lem_4, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (matrix_linear_eq_lem_1376 hx c))
  have key := matrix_linear_mem_lem_2670 (j := k + k + 1) (Q := P) (F := fun x => (κ * mvpoly_poly_eq_lem_4 1 (core_arithmetic_eq_lem_118 3 l₀) (CoreArithmeticNs1748 Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x => ?_) root three int unit (fun l => ?_)
    (convex_measure_prop_of_zmod_lem_308 a' n)
  · obtain ⟨q, e⟩ := matrix_linear_eq_lem_7506 c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, mvpoly_poly_eq_lem_4, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one, ← artin_galois_eq_lem_10166]
    simp [torus_fourier_ne_zero_lem]
  · obtain ⟨f, f₁, f₂⟩ := h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h (core_arithmetic_eq_lem_118 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.artin_galois_prop_lem_1672
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, matrix_linear_eq_lem_5394, Prod.smul_fst, matrix_linear_eq_lem_558, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, matrix_linear_ne_zero_lem_140, mul_mul_mul_comm, ← artin_galois_eq_lem_10166, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = polynomial_rings_ne_zero_of_matrix_abs_lem ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, matrix_linear_eq_zero_lem_1018, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [S, Pi.smul_apply, smul_eq_mul]
    rw [mvpoly_poly_eq_lem_4, smul_add, e, smul_add, complex_analytic_eq_lem_326 h, mvpoly_poly_eq_lem_4.eq_1 _ _ G, ← artin_galois_ne_zero_lem_124, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, mul_left_comm κ, mul_pow, matrix_linear_ne_zero_lem_140,
      mul_left_comm (_ ^ r) (ex _), mul_assoc (ex _), ← mul_assoc, ← mul_assoc, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, pow_succ, ← hn]
    congr 1
    refine complex_analytic_exists_lem_2 ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [core_arithmetic_eq_lem_118, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888, matrix_linear_eq_lem_4696, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem (val (matrix_linear_eq_lem_12716 (matrix_linear_eq_lem_12716 (matrix_linear_eq_lem_1662 l) three_ne_zero) n₀)) r) ?_
    convert small (k + k + 1) l using 3
    rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end CoreArithmeticNs2522
