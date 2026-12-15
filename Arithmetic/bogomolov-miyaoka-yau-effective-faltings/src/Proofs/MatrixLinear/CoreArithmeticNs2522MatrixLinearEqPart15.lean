import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520Part2

open ExplicitBounds ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : MatrixStruct42 ν → ℂ}

theorem matrix_linear_eq_lem_8396 [NeZero m] (h : ComplexAnalyticNs12 Ω) (hF : ComplexAnalyticNs112 Ω 1 F)
    (hl : ∀ l, coreArithmeticDef_124 ((m : ℤ) • l) F = F) (b : CoreArithmeticStruct10 ν m) :
    ∃ c : ℂ, IsSubmoduleIffPred22 b F = c • complex_analytic_prop_lem_48 1 (matrixDef_680 b) (matrixDef_518 Ω) := by
  have h₀ (l l') : coreArithmeticDef_124 (l + (m : ℤ) • l') F = coreArithmeticDef_124 l F := by
    conv_rhs => rw [← hl l', coreArithmeticDef_124, core_arithmetic_eq_lem_16262, smul_smul, ← matrix_linear_eq_lem_13108,
      ← two_mul, sum_prod_mem_lem_124, one_smul, add_comm]
  have h₁ : ComplexAnalyticNs112 Ω 1 (IsSubmoduleIffPred22 b F) :=
    Finset.sum_induction _ _ (fun _ _ => ComplexAnalyticNs112.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.complex_analytic_prop_lem_48 h _).smul _).smul _
  obtain ⟨u, hu⟩ := core_arithmetic_exists_lem_294 b
  have h₂ (l) :
    complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 l) (IsSubmoduleIffPred22 b F) = wittSubspaceDef_304 (l.1 ⬝ᵥ l.2 : ℤ) • wittSubspaceDef_304
    (2 * wittSubspaceDef_82 (matrixDef_680 b) (wittSubspaceDef_170 l)) • IsSubmoduleIffPred22 b F := by
    rw [IsSubmoduleIffPred22, sum_mem_lem_1808, ← core_arithmetic_prop_of_sum_lem_140 (fun c =>
      wittSubspaceDef_304 (-2 * wittSubspaceDef_82 (matrixDef_680 b) (wittSubspaceDef_170 c)) • coreArithmeticDef_124 c F)
        (fun c c' => by
      rw [h₀]
      congr 1
      refine core_arithmetic_eq_lem_5658 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_lem_17964, core_arithmetic_eq_lem_21946,
        ← core_arithmetic_eq_lem_12668, Int.cast_natCast, hu, core_arithmetic_eq_lem_18276]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [core_arithmetic_eq_lem_356, core_arithmetic_eq_lem_16262, smul_comm,
      smul_smul (wittSubspaceDef_304 (2 * _)), ← matrix_linear_eq_lem_13108, core_arithmetic_lt_lem_298, core_arithmetic_eq_lem_17964]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.complex_analytic_eq_lem_884 (h₁.complex_analytic_prop_lem_48 h (-matrixDef_680 b)) fun l => by
    have e := congrArg (complex_analytic_prop_lem_48 1 (-matrixDef_680 b)) (h₂ l)
    rw [complex_analytic_eq_lem_106, core_arithmetic_eq_lem_356, core_arithmetic_eq_lem_356,
      core_arithmetic_eq_lem_17550, smul_comm, ← inv_smul_eq_iff₀ (matrix_linear_ne_zero_lem_250 _)] at e
    rw [← e, complex_analytic_eq_lem_106, add_comm, smul_smul,
      core_arithmetic_eq_zero_lem_1002 (wittSubspaceDef_170 l), core_arithmetic_eq_lem_17940]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (matrix_linear_ne_zero_lem_250 _), ← matrix_linear_eq_lem_13108]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← core_arithmetic_eq_lem_356, ← hc, complex_analytic_eq_lem_106, core_arithmetic_eq_lem_17940,
    core_arithmetic_eq_zero_lem_100, add_neg_cancel, core_arithmetic_eq_lem_23008]
  simp [matrix_linear_ne_zero_lem_794]

omit [DecidableEq ν] in
theorem matrix_linear_eq_lem_6108 {a b : MatrixStruct42 ν} (ha : IsMatrixExistsPred50 a)
    (hb : IsMatrixExistsPred50 b) : ∃ q : ℚ, (wittSubspaceDef_82 a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := core_arithmetic_eq_lem_18276 l l'
  rw [← e, ← e', core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem matrix_linear_eq_lem_12716 {a : MatrixStruct42 ν} (ha : IsMatrixExistsPred50 a) {n : ℕ} (n₀ : n ≠ 0) :
    IsMatrixExistsPred50 ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem submodule_exists_lem_70 (t : ℂ) (r : ℕ) : wittSubspaceDef_304 t ^ r = wittSubspaceDef_304 (r * t) := by
  rw [wittSubspaceDef_304, wittSubspaceDef_304, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem matrix_linear_mem_lem_2670 (h : ComplexAnalyticNs12 Ω) {j : ℕ} (hF : ComplexAnalyticNs112 Ω 1 F) (hl : ∀ l,
    coreArithmeticDef_124 (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, wittSubspaceDef_304 q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsMatrixExistsPred50 a →
      κ * matrixDef_518 Ω a ∈ R)
    (unit : ∀ a, IsMatrixExistsPred50 a → ∃ l, ∃ z ∈ R, z * (κ * matrixDef_518 Ω (a + core_arithmetic_eq_lem_118 3 l)) = 1)
    (small : ∀ l, F (core_arithmetic_eq_lem_118 3 l) ∈ Q) {a : MatrixStruct42 ν} (ha : IsMatrixExistsPred50 a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : MatrixStruct42 ν} (ha : IsMatrixExistsPred50 a) (hb : IsMatrixExistsPred50 b) :
    wittSubspaceDef_304 (k * wittSubspaceDef_82 a b) ∈ R := by
    obtain ⟨q, e⟩ := matrix_linear_eq_lem_6108 ha hb
    simpa [e] using root (k * q)
  have e := congrFun (card_eq_of_sum_lem_8 (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _)
      (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_8396 h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (core_arithmetic_prop_lem_3350 b)
  have u : IsMatrixExistsPred50 (core_arithmetic_eq_lem_118 3 l) :=
    matrix_linear_eq_lem_12716 (core_arithmetic_prop_lem_2208 l) three_ne_zero
  have h₁ : IsSubmoduleIffPred22 b F (core_arithmetic_eq_lem_118 3 l) ∈ Q := by
    rw [IsSubmoduleIffPred22, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by
      simpa using phase (-2) (core_arithmetic_prop_lem_3350 b)
        (core_arithmetic_prop_lem_2208 _))
      (mul (by simpa using root ((coreArithmeticDef_2590 c).1 ⬝ᵥ (coreArithmeticDef_2590 c).2 : ℤ)) (mul (by
        simpa using phase 1 (core_arithmetic_prop_lem_2208 _) u) ?_))
    convert small (l + (3 : ℤ) • coreArithmeticDef_2590 c) using 2
    rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (core_arithmetic_prop_lem_3350 b) ha)
    (int _ (core_arithmetic_prop_lem_3338 ha (core_arithmetic_prop_lem_3350 b)))) hz)
    (phase (-1) (core_arithmetic_prop_lem_3350 b) u)) h₁ using 1
  have h₂ : wittSubspaceDef_304 ((-1 : ℤ) * wittSubspaceDef_82 (matrixDef_680 b) (core_arithmetic_eq_lem_118 3 l)) * wittSubspaceDef_304
    ((1 : ℝ) * wittSubspaceDef_82 (matrixDef_680 b) (core_arithmetic_eq_lem_118 3 l)) = 1 := by
    simp [← matrix_linear_eq_lem_13108, matrix_linear_ne_zero_lem_794]
  simp only [hc, Pi.smul_apply, smul_eq_mul, complex_analytic_prop_lem_48, add_comm _ (matrixDef_680 b),
    Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * wittSubspaceDef_304 (1 * wittSubspaceDef_82 (matrixDef_680 b) a) * matrixDef_518 Ω
    (matrixDef_680 b + a)) * (one + z * κ * matrixDef_518 Ω (matrixDef_680 b + core_arithmetic_eq_lem_118 3 l) *
    h₂)

end

theorem AbelianHeightsNs520.matrix_linear_mem_of_submodule_matrix_lem_2 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ}
    {G : MatrixStruct42 ν → ℂ}
    (hG : AbelianHeightsNs520 N Ω 1 G) (h : ComplexAnalyticNs12 Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ}
      {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, wittSubspaceDef_304 q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsMatrixExistsPred50 a →
      κ * matrixDef_518 Ω a ∈ R)
    (unit : ∀ a, IsMatrixExistsPred50 a → ∃ l, ∃ z ∈ R, z * (κ * matrixDef_518 Ω (a + core_arithmetic_eq_lem_118 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • core_arithmetic_eq_lem_118 (3 ^ i) l) ∈ P) {a : MatrixStruct42 ν}
      (ha : IsMatrixExistsPred50 a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ :=
    Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := matrix_linear_eq_lem_12716 ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : IsMatrixExistsPred50 (core_arithmetic_eq_lem_118 3 l₀) :=
    matrix_linear_eq_lem_12716 (core_arithmetic_prop_lem_2208 l₀) three_ne_zero
  have val {x} (hx : IsMatrixExistsPred50 x) :
    κ * complex_analytic_prop_lem_48 1 (core_arithmetic_eq_lem_118 3 l₀) (matrixDef_518 Ω) x ∈ R := by
    obtain ⟨q, e⟩ := matrix_linear_eq_lem_6108 c hx
    rw [complex_analytic_prop_lem_48, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (core_arithmetic_prop_lem_3338 hx c))
  have key := matrix_linear_mem_lem_2670 (j := k + k + 1) (Q := P) (F := fun x =>
    (κ * complex_analytic_prop_lem_48 1 (core_arithmetic_eq_lem_118 3 l₀) (matrixDef_518 Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x =>
      ?_) root three int unit (fun l => ?_)
    (core_arithmetic_prop_lem_2516 a' n)
  · obtain ⟨q, e⟩ := matrix_linear_eq_lem_6108 c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀),
      smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, complex_analytic_prop_lem_48, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one,
        ← matrix_linear_eq_lem_13108]
    simp [matrix_linear_ne_zero_lem_794]
  · obtain ⟨f, f₁, f₂⟩ := h.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 h (core_arithmetic_eq_lem_118 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.artin_galois_prop_lem_1672
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by
      fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, matrix_linear_eq_lem_10492, Prod.smul_fst, matrix_linear_eq_lem_13950, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, submodule_exists_lem_70, mul_mul_mul_comm, ← matrix_linear_eq_lem_13108, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • wittSubspaceDef_170 (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = wittSubspaceDef_170
      ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, core_arithmetic_eq_zero_lem_986, Int.cast_natCast,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [coreArithmeticDef_124, Pi.smul_apply, smul_eq_mul]
    rw [complex_analytic_prop_lem_48, smul_add, e, smul_add, complex_analytic_eq_lem_72 h,
      TorusFourierNs22.complex_analytic_prop_lem_48.eq_1 _ _ G, ← core_arithmetic_eq_lem_17550, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108,
      mul_left_comm κ, mul_pow, submodule_exists_lem_70,
      mul_left_comm (_ ^ r) (wittSubspaceDef_304 _), mul_assoc (wittSubspaceDef_304 _), ← mul_assoc, ← mul_assoc,
        ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, pow_succ, ← hn]
    congr 1
    refine core_arithmetic_eq_lem_5658 ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [core_arithmetic_eq_lem_118, core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946,
      core_arithmetic_eq_lem_18276, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem
      (val (matrix_linear_eq_lem_12716 (matrix_linear_eq_lem_12716 (core_arithmetic_prop_lem_2208 l) three_ne_zero) n₀)) r)
      ?_
    convert small (k + k + 1) l using 3
    rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end CoreArithmeticNs2522
