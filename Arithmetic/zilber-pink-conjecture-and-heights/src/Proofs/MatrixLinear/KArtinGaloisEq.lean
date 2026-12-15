import Proofs.ComplexAnalytic.KMatrixLinearNs92

namespace CoreArithmeticNs1168.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

namespace PolynomialRingsNs1402

theorem artin_galois_eq_lem_10166 (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, exp_add]

theorem torus_fourier_ne_zero_lem : ex 0 = 1 := by simp [ex]

theorem torus_fourier_ne_zero_lem_4 (t : ℂ) : ex t ≠ 0 := exp_ne_zero _

theorem artin_galois_ne_zero_lem_124 (k : ℤ) : ex k = (-1) ^ k := by rw [ex, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem complex_analytic_exists_lem_2 {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : ex s = ex t := by
  rw [h, artin_galois_eq_lem_10166, show (2 * k : ℂ) = (2 * k : ℤ) by push_cast; rfl, artin_galois_ne_zero_lem_124, _root_.zpow_mul]
  simp

theorem matrix_linear_eq_lem_9814 (r : ℚ) : IsAlgebraic ℚ (ex r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [ex, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num * (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ), ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : V n) (l l' : (n → ℤ) × (n → ℤ))

theorem matrix_linear_eq_lem_10454 : sym (a + b) c = sym a c + sym b c := by simp [sym]; ring
theorem matrix_linear_eq_lem_9632 : sym a (b + c) = sym a b + sym a c := by simp [sym]; ring
theorem matrix_linear_eq_lem_5380 (t : ℝ) : sym (t • a) b = t * sym a b := by simp [sym]; ring
theorem matrix_linear_eq_lem_7888 (t : ℝ) : sym a (t • b) = t * sym a b := by simp [sym]; ring
theorem matrix_linear_eq_lem_13944 : sym (-a) b = -sym a b := by simp [sym]; ring
theorem matrix_linear_eq_zero_lem_214 : sym a b = -sym b a := by simp [sym, dotProduct_comm]
theorem matrix_linear_eq_zero_lem_1256 : sym a a = 0 := by simp [sym, dotProduct_comm]

theorem matrix_linear_eq_lem_4696 : sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) (polynomial_rings_ne_zero_of_matrix_abs_lem l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [sym, polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct]

omit [Fintype n] in
theorem matrix_linear_lt_lem_124 : polynomial_rings_ne_zero_of_matrix_abs_lem (l + l') = polynomial_rings_ne_zero_of_matrix_abs_lem l + polynomial_rings_ne_zero_of_matrix_abs_lem l' := by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]

omit [Fintype n] in
theorem matrix_linear_eq_zero_lem_1018 (k : ℤ) : polynomial_rings_ne_zero_of_matrix_abs_lem (k • l) = (k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l := by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]

omit [Fintype n] in
theorem matrix_linear_eq_zero_lem_854 : polynomial_rings_ne_zero_of_matrix_abs_lem (0 : (n → ℤ) × (n → ℤ)) = 0 := by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]

theorem matrix_linear_eq_zero_lem_934 (F : V n → ℂ) : mvpoly_poly_eq_lem_4 1 0 F = F := by funext a; simp [mvpoly_poly_eq_lem_4, sym, ex]

theorem sum_mem_lem_46 (z : ℂ) (F : V n → ℂ) : mvpoly_poly_eq_lem_4 1 a (z • F) = z • mvpoly_poly_eq_lem_4 1 a F := by
  funext a; simp [mvpoly_poly_eq_lem_4]; ring

theorem sum_mem_lem_1646 {ι : Type} (s : Finset ι) (F : ι → V n → ℂ) :
    mvpoly_poly_eq_lem_4 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, mvpoly_poly_eq_lem_4 1 a (F i) := by
  funext a; simp [mvpoly_poly_eq_lem_4, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : V n}

theorem matrix_linear_eq_lem_1662 (l : (n → ℤ) × (n → ℤ)) : IsRat (polynomial_rings_ne_zero_of_matrix_abs_lem l) := ⟨1, l, one_ne_zero, by simp⟩

theorem matrix_linear_eq_lem_1376 (ha : IsRat a) (hb : IsRat b) : IsRat (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_zero_lem_1018, ← h₂, ← h₄]
  push_cast
  module

theorem convex_measure_prop_of_zmod_lem_308 (ha : IsRat a) (k : ℤ) : IsRat ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [matrix_linear_eq_zero_lem_1018, ← h₂, smul_comm]⟩

def up (b : MatrixLinearNs1568 n m) : (n → ℤ) × (n → ℤ) := (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

theorem witt_eq_of_prime_lem_20 (b : MatrixLinearNs1568 n m) : IsConvexMeasureExistsPred2 b = (m : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem (up b) := by
  ext <;> simp [IsConvexMeasureExistsPred2, polynomial_rings_ne_zero_of_matrix_abs_lem, up, div_eq_inv_mul]

theorem matrix_linear_exists_lem_1284 (b : MatrixLinearNs1568 n m) : ∃ l, (m : ℝ) • IsConvexMeasureExistsPred2 b = polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, matrix_linear_eq_zero_lem_854]⟩
  · exact ⟨up b, by rw [witt_eq_of_prime_lem_20, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem matrix_linear_exists_lem_354 (b : MatrixLinearNs1568 n m) : IsRat (IsConvexMeasureExistsPred2 b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by rw [witt_eq_of_prime_lem_20]; simp [h, matrix_linear_eq_zero_lem_854]⟩
  · exact (matrix_linear_exists_lem_1284 b).elim fun l hl => ⟨m, l, h, hl⟩

theorem zmodZmodDef [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : MatrixLinearNs1568 n m, ∀ c, ∃ l', up c + l = up (c + r) + (m : ℤ) • l' := by
  have k : ∀ z : ℤ, ∃ r : Fin m, ∀ c : Fin m, ∃ y : ℤ,
      (c : ℕ) + z = ((c + r : Fin m) : ℕ) + m * y := fun z => by
    have h : (0 : ℤ) < m := Int.natCast_pos.2 (NeZero.pos m)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z h.ne')
    refine ⟨⟨r, by have := Int.emod_lt_of_pos z h; omega⟩, fun c => ⟨z / m + (c + r) / m, ?_⟩⟩
    rw [Fin.val_add]
    push_cast
    linear_combination -Int.emod_add_mul_ediv z m - Int.emod_add_mul_ediv (c + r) m + hr
  choose r y h using k
  exact ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), fun c =>
    ⟨(fun i => y (l.1 i) (c.1 i), fun i => y (l.2 i) (c.2 i)),
      Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)⟩⟩

end

theorem matrix_linear_prop_of_sum_lem_120 [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : MatrixLinearNs1568 n m, φ (up c + l) = ∑ c : MatrixLinearNs1568 n m, φ (up c) := by
  obtain ⟨r, hr⟩ := zmodZmodDef (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : MatrixLinearNs1568 n m => φ (up c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem matrix_linear_prop_lem_2254 {a b : V n} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsAlgebraic ℚ (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := matrix_linear_eq_lem_4696 l l'
  rw [← h₂, ← h₄, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have ideal_zmod_eventually_lem : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert matrix_linear_eq_lem_9814 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem matrix_linear_eq_zero_lem_1342 [NeZero m] {c : MatrixLinearNs1568 n m} (hc : c ≠ 0) :
    ∑ b : MatrixLinearNs1568 n m, ex (-2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem (up c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) (polynomial_rings_ne_zero_of_matrix_abs_lem (up c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by rw [matrix_linear_eq_lem_4696]; simp [up]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by rw [matrix_linear_eq_lem_4696]; simp [up]⟩
  have k := matrix_linear_prop_of_sum_lem_120 (m := m) (fun l => ex (-2 * sym ((m : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l) (polynomial_rings_ne_zero_of_matrix_abs_lem (up c))))
    (fun l l' => complex_analytic_exists_lem_2 (-(l'.1 ⬝ᵥ (up c).2 - l'.2 ⬝ᵥ (up c).1)) (by
      rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, smul_add, Int.cast_natCast, inv_smul_smul₀ m0, matrix_linear_eq_lem_10454, matrix_linear_eq_lem_4696]
      push_cast
      ring)) l
  simp only [matrix_linear_lt_lem_124, smul_add, matrix_linear_eq_lem_10454, ofReal_add, mul_add, artin_galois_eq_lem_10166, ← Finset.sum_mul,
    ← witt_eq_of_prime_lem_20] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [matrix_linear_eq_lem_5380, x₁, ex, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def S (l : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) : V n → ℂ :=
  ex (l.1 ⬝ᵥ l.2 : ℤ) • mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l) F

theorem matrix_linear_eq_lem_8520 (l l' : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) :
    mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l) (S l' F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • S (l' + l) F := by
  rw [S, S, sum_mem_lem_46, core_arithmetic_eq_of_matrix_lem_796, smul_smul, smul_smul, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, matrix_linear_lt_lem_124, add_comm (polynomial_rings_ne_zero_of_matrix_abs_lem l),
    matrix_linear_eq_lem_4696]
  congr 1
  refine complex_analytic_exists_lem_2 (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem matrix_linear_eq_lem_2882 (hm : Even m) (hl : ∀ l, mvpoly_poly_eq_lem_4 1 ((m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : S (l + (m : ℤ) • l') F = S l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [S, ← hl l', core_arithmetic_eq_of_matrix_lem_796, smul_smul, ← artin_galois_eq_lem_10166]
  rw [S, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, Int.cast_natCast, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_4696]
  congr 1
  refine complex_analytic_exists_lem_2 (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def P (b : MatrixLinearNs1568 n m) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : MatrixLinearNs1568 n m, ex (-2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem (up c))) • S (up c) F

theorem card_eq_zero_of_sum_lem [NeZero m] : ∑ b : MatrixLinearNs1568 n m, P b F = (Fintype.card (MatrixLinearNs1568 n m) : ℂ) • F := by
  simp only [P]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, matrix_linear_eq_zero_lem_1342 hc, zero_smul]) (by simp)]
  have : up (0 : MatrixLinearNs1568 n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, S, matrix_linear_eq_zero_lem_854, matrix_linear_eq_zero_lem_934, sym, torus_fourier_ne_zero_lem]

theorem matrix_linear_eq_lem_6592 [NeZero m] (h : MatrixLinearNs1282 Ω) (hm : Even m) (hF : ComplexAnalyticNs154 Ω 1 F)
    (hl : ∀ l, mvpoly_poly_eq_lem_4 1 ((m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F) (b : MatrixLinearNs1568 n m) :
    ∃ c : ℂ, P b F = c • mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) := by
  have h₁ : ComplexAnalyticNs154 Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => ComplexAnalyticNs154.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.mvpoly_poly_eq_lem_4 h _).smul _).smul _
  obtain ⟨u, hu⟩ := matrix_linear_exists_lem_1284 b
  have h₂ : ∀ l, mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem l)) • P b F := by
    intro l
    rw [P, sum_mem_lem_1646, ← matrix_linear_prop_of_sum_lem_120 (fun c => ex (-2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem c)) • S c F) (fun c c' => by
      rw [matrix_linear_eq_lem_2882 hm hl]
      congr 1
      refine complex_analytic_exists_lem_2 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_lem_9632, matrix_linear_eq_lem_7888, ← matrix_linear_eq_lem_5380, Int.cast_natCast, hu,
        matrix_linear_eq_lem_4696]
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

section
variable (h : MatrixLinearNs1282 Ω) (h' : MatrixLinearNs1282 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
  (hM : ∀ a, convex_measure_exists_lem_240 Ω' (T a) = M *ᵥ convex_measure_exists_lem_240 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)

include h h' hM hs in
theorem matrix_linear_eq_lem_1250 : ComplexAnalyticNs154 Ω 1 fun a => CoreArithmeticNs1748 Ω' (T a) := by
  simpa using ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem h (α := Unit) (k := 1) (l := fun _ => 1) (fun _ => h') (fun _ => h'.artin_galois_prop_lem_1672)
    (fun _ => T) (fun _ => M) (fun _ => hM) (by simpa using hs)

include h' hs in
theorem inj_ne_zero_lem : (fun a => CoreArithmeticNs1748 Ω' (T a)) ≠ 0 := fun e => h'.complex_analytic_ne_zero_lem_26 (funext fun y => by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  obtain ⟨a, rfl⟩ := LinearMap.injective_iff_surjective.1 this y
  exact congrFun e a)

include h' hs in
theorem matrix_linear_eq_lem_1612 {u : V n} {l l' : (n → ℤ) × (n → ℤ)} (e : T u = polynomial_rings_ne_zero_of_matrix_abs_lem l + (2 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l') :
    (mvpoly_poly_eq_lem_4 1 u fun a => CoreArithmeticNs1748 Ω' (T a)) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • fun a => CoreArithmeticNs1748 Ω' (T a) := by
  funext a
  have k := congrFun (h'.complex_analytic_eq_lem_544 (l + (2 : ℤ) • l')) (T a)
  rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, Int.cast_ofNat, ← e, mvpoly_poly_eq_lem_4, hs, ← map_add, ← artin_galois_ne_zero_lem_124,
    complex_analytic_exists_lem_2 (s := ((l + (2 : ℤ) • l').1 ⬝ᵥ _ : ℤ)) (t := (l.1 ⬝ᵥ l.2 : ℤ))
      (l.1 ⬝ᵥ l'.2 + l'.1 ⬝ᵥ l.2 + 2 * (l'.1 ⬝ᵥ l'.2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add,
        Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring), artin_galois_ne_zero_lem_124] at k
  exact k

end

end PolynomialRingsNs1402

open PolynomialRingsNs1402

theorem MatrixLinearNs1282.submodule_abs_le_of_matrix_lem (h : MatrixLinearNs1282 Ω) (hm : Even m) (h0 : m ≠ 0) (hF : ComplexAnalyticNs154 Ω 1 F)
    (hl : ∀ l, mvpoly_poly_eq_lem_4 1 ((m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F) :
    ∃ c : MatrixLinearNs1568 n m → ℂ, F = ∑ b, c b • mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) := by
  have := NeZero.mk h0
  choose c hc using matrix_linear_eq_lem_6592 h hm hF hl
  have k : (Fintype.card (MatrixLinearNs1568 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (MatrixLinearNs1568 n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, card_eq_zero_of_sum_lem, inv_smul_smul₀ k]

theorem MatrixLinearNs1282.matrix_linear_prop_lem_1610 (h : MatrixLinearNs1282 Ω) (h0 : m ≠ 0) (hF : ComplexAnalyticNs154 Ω 1 F) (hn : F ≠ 0)
    (hl : ∀ l, mvpoly_poly_eq_lem_4 1 ((m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) F = F) (ha : MatrixLinearNs1672 F) : MatrixLinearNs1672 (CoreArithmeticNs1748 Ω) := by
  have := NeZero.mk (mul_ne_zero two_ne_zero h0)
  have k : (Fintype.card (MatrixLinearNs1568 n (2 * m)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((card_eq_zero_of_sum_lem (m := 2 * m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_6592 h (even_two_mul m) hF (fun l => by
    convert hl ((2 : ℤ) • l) using 2
    rw [matrix_linear_eq_zero_lem_1018, smul_smul, mul_comm]
    simp) b
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  obtain ⟨d, hd⟩ := ha
  refine ⟨d / c, fun a r => ?_⟩
  have r₁ : IsRat (a - IsConvexMeasureExistsPred2 b) := by
    simpa [sub_eq_add_neg] using matrix_linear_eq_lem_1376 r (convex_measure_prop_of_zmod_lem_308 (matrix_linear_exists_lem_354 b) (-1))
  choose x x₁ x₂ using fun l : MatrixLinearNs1568 n (2 * m) => hd _ (matrix_linear_eq_lem_1376 r₁ (matrix_linear_eq_lem_1662 (up l)))
  have e := congrFun hc (a - IsConvexMeasureExistsPred2 b)
  simp only [P, S, mvpoly_poly_eq_lem_4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x₂, sub_add_cancel] at e
  refine ⟨(∑ l : MatrixLinearNs1568 n (2 * m), ex (-2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem (up l))) * (ex ((up l).1 ⬝ᵥ (up l).2 : ℤ) *
    (ex ((1 : ℝ) * sym (polynomial_rings_ne_zero_of_matrix_abs_lem (up l)) (a - IsConvexMeasureExistsPred2 b)) * x l))) / ex ((1 : ℝ) * sym (IsConvexMeasureExistsPred2 b) (a - IsConvexMeasureExistsPred2 b)), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    refine IsAlgebraic.mul (Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero
      fun l _ => IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (x₁ l)))) (IsAlgebraic.inv ?_)
    · simpa using matrix_linear_prop_lem_2254 (matrix_linear_exists_lem_354 b) (matrix_linear_eq_lem_1662 _) (-2)
    · simpa only [Rat.cast_intCast] using matrix_linear_eq_lem_9814 ((up l).1 ⬝ᵥ (up l).2 : ℤ)
    · simpa using matrix_linear_prop_lem_2254 (matrix_linear_eq_lem_1662 _) r₁ 1
    · simpa using matrix_linear_prop_lem_2254 (matrix_linear_exists_lem_354 b) r₁ 1
  · rw [div_mul_div_comm, eq_div_iff (mul_ne_zero c0 (torus_fourier_ne_zero_lem_4 _)), mul_comm, mul_assoc, ← e,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

theorem MatrixLinearNs1282.matrix_linear_prop_of_matrix_lem_286 (h : MatrixLinearNs1282 Ω) (h' : MatrixLinearNs1282 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, convex_measure_exists_lem_240 Ω' (T a) = M *ᵥ convex_measure_exists_lem_240 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ a, IsRat a → IsRat (T a)) (ha : MatrixLinearNs1672 (CoreArithmeticNs1748 Ω')) : MatrixLinearNs1672 (CoreArithmeticNs1748 Ω) := by
  obtain ⟨s, hs'⟩ := Module.Finite.fg_top (R := ℤ) (M := (n → ℤ) × (n → ℤ))
  choose D u D₀ hD using fun l => hT _ (matrix_linear_eq_lem_1662 l)
  have key : ∀ l, ∃ l', ((∏ i ∈ s, D i : ℕ) : ℝ) • T (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l' := fun l => by
    have : l ∈ Submodule.span ℤ (s : Set _) := hs' ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem D hx
      exact ⟨(k : ℤ) • u x, by rw [hk, matrix_linear_eq_zero_lem_1018, ← hD, smul_smul, mul_comm]; simp⟩
    | zero => exact ⟨0, by simp [matrix_linear_eq_zero_lem_854]⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [matrix_linear_lt_lem_124, matrix_linear_lt_lem_124, map_add, smul_add, hx, hy]⟩
    | smul k x _ hx =>
      obtain ⟨x', hx⟩ := hx
      exact ⟨k • x', by rw [matrix_linear_eq_zero_lem_1018, matrix_linear_eq_zero_lem_1018, map_smul, smul_comm, hx]⟩
  refine h.matrix_linear_prop_lem_1610 (m := 2 * ∏ i ∈ s, D i)
    (mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => D₀ i)) (matrix_linear_eq_lem_1250 h h' T M hM hs)
    (inj_ne_zero_lem h' T hs) (fun l => ?_) (ha.imp fun c hc a r => hc _ (hT a r))
  obtain ⟨l', e⟩ := key l
  rw [matrix_linear_eq_lem_1612 h' T hs (l := 0) (l' := l') (by
    rw [matrix_linear_eq_zero_lem_854, zero_add, ← e, map_smul, smul_smul, Nat.cast_mul, Nat.cast_ofNat])]
  simp

theorem MatrixLinearNs1282.matrix_linear_exists_of_matrix_lem_30 (h : MatrixLinearNs1282 Ω) (h' : MatrixLinearNs1282 Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, convex_measure_exists_lem_240 Ω' (T a) = M *ᵥ convex_measure_exists_lem_240 Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ l, ∃ l', T (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l + (2 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l') :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ a, CoreArithmeticNs1748 Ω' (T a) = c * CoreArithmeticNs1748 Ω a) ∧ ∀ m : ℕ,
      (∀ l, ∃ l', T (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l + (2 * m ^ 2 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l') →
        ∀ a, suppCoeffDef m Ω' (T a) = c • suppCoeffDef m Ω a := by
  obtain ⟨c, hc⟩ := h.convex_measure_mem_lem_14 (matrix_linear_eq_lem_1250 h h' T M hM hs) fun l => (hT l).elim fun _ => matrix_linear_eq_lem_1612 h' T hs
  have k : ∀ a, CoreArithmeticNs1748 Ω' (T a) = c * CoreArithmeticNs1748 Ω a := congrFun hc
  refine ⟨c, fun e => inj_ne_zero_lem h' T hs (by rw [hc, e, zero_smul]), k, fun m hm a => funext fun b => ?_⟩
  obtain ⟨l, hl⟩ := hm (up b)
  obtain ⟨u, hu⟩ := matrix_linear_exists_lem_1284 b
  have e₁ : T (IsConvexMeasureExistsPred2 b) = IsConvexMeasureExistsPred2 b + (2 * m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    rw [witt_eq_of_prime_lem_20, map_smul, hl, smul_add, smul_smul]
    congr 2
    by_cases h : (m : ℝ) = 0
    · simp [h]
    · field_simp
  have e₂ := congrFun (h'.complex_analytic_eq_lem_544 ((2 * m : ℤ) • l)) (T ((m : ℝ) • a) + IsConvexMeasureExistsPred2 b)
  rw [← artin_galois_ne_zero_lem_124, complex_analytic_exists_lem_2 (t := 0) (2 * m ^ 2 * (l.1 ⬝ᵥ l.2)) (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring), torus_fourier_ne_zero_lem, one_smul, matrix_linear_eq_zero_lem_1018, mvpoly_poly_eq_lem_4] at e₂
  push_cast at e₂
  have e₃ := k ((m : ℝ) • a + IsConvexMeasureExistsPred2 b)
  have e₄ := hs (IsConvexMeasureExistsPred2 b) ((m : ℝ) • a)
  rw [map_add, e₁, ← add_assoc] at e₃
  rw [e₁, matrix_linear_eq_lem_10454] at e₄
  rw [Pi.smul_apply, suppCoeffDef, suppCoeffDef, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, smul_eq_mul, ← map_smul, ← e₂, e₃, ← mul_assoc, ← artin_galois_eq_lem_10166,
    mul_left_comm]
  congr 2
  refine complex_analytic_exists_lem_2 (l.1 ⬝ᵥ u.2 - l.2 ⬝ᵥ u.1) ?_
  rw [← e₄, matrix_linear_eq_lem_9632, matrix_linear_eq_lem_5380 _ (IsConvexMeasureExistsPred2 b), mul_assoc 2, ← matrix_linear_eq_lem_7888, hu, matrix_linear_eq_lem_4696]
  push_cast
  ring

omit [DecidableEq n] in
theorem MatrixLinearNs1672.suppCoeffDef (ha : MatrixLinearNs1672 (CoreArithmeticNs1748 Ω)) : ∃ c : ℂ, ∀ (m : ℕ) a, IsRat a → ∀ b,
    ∃ x : ℂ, IsAlgebraic ℚ x ∧ suppCoeffDef m Ω a b = c * x := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨c, fun m a r b => ?_⟩
  have r₁ : IsRat ((m : ℝ) • a) := by simpa using convex_measure_prop_of_zmod_lem_308 r m
  obtain ⟨x, x₁, x₂⟩ := hc _ (matrix_linear_eq_lem_1376 r₁ (matrix_linear_exists_lem_354 b))
  refine ⟨_, (matrix_linear_prop_lem_2254 (matrix_linear_exists_lem_354 b) r₁ 1).mul x₁, ?_⟩
  rw [K.suppCoeffDef, mvpoly_poly_eq_lem_4, x₂, mul_left_comm]
  simp

theorem MatrixLinearNs1282.matrix_linear_iff_lem_12 (h : MatrixLinearNs1282 Ω) (h' : MatrixLinearNs1282 Ω') (h0 : m ≠ 0) (c : ℂ) : suppCoeffDef m Ω 0 = c • suppCoeffDef m Ω' 0 ↔
    ∀ l, CoreArithmeticNs1748 Ω ((m : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l) = c * CoreArithmeticNs1748 Ω' ((m : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l) := by
  have := NeZero.mk h0
  have e : ∀ W b, suppCoeffDef m W 0 b = CoreArithmeticNs1748 W (IsConvexMeasureExistsPred2 (n := n) b) := fun W b => by simp [suppCoeffDef, mvpoly_poly_eq_lem_4, sym, torus_fourier_ne_zero_lem]
  refine ⟨fun k l => ?_, fun k => funext fun b => by rw [Pi.smul_apply, e, e, witt_eq_of_prime_lem_20, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := zmodZmodDef (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show up (0 : MatrixLinearNs1568 n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.complex_analytic_eq_lem_544 l') (IsConvexMeasureExistsPred2 r)
  have k₃ := congrFun (h'.complex_analytic_eq_lem_544 l') (IsConvexMeasureExistsPred2 r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← witt_eq_of_prime_lem_20]
  simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (torus_fourier_ne_zero_lem_4 _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end CoreArithmeticNs1168.K
