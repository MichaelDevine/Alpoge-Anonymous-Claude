import Proofs.ComplexAnalytic.TorusFourierNs22Integral26

namespace ExplicitBounds.TorusFourierNs22

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : MatrixStruct42 n → ℂ} {m : ℕ}

section

theorem core_arithmetic_eq_lem_17550 (k : ℤ) : wittSubspaceDef_304 k = (-1) ^ k := by
  rw [wittSubspaceDef_304, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem core_arithmetic_eq_lem_5658 {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : wittSubspaceDef_304 s = wittSubspaceDef_304 t := by
  rw [h, matrix_linear_eq_lem_13108, show (2 * k : ℂ) = (2 * k : ℤ) by
    push_cast; rfl, core_arithmetic_eq_lem_17550, _root_.zpow_mul]
  simp

theorem core_arithmetic_eq_lem_13028 (r : ℚ) : IsAlgebraic ℚ (wittSubspaceDef_304 r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [wittSubspaceDef_304, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num *
    (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ),
      ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : MatrixStruct42 n) (l l' : (n → ℤ) × (n → ℤ))

theorem core_arithmetic_eq_lem_16490 :
    wittSubspaceDef_82 (a + b) c = wittSubspaceDef_82 a c + wittSubspaceDef_82 b c := by
      simp [wittSubspaceDef_82]; ring

theorem core_arithmetic_eq_lem_17964 :
    wittSubspaceDef_82 a (b + c) = wittSubspaceDef_82 a b + wittSubspaceDef_82 a c := by
      simp [wittSubspaceDef_82]; ring

theorem core_arithmetic_eq_lem_12668 (t : ℝ) : wittSubspaceDef_82 (t • a) b = t * wittSubspaceDef_82 a b := by
  simp [wittSubspaceDef_82]; ring

theorem core_arithmetic_eq_lem_21946 (t : ℝ) : wittSubspaceDef_82 a (t • b) = t * wittSubspaceDef_82 a b := by
  simp [wittSubspaceDef_82]; ring

theorem core_arithmetic_eq_lem_17940 : wittSubspaceDef_82 (-a) b = -wittSubspaceDef_82 a b := by
  simp [wittSubspaceDef_82]; ring

theorem core_arithmetic_eq_zero_lem_1002 : wittSubspaceDef_82 a b = -wittSubspaceDef_82 b a := by
  simp [wittSubspaceDef_82, dotProduct_comm]

theorem core_arithmetic_eq_zero_lem_100 : wittSubspaceDef_82 a a = 0 := by
  simp [wittSubspaceDef_82, dotProduct_comm]

theorem core_arithmetic_eq_lem_18276 :
    wittSubspaceDef_82 (wittSubspaceDef_170 l) (wittSubspaceDef_170 l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [wittSubspaceDef_82, wittSubspaceDef_170, dotProduct]

omit [Fintype n] in
theorem core_arithmetic_lt_lem_298 : wittSubspaceDef_170 (l + l') = wittSubspaceDef_170 l + wittSubspaceDef_170 l' := by
  ext <;> simp [wittSubspaceDef_170]

omit [Fintype n] in
theorem core_arithmetic_eq_zero_lem_986 (k : ℤ) : wittSubspaceDef_170 (k • l) = (k : ℝ) • wittSubspaceDef_170 l := by
  ext <;> simp [wittSubspaceDef_170]

omit [Fintype n] in
theorem core_arithmetic_eq_zero_lem_726 : wittSubspaceDef_170 (0 : (n → ℤ) × (n → ℤ)) = 0 := by
  ext <;> simp [wittSubspaceDef_170]

theorem core_arithmetic_eq_lem_23008 (F : MatrixStruct42 n → ℂ) : complex_analytic_prop_lem_48 1 0 F = F := by
  funext a; simp [complex_analytic_prop_lem_48, wittSubspaceDef_82, wittSubspaceDef_304]

theorem core_arithmetic_eq_lem_356 (z : ℂ) (F : MatrixStruct42 n → ℂ) :
    complex_analytic_prop_lem_48 1 a (z • F) = z • complex_analytic_prop_lem_48 1 a F := by
  funext a; simp [complex_analytic_prop_lem_48]; ring

theorem sum_mem_lem_1808 {ι : Type} (s : Finset ι) (F : ι → MatrixStruct42 n → ℂ) :
    complex_analytic_prop_lem_48 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, complex_analytic_prop_lem_48 1 a (F i) := by
  funext a; simp [complex_analytic_prop_lem_48, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : MatrixStruct42 n}

theorem core_arithmetic_prop_lem_2208 (l : (n → ℤ) × (n → ℤ)) :
    IsMatrixExistsPred50 (wittSubspaceDef_170 l) := ⟨1, l, one_ne_zero, by simp⟩

theorem core_arithmetic_prop_lem_3338 (ha : IsMatrixExistsPred50 a) (hb : IsMatrixExistsPred50 b) :
    IsMatrixExistsPred50 (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_zero_lem_986, ← h₂, ← h₄]
  push_cast
  module

theorem core_arithmetic_prop_lem_2516 (ha : IsMatrixExistsPred50 a) (k : ℤ) :
    IsMatrixExistsPred50 ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [core_arithmetic_eq_zero_lem_986, ← h₂, smul_comm]⟩

theorem core_arithmetic_eq_lem_22874 (b : CoreArithmeticStruct10 n m) :
    matrixDef_680 b = (m : ℝ)⁻¹ • wittSubspaceDef_170 (coreArithmeticDef_2590 b) := by
  ext <;> simp [matrixDef_680, wittSubspaceDef_170, coreArithmeticDef_2590, div_eq_inv_mul]

theorem core_arithmetic_exists_lem_294 (b : CoreArithmeticStruct10 n m) :
    ∃ l, (m : ℝ) • matrixDef_680 b = wittSubspaceDef_170 l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, core_arithmetic_eq_zero_lem_726]⟩
  · exact ⟨coreArithmeticDef_2590 b, by
      rw [core_arithmetic_eq_lem_22874, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem core_arithmetic_prop_lem_3350 (b : CoreArithmeticStruct10 n m) :
    IsMatrixExistsPred50 (matrixDef_680 b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by
      rw [core_arithmetic_eq_lem_22874]; simp [h, core_arithmetic_eq_zero_lem_726]⟩
  · exact (core_arithmetic_exists_lem_294 b).elim fun l hl => ⟨m, l, h, hl⟩

theorem core_arithmetic_exists_lem_252 [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : CoreArithmeticStruct10 n m, ∀ c, ∃ l', coreArithmeticDef_2590 c + l = coreArithmeticDef_2590 (c + r) + (m : ℤ) • l' := by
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

theorem core_arithmetic_prop_of_sum_lem_140 [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : CoreArithmeticStruct10 n m, φ (coreArithmeticDef_2590 c + l) = ∑ c : CoreArithmeticStruct10 n m, φ (coreArithmeticDef_2590 c) := by
  obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_252 (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : CoreArithmeticStruct10 n m => φ (coreArithmeticDef_2590 c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem core_arithmetic_prop_lem_2220 {a b : MatrixStruct42 n} (ha : IsMatrixExistsPred50 a)
    (hb : IsMatrixExistsPred50 b) (k : ℤ) :
    IsAlgebraic ℚ (wittSubspaceDef_304 (k * wittSubspaceDef_82 a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := core_arithmetic_eq_lem_18276 l l'
  rw [← h₂, ← h₄, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * wittSubspaceDef_82 a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have ideal_zmod_eventually_lem : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert core_arithmetic_eq_lem_13028 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem core_arithmetic_eq_zero_of_sum_lem_12 [NeZero m] {c : CoreArithmeticStruct10 n m} (hc : c ≠ 0) :
    ∑ b : CoreArithmeticStruct10 n m,
      wittSubspaceDef_304 (-2 * wittSubspaceDef_82 (matrixDef_680 b) (wittSubspaceDef_170 (coreArithmeticDef_2590 c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      wittSubspaceDef_82 (wittSubspaceDef_170 l) (wittSubspaceDef_170 (coreArithmeticDef_2590 c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by
        rw [core_arithmetic_eq_lem_18276]; simp [coreArithmeticDef_2590]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by
        rw [core_arithmetic_eq_lem_18276]; simp [coreArithmeticDef_2590]⟩
  have k := core_arithmetic_prop_of_sum_lem_140 (m := m) (fun l =>
    wittSubspaceDef_304 (-2 * wittSubspaceDef_82 ((m : ℝ)⁻¹ • wittSubspaceDef_170 l) (wittSubspaceDef_170 (coreArithmeticDef_2590 c))))
    (fun l l' => core_arithmetic_eq_lem_5658 (-(l'.1 ⬝ᵥ (coreArithmeticDef_2590 c).2 - l'.2 ⬝ᵥ (coreArithmeticDef_2590 c).1)) (by
      rw [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, smul_add, Int.cast_natCast, inv_smul_smul₀ m0,
        core_arithmetic_eq_lem_16490, core_arithmetic_eq_lem_18276]
      push_cast
      ring)) l
  simp only [core_arithmetic_lt_lem_298, smul_add, core_arithmetic_eq_lem_16490, ofReal_add, mul_add, matrix_linear_eq_lem_13108,
    ← Finset.sum_mul,
    ← core_arithmetic_eq_lem_22874] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [core_arithmetic_eq_lem_12668, x₁, wittSubspaceDef_304, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def coreArithmeticDef_124 (l : (n → ℤ) × (n → ℤ)) (F : MatrixStruct42 n → ℂ) : MatrixStruct42 n → ℂ :=
  wittSubspaceDef_304 (l.1 ⬝ᵥ l.2 : ℤ) • complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 l) F

theorem core_arithmetic_eq_lem_16262 (l l' : (n → ℤ) × (n → ℤ)) (F : MatrixStruct42 n → ℂ) :
    complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 l) (coreArithmeticDef_124 l' F) = wittSubspaceDef_304
      (l.1 ⬝ᵥ l.2 : ℤ) • coreArithmeticDef_124 (l' + l) F := by
  rw [coreArithmeticDef_124, coreArithmeticDef_124, core_arithmetic_eq_lem_356, complex_analytic_eq_lem_106,
    smul_smul, smul_smul, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, core_arithmetic_lt_lem_298, add_comm (wittSubspaceDef_170 l),
    core_arithmetic_eq_lem_18276]
  congr 1
  refine core_arithmetic_eq_lem_5658 (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem core_arithmetic_eq_lem_15698 (hm : Even m) (hl : ∀ l,
    complex_analytic_prop_lem_48 1 ((m : ℝ) • wittSubspaceDef_170 l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : coreArithmeticDef_124 (l + (m : ℤ) • l') F = coreArithmeticDef_124 l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [coreArithmeticDef_124, ← hl l', complex_analytic_eq_lem_106, smul_smul, ← matrix_linear_eq_lem_13108]
  rw [coreArithmeticDef_124, core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, Int.cast_natCast,
    core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_18276]
  congr 1
  refine core_arithmetic_eq_lem_5658 (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def IsSubmoduleIffPred22 (b : CoreArithmeticStruct10 n m) (F : MatrixStruct42 n → ℂ) : MatrixStruct42 n → ℂ :=
  ∑ c : CoreArithmeticStruct10 n m,
    wittSubspaceDef_304 (-2 * wittSubspaceDef_82 (matrixDef_680 b)
    (wittSubspaceDef_170 (coreArithmeticDef_2590 c))) • coreArithmeticDef_124 (coreArithmeticDef_2590 c) F

theorem card_eq_of_sum_lem_8 [NeZero m] :
    ∑ b : CoreArithmeticStruct10 n m, IsSubmoduleIffPred22 b F = (Fintype.card (CoreArithmeticStruct10 n m) : ℂ) • F := by
  simp only [IsSubmoduleIffPred22]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, core_arithmetic_eq_zero_of_sum_lem_12 hc, zero_smul]) (by simp)]
  have : coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, coreArithmeticDef_124, core_arithmetic_eq_zero_lem_726, core_arithmetic_eq_lem_23008, wittSubspaceDef_82,
    matrix_linear_ne_zero_lem_794]

theorem core_arithmetic_eq_lem_20392 [NeZero m] (h : ComplexAnalyticNs12 Ω) (hm : Even m)
    (hF : ComplexAnalyticNs112 Ω 1 F)
    (hl : ∀ l, complex_analytic_prop_lem_48 1 ((m : ℝ) • wittSubspaceDef_170 l) F = F) (b : CoreArithmeticStruct10 n m) :
    ∃ c : ℂ, IsSubmoduleIffPred22 b F = c • complex_analytic_prop_lem_48 1 (matrixDef_680 b) (matrixDef_518 Ω) := by
  have h₁ : ComplexAnalyticNs112 Ω 1 (IsSubmoduleIffPred22 b F) :=
    Finset.sum_induction _ _ (fun _ _ => ComplexAnalyticNs112.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.complex_analytic_prop_lem_48 h _).smul _).smul _
  obtain ⟨u, hu⟩ := core_arithmetic_exists_lem_294 b
  have h₂ : ∀ l, complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 l) (IsSubmoduleIffPred22 b F) = wittSubspaceDef_304
    (l.1 ⬝ᵥ l.2 : ℤ) • wittSubspaceDef_304 (2 * wittSubspaceDef_82 (matrixDef_680 b)
    (wittSubspaceDef_170 l)) • IsSubmoduleIffPred22 b F := by
    intro l
    rw [IsSubmoduleIffPred22, sum_mem_lem_1808, ← core_arithmetic_prop_of_sum_lem_140 (fun c =>
      wittSubspaceDef_304 (-2 * wittSubspaceDef_82 (matrixDef_680 b) (wittSubspaceDef_170 c)) • coreArithmeticDef_124 c F)
        (fun c c' => by
      rw [core_arithmetic_eq_lem_15698 hm hl]
      congr 1
      refine core_arithmetic_eq_lem_5658 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_lem_17964, core_arithmetic_eq_lem_21946,
        ← core_arithmetic_eq_lem_12668, Int.cast_natCast, hu,
        core_arithmetic_eq_lem_18276]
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

end

theorem ComplexAnalyticNs12.sum_eq_lem_942 (h : ComplexAnalyticNs12 Ω) (hm : Even m)
    (h0 : m ≠ 0) (hF : ComplexAnalyticNs112 Ω 1 F)
    (hl : ∀ l, complex_analytic_prop_lem_48 1 ((m : ℝ) • wittSubspaceDef_170 l) F = F) :
    ∃ c : CoreArithmeticStruct10 n m → ℂ, F = ∑ b, c b • complex_analytic_prop_lem_48 1 (matrixDef_680 b)
      (matrixDef_518 Ω) := by
  have := NeZero.mk h0
  choose c hc using core_arithmetic_eq_lem_20392 h hm hF hl
  have k : (Fintype.card (CoreArithmeticStruct10 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (CoreArithmeticStruct10 n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, card_eq_of_sum_lem_8, inv_smul_smul₀ k]

theorem ComplexAnalyticNs12.core_arithmetic_iff_lem_844 (h : ComplexAnalyticNs12 Ω)
    (h' : ComplexAnalyticNs12 Ω') (h0 : m ≠ 0) (c : ℂ) :
    combinatoricsGraphDef_348 m Ω 0 = c • combinatoricsGraphDef_348 m Ω' 0 ↔
    ∀ l, matrixDef_518 Ω ((m : ℝ)⁻¹ • wittSubspaceDef_170 l) = c * matrixDef_518 Ω'
      ((m : ℝ)⁻¹ • wittSubspaceDef_170 l) := by
  have := NeZero.mk h0
  have e : ∀ W b, combinatoricsGraphDef_348 m W 0 b = matrixDef_518 W (matrixDef_680 (n := n) b) :=
    fun W b => by simp [combinatoricsGraphDef_348, complex_analytic_prop_lem_48, wittSubspaceDef_82, matrix_linear_ne_zero_lem_794]
  refine ⟨fun k l => ?_, fun k => funext fun b => by
    rw [Pi.smul_apply, e, e, core_arithmetic_eq_lem_22874, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_252 (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.complex_analytic_eq_lem_76 l') (matrixDef_680 r)
  have k₃ := congrFun (h'.complex_analytic_eq_lem_76 l') (matrixDef_680 r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, smul_add, Int.cast_natCast,
    inv_smul_smul₀ (NeZero.ne _), ← core_arithmetic_eq_lem_22874]
  simp only [complex_analytic_prop_lem_48, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (matrix_linear_ne_zero_lem_250 _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end ExplicitBounds.TorusFourierNs22

namespace ExplicitBounds.TorusFourierNs22

open Complex
section
open Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : MatrixStruct42 n → ℂ} {m : ℕ}

noncomputable def coreArithmeticDef_1606 (m : ℕ) (β : MatrixStruct42 n) (F : MatrixStruct42 n → ℂ) :
    MatrixStruct42 n → ℂ :=
  ∑ c : CoreArithmeticStruct10 n m,
    wittSubspaceDef_304 (-2 * wittSubspaceDef_82 β (wittSubspaceDef_170 (coreArithmeticDef_2590 c))) • coreArithmeticDef_124
    (coreArithmeticDef_2590 c) F

theorem core_arithmetic_eq_lem_22390 (hm : Even m) (hl : ∀ l,
    complex_analytic_prop_lem_48 1 ((m : ℝ) • wittSubspaceDef_170 l) F = F) {β : MatrixStruct42 n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = wittSubspaceDef_170 u) (c c' : (n → ℤ) × (n → ℤ)) :
    wittSubspaceDef_304 (-2 * wittSubspaceDef_82 β (wittSubspaceDef_170 (c + (m : ℤ) • c'))) • coreArithmeticDef_124
      (c + (m : ℤ) • c') F =
      wittSubspaceDef_304 (-2 * wittSubspaceDef_82 β (wittSubspaceDef_170 c)) • coreArithmeticDef_124 c F := by
  rw [core_arithmetic_eq_lem_15698 hm hl]
  congr 1
  refine core_arithmetic_eq_lem_5658 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_lem_17964, core_arithmetic_eq_lem_21946,
    ← core_arithmetic_eq_lem_12668, Int.cast_natCast, hu,
    core_arithmetic_eq_lem_18276]
  push_cast
  ring

theorem core_arithmetic_eq_lem_19258 [NeZero m] (h : ComplexAnalyticNs12 Ω) (hm : Even m)
    (hF : ComplexAnalyticNs112 Ω 1 F)
    (hl : ∀ l, complex_analytic_prop_lem_48 1 ((m : ℝ) • wittSubspaceDef_170 l) F = F) {β : MatrixStruct42 n} {u : (n →
      ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = wittSubspaceDef_170 u) :
      ∃ c : ℂ, coreArithmeticDef_1606 m β F = c • complex_analytic_prop_lem_48 1 β (matrixDef_518 Ω) := by
  have h₁ : ComplexAnalyticNs112 Ω 1 (coreArithmeticDef_1606 m β F) :=
    Finset.sum_induction _ _ (fun _ _ => ComplexAnalyticNs112.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.complex_analytic_prop_lem_48 h _).smul _).smul _
  have h₂ : ∀ l, complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 l) (coreArithmeticDef_1606 m β F) =
      wittSubspaceDef_304 (l.1 ⬝ᵥ l.2 : ℤ) • wittSubspaceDef_304 (2 * wittSubspaceDef_82 β (wittSubspaceDef_170 l)) • coreArithmeticDef_1606 m β
        F := by
    intro l
    rw [coreArithmeticDef_1606, sum_mem_lem_1808, ← core_arithmetic_prop_of_sum_lem_140 (fun c =>
      wittSubspaceDef_304 (-2 * wittSubspaceDef_82 β (wittSubspaceDef_170 c)) • coreArithmeticDef_124 c F)
        (core_arithmetic_eq_lem_22390 hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [core_arithmetic_eq_lem_356, core_arithmetic_eq_lem_16262, smul_comm,
      smul_smul (wittSubspaceDef_304 (2 * _)), ← matrix_linear_eq_lem_13108, core_arithmetic_lt_lem_298, core_arithmetic_eq_lem_17964]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.complex_analytic_eq_lem_884 (h₁.complex_analytic_prop_lem_48 h (-β)) fun l => by
    have e := congrArg (complex_analytic_prop_lem_48 1 (-β)) (h₂ l)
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

omit [Fintype n] [DecidableEq n] in
theorem inj_eq_lem_108 : Function.Injective (wittSubspaceDef_170 (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem core_arithmetic_eq_lem_24292 {c c' : CoreArithmeticStruct10 n m} {l : (n → ℤ) × (n →
    ℤ)} (e : coreArithmeticDef_2590 c = coreArithmeticDef_2590 c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end

end ExplicitBounds.TorusFourierNs22
