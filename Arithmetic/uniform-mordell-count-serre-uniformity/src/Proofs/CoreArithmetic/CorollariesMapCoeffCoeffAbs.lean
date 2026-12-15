module
public import Proofs.CoreArithmetic.CorollariesPolynomialRingsDegrees

@[expose] public section

namespace Corollaries

open PowerSeries

section h_step_hyp_16074

variable {R : Type*} [CommRing R] (s r₁ r₀ c : R) (h_step_hyp_37488 : ℕ → R)

private noncomputable def coeffCoeffAbsDef_2 : ℕ → R⟦X⟧
  | 0 => X
  | k + 1 => coeffCoeffAbsDef_2 k + C (-(h_step_hyp_37488 (k + 2) *
      coeff (k + 3) (coreArithmeticDef_1070 s r₁ r₀ c (coeffCoeffAbsDef_2 k)))) * X ^ (k + 2)

private lemma coeff_eq_lem_254 (k : ℕ) :
    coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 (k + 1) - coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 k =
      C (-(h_step_hyp_37488 (k + 2) * coeff (k + 3) (coreArithmeticDef_1070 s r₁ r₀ c (coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 k)))) *
        X ^ (k + 2) := by
  rw [coeffCoeffAbsDef_2]; ring

private lemma core_arithmetic_dvd_lem_46 {k l : ℕ} (h : k ≤ l) :
    X ^ (k + 2) ∣ coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 l - coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 k := by
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l artin_galois_exists_lem_838 ih =>
    have e : coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 (l + 1) - coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 k =
        (coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 (l + 1) - coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 l) +
          (coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 l - coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 k) := by ring
    rw [e, coeff_eq_lem_254]
    exact dvd_add (Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _) ih

private lemma core_arithmetic_dvd_lem_86 (k : ℕ) : X ^ 2 ∣ coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 k - X := by
  have := core_arithmetic_dvd_lem_46 s r₁ r₀ c h_step_hyp_37488 (Nat.zero_le k)
  simpa [coeffCoeffAbsDef_2] using this

private lemma core_arithmetic_dvd_lem_20 {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) : X ∣ ψ := by
  have : ψ = (ψ - X) + X := by ring
  rw [this]
  exact dvd_add ((dvd_pow_self X two_ne_zero).trans h) (dvd_refl X)

private lemma coeff_eq_zero_lem_36 {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) :
    constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 := by
  rw [X_pow_dvd_iff] at h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  simp only [map_sub, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, sub_zero,
    coeff_one_X] at h0 h1
  exact ⟨h0, sub_eq_zero.1 h1⟩

variable (hL : ∀ n, 2 ≤ n → coreArithmeticDef_2138 s r₀ n * h_step_hyp_37488 n = 1)
include hL

private lemma core_arithmetic_dvd_lem (k : ℕ) :
    X ^ (k + 3) ∣ coreArithmeticDef_1070 s r₁ r₀ c (coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 k) := by
  induction k with
  | zero => simpa [coeffCoeffAbsDef_2] using deriv_dvd_lem_2 s r₁ r₀ c
  | succ k ih =>
    obtain ⟨h0, h1⟩ := coeff_eq_zero_lem_36 (core_arithmetic_dvd_lem_86 s r₁ r₀ c h_step_hyp_37488 k)
    set A := coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 k
    set δ := -(h_step_hyp_37488 (k + 2) * coeff (k + 3) (coreArithmeticDef_1070 s r₁ r₀ c A))
    have hA : coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 (k + 1) = A + C δ * X ^ (k + 2) := by
      rw [coeffCoeffAbsDef_2]
    have hd := core_arithmetic_dvd_lem_124 s r₁ r₀ c
      (core_arithmetic_dvd_lem_20 (core_arithmetic_dvd_lem_86 s r₁ r₀ c h_step_hyp_37488 (k + 1)))
      (core_arithmetic_dvd_lem_20 (core_arithmetic_dvd_lem_86 s r₁ r₀ c h_step_hyp_37488 k)) (k + 2)
      (by rw [coeff_eq_lem_254]; exact Dvd.intro_left _ rfl)
    rw [X_pow_dvd_iff] at ih hd ⊢
    intro m hm
    rcases Nat.lt_or_ge m (k + 3) with hm' | hm'
    · have := hd m hm'
      rw [map_sub, ih m hm', sub_zero] at this
      exact this
    · have artin_galois_eq_lem_782 : m = k + 3 := by omega
      subst artin_galois_eq_lem_782
      rw [hA, show k + 1 + 2 = k +    2 + 1 by ring,
        coeff_eq_lem_140 s r₁ r₀               c h0 h1 (by omega) δ]
      simp only [δ]
      have := hL (k + 2) (by omega)
      linear_combination (-(coeff     (k + 2 + 1) (coreArithmeticDef_1070 s r₁ r₀ c A))) * this


private noncomputable def coeffDef_68 : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff n (coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 n)

omit hL in
private lemma core_arithmetic_dvd_lem_162 (k : ℕ) :
    X ^ (k + 2) ∣ coeffDef_68 s r₁ r₀ c h_step_hyp_37488 - coeffCoeffAbsDef_2 s r₁ r₀ c h_step_hyp_37488 k := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeffDef_68, coeff_mk, sub_eq_zero]
  rcases le_total m k with h | h
  · have := core_arithmetic_dvd_lem_46 s r₁ r₀ c h_step_hyp_37488 h
    rw [X_pow_dvd_iff] at this
    exact (sub_eq_zero.1 (by simpa using this m (by omega))).symm
  · have := core_arithmetic_dvd_lem_46 s r₁ r₀ c h_step_hyp_37488 h
    rw [X_pow_dvd_iff] at this
    exact sub_eq_zero.1 (by simpa using this m (by omega))

omit hL in
private lemma core_arithmetic_dvd_lem_156 : X ^ 2 ∣ coeffDef_68 s r₁ r₀ c h_step_hyp_37488 - X := by
  have h := dvd_add (core_arithmetic_dvd_lem_162 s r₁ r₀ c h_step_hyp_37488 0) (core_arithmetic_dvd_lem_86 s r₁ r₀ c h_step_hyp_37488 0)
  simpa using h

private lemma core_arithmetic_eq_zero_lem_112 : coreArithmeticDef_1070 s r₁ r₀ c (coeffDef_68 s r₁ r₀ c h_step_hyp_37488) = 0 := by
  ext m
  have hd := core_arithmetic_dvd_lem_124 s r₁ r₀ c (core_arithmetic_dvd_lem_20 (core_arithmetic_dvd_lem_156 s r₁ r₀ c h_step_hyp_37488))
    (core_arithmetic_dvd_lem_20 (core_arithmetic_dvd_lem_86 s r₁ r₀ c h_step_hyp_37488 m)) (m + 2) (core_arithmetic_dvd_lem_162 s r₁ r₀ c h_step_hyp_37488 m)
  have ha := core_arithmetic_dvd_lem s r₁ r₀ c h_step_hyp_37488 hL m
  rw [X_pow_dvd_iff] at hd ha
  have := hd m (by omega)
  rw [map_sub, ha m (by omega), sub_zero] at this
  rw [map_zero]; exact this

private lemma core_arithmetic_eq_lem_24998 {ψ φ : R⟦X⟧} (hψ : X ^ 2 ∣ ψ - X) (hφ : X ^ 2 ∣ φ - X)
    (h_step_hyp_13224 : coreArithmeticDef_1070 s r₁ r₀ c ψ = 0) (h_step_hyp_38766 : coreArithmeticDef_1070 s r₁ r₀ c φ = 0) : ψ = φ := by
  have key : ∀ n, X ^ (n + 2) ∣ ψ - φ := by
    intro n
    induction n with
    | zero =>
      have : ψ - φ = (ψ - X) - (φ - X) := by ring
      rw [this]; exact dvd_sub hψ hφ
    | succ n ih =>
      set δ := coeff (n + 2) (ψ - φ)
      obtain ⟨h0, h1⟩ := coeff_eq_zero_lem_36 hφ
      have hφ' : X ^ 2 ∣ (φ + C δ * X ^ (n + 2)) - X := by
        have : (φ + C δ * X ^ (n + 2)) - X = (φ - X) + C δ * X ^ 2 * X ^ n := by ring
        rw [this]; exact dvd_add hφ (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _)
      have h_eq_hyp_3334 : X ^ (n + 2 + 1) ∣ ψ - (φ + C δ * X ^ (n + 2)) := by
        rw [X_pow_dvd_iff] at ih ⊢
        intro m hm
        rcases Nat.lt_or_ge m (n + 2) with h | h
        · have := ih m h
          simp only [map_sub, map_add, coeff_C_mul_X_pow] at this ⊢
          rw [ite_eq_right (by omega)]; simpa using this
        · have hm' : m = n + 2 := by omega
          rw [hm', map_sub, map_add, coeff_C_mul_X_pow, ite_eq_left rfl]
          simp only [δ, map_sub]
          ring
      have hd := core_arithmetic_dvd_lem_124 s r₁ r₀ c (core_arithmetic_dvd_lem_20 hψ) (core_arithmetic_dvd_lem_20 hφ') _ h_eq_hyp_3334
      rw [X_pow_dvd_iff] at hd
      have h3 := hd (n + 2 + 1) (by omega)
      rw [map_sub, h_step_hyp_13224, coeff_eq_lem_140 s r₁ r₀ c h0 h1 (by omega) δ, h_step_hyp_38766] at h3
      simp only [map_zero, zero_sub, zero_add, neg_eq_zero] at h3
      have hδ : δ = 0 := by
        have := hL (n + 2) (by omega)
        linear_combination (h_step_hyp_37488 (n + 2)) * h3 - δ * this
      rw [X_pow_dvd_iff] at ih ⊢
      intro m hm
      rcases Nat.lt_or_ge m (n + 2) with h | h
      · exact ih m h
      · have hm' : m = n + 2 := by omega
        subst hm'; exact hδ
  ext m
  have := key m
  rw [X_pow_dvd_iff] at this
  exact sub_eq_zero.1 (by simpa using this m (by omega))

end h_step_hyp_16074


section Map

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma core_arithmetic_eq_lem_9890 (f : R →+* S) (ψ : R⟦X⟧) :
    d⁄dX (map f ψ) = map f (d⁄dX ψ) := by
  ext n; simp [coeff_derivative, coeff_map]

private lemma core_arithmetic_eq_lem_11406 (f : R →+* S) (s r₁ r₀ c : R) (ψ : R⟦X⟧) :
    map f (coreArithmeticDef_1070 s r₁ r₀ c ψ) = coreArithmeticDef_1070 (f s) (f r₁) (f r₀) (f c) (map f ψ) := by
  simp only [coreArithmeticDef_1070, map_mul, map_add, map_sub, map_pow, core_arithmetic_eq_lem_9890, map_X, map_C,
    map_ofNat]

private lemma core_arithmetic_dvd_lem_32 (f : R →+* S) {k : ℕ} {ψ : R⟦X⟧} (h : X ^ k ∣ ψ) :
    X ^ k ∣ map f ψ := by
  simpa [map_pow, map_X] using map_dvd (map f) h

end Map

private lemma core_arithmetic_eq_lem_18794 {K : Type*} [CommRing K] (u : K) (f : K⟦X⟧) :
    d⁄dX (C u * f) = C u * d⁄dX f := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

private lemma core_arithmetic_eq_lem_16518 (K : Type) [Field K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) (u : K)
    (ψ x y φ : K⟦X⟧) (hφ : φ = C u * ψ) (hx : x = C (j₀ : K) + X) (hy : y = C (j₀ : K) + φ) :
    (2 * d⁄dX φ * d⁄dX (d⁄dX (d⁄dX φ)) - 3 * d⁄dX (d⁄dX φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      d⁄dX φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      d⁄dX φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) =
    C (u ^ 4) * coreArithmeticDef_1070 (2 * (j₀ : K) - 1728) (2 * (j₀ : K) - 1968)
      ((j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208) u ψ := by
  subst hφ hx hy
  simp only [core_arithmetic_eq_lem_18794, coreArithmeticDef_1070]
  rcases hj with rfl | rfl <;>
    simp only [Int.cast_zero, Int.cast_ofNat, map_zero, map_sub, map_mul, map_pow, map_add,
      map_ofNat] <;> ring

private lemma poly_coeff_eq_zero_lem_18 {s r₁ r₀ : ℚ} (q : ℕ → ℚ) (k : ℕ) :
    ∀ m i, m ≤ i → (coeff m (coeffCoeffAbsDef_2 (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X (fun n => Polynomial.C (q n)) k)).coeff i = 0 := by
  induction k with
  | zero =>
    intro m i hmi
    rw [coeffCoeffAbsDef_2, coeff_X]
    split_ifs with h
    · subst h; rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    · simp
  | succ k ih =>
    intro m i hmi
    rw [coeffCoeffAbsDef_2, map_add, coeff_C_mul_X_pow, Polynomial.coeff_add, ih m i hmi, zero_add]
    split_ifs with h
    · subst h
      rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul,
        poly_coeff_eq_zero_lem_6 (hψ := ih) (k + 3) i (by omega), mul_zero, neg_zero]
    · simp

private lemma core_arithmetic_lt_lem_828 {s r₀ : ℚ} (hs : s ≠ 0) (hr : 0 < r₀) {n : ℕ} (hn : 2 ≤ n) :
    0 < coreArithmeticDef_2138 s r₀ n := by
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have h0 : (0 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 2) := mul_nonneg (by linarith) (by linarith)
  have h3 := mul_nonneg h0 (sq_nonneg s)
  unfold coreArithmeticDef_2138
  exact mul_pos (mul_pos (by positivity) h1) (by linarith)

private lemma core_arithmetic_ne_zero_lem_498 {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {n : ℕ} (hn : 2 ≤ n) :
    coreArithmeticDef_2138 (2 * (j₀ : ℚ) - 1728) ((j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208) n ≠ 0 := by
  refine (core_arithmetic_lt_lem_828 ?_ ?_ hn).ne'
  · rcases hj with rfl | rfl <;> norm_num
  · rcases hj with rfl | rfl <;> norm_num

theorem core_arithmetic_eq_lem_22718 : IsPolyCoeffNatDegIffPred4 := by
  intro j₀ hj
  set sq : ℚ := 2 * (j₀ : ℚ) - 1728 with hsq
  set h_step_hyp_39936 : ℚ := 2 * (j₀ : ℚ) - 1968 with h_step_hyp_10128
  set h_step_hyp_4622 : ℚ := (j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208 with h_step_hyp_59172
  set q : ℕ → ℚ := fun n => (coreArithmeticDef_2138 sq h_step_hyp_4622 n)⁻¹ with hq
  have h_step_hyp_11532 : ∀ n, coreArithmeticDef_2138 (Polynomial.C sq) (Polynomial.C h_step_hyp_4622) n =
      Polynomial.C (coreArithmeticDef_2138 sq h_step_hyp_4622 n) := by
    intro n
    simp only [coreArithmeticDef_2138, map_mul, map_sub, map_pow, map_add, map_natCast, map_ofNat, map_one]
  have hL : ∀ n, 2 ≤ n → coreArithmeticDef_2138 (Polynomial.C sq) (Polynomial.C h_step_hyp_4622) n *
      Polynomial.C (q n) = 1 := by
    intro n hn
    rw [h_step_hyp_11532, ← map_mul, hq, mul_inv_cancel₀ (core_arithmetic_ne_zero_lem_498 hj hn), map_one]
  set S := coeffDef_68 (Polynomial.C sq) (Polynomial.C h_step_hyp_39936) (Polynomial.C h_step_hyp_4622) Polynomial.X
    (fun n => Polynomial.C (q n)) with hS
  refine ⟨fun n => Polynomial.X * coeff n S, fun n => ?_, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Polynomial.coeff_X_mul, hS, coeffDef_68, coeff_mk]
    exact poly_coeff_eq_zero_lem_18 q n n N (by omega)
  · intro K _ _ u φ hu
    set f : Polynomial ℚ →+* K := (Polynomial.aeval u).toRingHom with hf
    set h_step_hyp_19380 := map f S with h_step_hyp_25816
    have hfC : ∀ a : ℚ, f (Polynomial.C a) = (a : K) := by
      intro a; simp [hf, Polynomial.aeval_C]
    have hfX : f Polynomial.X = u := by simp [hf]
    have hKsub : X ^ 2 ∣ h_step_hyp_19380 - X := by
      have := core_arithmetic_dvd_lem_32 f (core_arithmetic_dvd_lem_156 (Polynomial.C sq) (Polynomial.C h_step_hyp_39936)
        (Polynomial.C h_step_hyp_4622) Polynomial.X (fun n => Polynomial.C (q n)))
      simpa [map_sub, map_X] using this
    set submoduleMatrixSubmoduleDef : K := 2 * (j₀ : K) - 1728 with hsK
    set h_step_hyp_7088 : K := 2 * (j₀ : K) - 1968 with h_eq_hyp_9078
    set h_step_hyp_47026 : K := (j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208 with h_step_hyp_34854
    have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : f (Polynomial.C sq) = submoduleMatrixSubmoduleDef := by rw [hfC]; push_cast [hsq, hsK]; ring
    have h_step_hyp_47102 : f (Polynomial.C h_step_hyp_39936) = h_step_hyp_7088 := by rw [hfC]; push_cast [h_step_hyp_10128, h_eq_hyp_9078]; ring
    have h_step_hyp_42326 : f (Polynomial.C h_step_hyp_4622) = h_step_hyp_47026 := by rw [hfC]; push_cast [h_step_hyp_59172, h_step_hyp_34854]; ring
    have h_step_hyp_26958 : coreArithmeticDef_1070 submoduleMatrixSubmoduleDef h_step_hyp_7088 h_step_hyp_47026 u h_step_hyp_19380 = 0 := by
      have := congrArg (map f) (core_arithmetic_eq_zero_lem_112 (Polynomial.C sq) (Polynomial.C h_step_hyp_39936)
        (Polynomial.C h_step_hyp_4622) Polynomial.X (fun n => Polynomial.C (q n)) hL)
      rw [core_arithmetic_eq_lem_11406, map_zero, polynomial_rings_eq_of_mvpoly_poly_lem_1140, h_step_hyp_47102, h_step_hyp_42326, hfX] at this
      exact this
    have hLK : ∀ n, 2 ≤ n → coreArithmeticDef_2138 submoduleMatrixSubmoduleDef h_step_hyp_47026 n * (q n : K) = 1 := by
      intro n hn
      have e : coreArithmeticDef_2138 submoduleMatrixSubmoduleDef h_step_hyp_47026 n = ((coreArithmeticDef_2138 sq h_step_hyp_4622 n : ℚ) : K) := by
        rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1140, ← h_step_hyp_42326, hfC, hfC]; simp [coreArithmeticDef_2138]
      rw [e, hq]
      simp only [Rat.cast_inv]
      exact mul_inv_cancel₀ (Rat.cast_ne_zero.2 (core_arithmetic_ne_zero_lem_498 hj hn))
    have huniq := fun {ψ} (h1 : X ^ 2 ∣ ψ - X) (h2 : coreArithmeticDef_1070 submoduleMatrixSubmoduleDef h_step_hyp_7088 h_step_hyp_47026 u ψ = 0) =>
      core_arithmetic_eq_lem_24998 submoduleMatrixSubmoduleDef h_step_hyp_7088 h_step_hyp_47026 u (fun n => (q n : K)) hLK h1 hKsub h2 h_step_hyp_26958
    have hcoeff : ∀ n, Polynomial.aeval u (Polynomial.X * coeff n S) = coeff n (C u * h_step_hyp_19380) := by
      intro n; simp [coeff_C_mul, h_step_hyp_25816, coeff_map, hf]
    simp only [hcoeff]
    have val_fld_4990 : (C (u ^ 4) : K⟦X⟧) ≠ 0 := by
      intro h; apply hu
      have := congrArg (coeff 0) h
      simpa using this
    constructor
    · rintro ⟨h0, h1, heq⟩
      set ψ := C u⁻¹ * φ with hψ
      have hφ : φ = C u * ψ := by
        rw [hψ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
      have h_step_hyp_50860 : coreArithmeticDef_1070 submoduleMatrixSubmoduleDef h_step_hyp_7088 h_step_hyp_47026 u ψ = 0 := by
        have e := core_arithmetic_eq_lem_16518 K hj u ψ _ _ φ hφ rfl rfl
        rw [heq _ _ rfl rfl, sub_self] at e
        exact (mul_eq_zero.1 e.symm).resolve_left val_fld_4990
      have hsub : X ^ 2 ∣ ψ - X := by
        rw [X_pow_dvd_iff]
        intro m hm
        interval_cases m
        · simp [hψ, h0]
        · simp [hψ, coeff_C_mul, h1, hu]
      rw [hφ, huniq hsub h_step_hyp_50860]
      intro n; rfl
    · intro h
      have hφ : φ = C u * h_step_hyp_19380 := by ext n; exact h n
      obtain ⟨h0, h1⟩ := coeff_eq_zero_lem_36 hKsub
      refine ⟨by rw [hφ, map_mul, h0, mul_zero], by rw [hφ, coeff_C_mul, h1, mul_one], ?_⟩
      intro x y hx hy
      have e := core_arithmetic_eq_lem_16518 K hj u h_step_hyp_19380 x y φ hφ hx hy
      rw [h_step_hyp_26958, mul_zero] at e
      exact sub_eq_zero.1 e

end Corollaries
