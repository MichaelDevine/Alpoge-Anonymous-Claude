import Proofs.ArtinGalois.ArtinGaloisNs304MatrixLinearNs232

noncomputable section

namespace Arithmetic2.ArtinGaloisNs304

open Classical Arithmetic2.CoreArithmeticNs2070 Polynomial IntermediateField Module

namespace ArtinGaloisNs892

theorem artin_galois_eq_lem_4178 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    neg_neg]
  rfl

theorem artin_galois_le_of_val_lem (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem artin_galois_ne_zero_lem_252 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : IsPolynomialRingsIffPred48 (γ * δ) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  change -(ofLex (Multiplicative.toAdd a + Multiplicative.toAdd b)).2 = _
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  simp only [IsPolynomialRingsIffPred48, one_ne_zero, ↓reduceDIte]
  rfl

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem artin_galois_eq_lem_5784 {u : Valuation F Γ} (hu : Place K u) {g : F} (hg : g ≠ 0) :
    u g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -IsPolynomialRingsIffPred48 (u g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  have h := artin_galois_eq_lem_4178 (u g) ((Valuation.ne_zero_iff u).mpr hg)
  rwa [hu.1 g] at h

theorem artin_galois_le_lem_3524 {u : Valuation F Γ} (hu : Place K u) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    u g ≤ u h ↔ IsPolynomialRingsIffPred48 (u h) ≤ IsPolynomialRingsIffPred48 (u g) := by
  have e1 := artin_galois_eq_lem_5784 hu hg
  have e2 := artin_galois_eq_lem_5784 hu hh
  constructor
  · intro h1
    rw [e1, e2, artin_galois_le_of_val_lem] at h1
    omega
  · intro h1
    rw [e1, e2, artin_galois_le_of_val_lem]
    omega

theorem artin_galois_eq_lem_1544 {u : Valuation F Γ} (hu : Place K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [artin_galois_eq_lem_5784 hu h0, hu.2 c]
  rfl

theorem artin_galois_iff_lem_338 {u : Valuation F Γ} (hu : Place K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [artin_galois_eq_lem_1544 hu hc]

theorem artin_galois_iff_lem_82 {u : Valuation F Γ} (hu : Place K u) {g : F} (hg : g ≠ 0) :
    u g < 1 ↔ 0 < IsPolynomialRingsIffPred48 (u g) := by
  have h2 : u 1 ≤ u g ↔ IsPolynomialRingsIffPred48 (u g) ≤ IsPolynomialRingsIffPred48 (u 1) := artin_galois_le_lem_3524 hu one_ne_zero hg
  rw [map_one, norm_eventually_lem_12] at h2
  rw [← not_le, h2]
  omega

theorem artin_galois_eq_lem_318 {u : Valuation F Γ} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    IsPolynomialRingsIffPred48 (u (g * h)) = IsPolynomialRingsIffPred48 (u g) + IsPolynomialRingsIffPred48 (u h) := by
  rw [map_mul, artin_galois_ne_zero_lem_252 ((Valuation.ne_zero_iff u).mpr hg) ((Valuation.ne_zero_iff u).mpr hh)]

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def lam {x : F} (hx : Transcendental K x) : RatFunc K →ₐ[K] F :=
  RatFunc.liftAlgHom (aeval x) (fun P hP => mem_nonZeroDivisors_of_ne_zero (by
    intro h0
    exact nonZeroDivisors.ne_zero hP
      ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero]))))

theorem inj_eq_lem_42 {x : F} (hx : Transcendental K x) : Function.Injective (lam hx) :=
  RatFunc.liftAlgHom_injective _ (transcendental_iff_injective.mp hx)

theorem artin_galois_eq_lem_5826 {x : F} (hx : Transcendental K x) (P : K[X]) :
    lam hx (algebraMap K[X] (RatFunc K) P) = aeval x P := by
  have h := RatFunc.liftAlgHom_apply_div (K := K) (aeval x)
    (fun P hP => mem_nonZeroDivisors_of_ne_zero (by
      intro h0
      exact nonZeroDivisors.ne_zero hP
        ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero])))) P 1
  simp only [map_one, div_one] at h
  exact h

theorem artin_galois_eq_lem_5632 {x : F} (hx : Transcendental K x) : lam hx RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, artin_galois_eq_lem_5826, aeval_X]

theorem artin_galois_eq_lem_1178 {x : F} (hx : Transcendental K x) (c : K) :
    lam hx (RatFunc.C c) = algebraMap K F c := by
  rw [← RatFunc.algebraMap_eq_C]
  exact AlgHom.commutes _ _

theorem artin_galois_eq_lem_1924 {x : F} (hx : Transcendental K x) (r : RatFunc K) :
    lam hx r = aeval x r.num / aeval x r.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, artin_galois_eq_lem_5826, artin_galois_eq_lem_5826]

theorem core_arithmetic_ne_zero_lem_810 {x : F} (hx : Transcendental K x) {P : K[X]} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  intro h0
  exact hP ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero]))

theorem abelian_heights_mem_lem_32 (P Q W : K[X]) (hQ : Q ≠ 0) (hW : W.natDegree ≤ 1) :
    P ^ 2 + W * P * Q - X ^ 3 * Q ^ 2 ≠ 0 := by
  intro h
  have hR : (X ^ 3 * Q ^ 2 : K[X]).natDegree = 3 + 2 * Q.natDegree := by
    rw [natDegree_mul (by simp) (pow_ne_zero _ hQ), natDegree_X_pow, natDegree_pow]
  have hL : P ^ 2 + W * P * Q = X ^ 3 * Q ^ 2 := by linear_combination h
  have h2 : (P ^ 2).natDegree = 2 * P.natDegree := by rw [natDegree_pow]
  have h3 : (W * P * Q).natDegree ≤ 1 + P.natDegree + Q.natDegree := by
    calc (W * P * Q).natDegree ≤ (W * P).natDegree + Q.natDegree := natDegree_mul_le
      _ ≤ W.natDegree + P.natDegree + Q.natDegree := by
          have := natDegree_mul_le (p := W) (q := P); omega
      _ ≤ _ := by omega
  rcases lt_or_ge (W * P * Q).natDegree (P ^ 2).natDegree with hlt | IsSumExistsPred28
  · have := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [hL, hR, h2] at this
    omega
  · have := natDegree_add_le (P ^ 2) (W * P * Q)
    rw [hL, hR, max_eq_right IsSumExistsPred28] at this
    omega

variable {D : Derivation K F F} {α : K} {x y : F}

theorem artin_galois_eq_zero_lem_248 (hd : FinPlaceStruct8 D α x y) (r : RatFunc K) : lam hd.free r ≠ y := by
  intro hr
  have h1 : r ^ 2 + (algebraMap K (RatFunc K) α * RatFunc.X + 1) * r - RatFunc.X ^ 3 = 0 := by
    apply inj_eq_lem_42 hd.free
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, AlgHom.commutes, artin_galois_eq_lem_5632, hr]
    linear_combination hd.eq
  have hQ : r.denom ≠ 0 := r.denom_ne_zero
  have hQ' : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := by
    simpa using hQ
  apply abelian_heights_mem_lem_32 r.num r.denom (C α * X + 1) hQ (by compute_degree)
  apply (IsFractionRing.injective K[X] (RatFunc K))
  rw [← RatFunc.num_div_denom r] at h1
  field_simp at h1
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X]
  simp only [RatFunc.algebraMap_eq_C] at h1 ⊢
  linear_combination h1

theorem mvpoly_poly_val_le_lem (hd : FinPlaceStruct8 D α x y) (a b : RatFunc K)
    (h : lam hd.free a + lam hd.free b * y = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, zero_mul, add_zero] at h
    exact ⟨(map_eq_zero_iff _ (inj_eq_lem_42 hd.free)).mp h, rfl⟩
  · exfalso
    apply artin_galois_eq_zero_lem_248 hd (-a / b)
    have hb' : lam hd.free b ≠ 0 := (map_ne_zero_iff _ (inj_eq_lem_42 hd.free)).mpr hb
    rw [map_div₀, map_neg]
    field_simp
    linear_combination -h

theorem convex_measure_ne_zero_lem_100 [CharZero K] (hd : FinPlaceStruct8 D α x y) : 2 * y + algebraMap K F α * x + 1 ≠ 0 := by
  intro h
  have := (mvpoly_poly_val_le_lem hd (algebraMap K (RatFunc K) α * RatFunc.X + 1) 2
    (by simp only [map_add, map_mul, AlgHom.commutes, artin_galois_eq_lem_5632, map_one, map_ofNat]
        linear_combination h)).2
  exact two_ne_zero this

theorem CoreArithmeticNs834 [CharZero K] (hd : FinPlaceStruct8 D α x y) : D y = 3 * x ^ 2 - algebraMap K F α * y := by
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field] at h
  apply mul_left_cancel₀ (convex_measure_ne_zero_lem_100 hd)
  push_cast at h
  linear_combination h
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem submodule_abs_le_of_matrix_lem (hd : FinPlaceStruct8 D α x y) (g : F) :
    ∃ a b : RatFunc K, g = lam hd.free a + lam hd.free b * y := by
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [artin_galois_eq_lem_5632, artin_galois_eq_lem_1178]
  let S : Subalgebra K F :=
    { carrier := {g | ∃ a b : RatFunc K, g = lam hd.free a + lam hd.free b * y}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        refine ⟨a * c + b * d * RatFunc.X ^ 3,
          a * d + b * c - b * d * (algebraMap K (RatFunc K) α * RatFunc.X + 1), ?_⟩
        simp only [map_add, map_mul, map_sub, map_pow, artin_galois_eq_lem_5632, hW]
        linear_combination (lam hd.free b * lam hd.free d) * hd.eq
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
      algebraMap_mem' := fun c => ⟨algebraMap K (RatFunc K) c, 0, by simp [artin_galois_eq_lem_1178]⟩ }
  have hinv : ∀ g ∈ S, g⁻¹ ∈ S := by
    rintro _ ⟨a, b, rfl⟩
    by_cases h0 : lam hd.free a + lam hd.free b * y = 0
    · rw [h0, inv_zero]
      exact ⟨0, 0, by simp⟩
    have hc : lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
        lam hd.free (-b) * y ≠ 0 := by
      intro h1
      obtain ⟨h2, h3⟩ := mvpoly_poly_val_le_lem hd _ _ h1
      have hb : b = 0 := neg_eq_zero.mp h3
      rw [hb, zero_mul, sub_zero] at h2
      apply h0
      rw [h2, hb]
      simp
    have hN : lam hd.free (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) -
        b ^ 2 * RatFunc.X ^ 3) = (lam hd.free a + lam hd.free b * y) *
        (lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
          lam hd.free (-b) * y) := by
      simp only [map_sub, map_mul, map_pow, map_neg, artin_galois_eq_lem_5632, hW]
      linear_combination (lam hd.free b) ^ 2 * hd.eq
    refine ⟨(a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) /
        (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) - b ^ 2 * RatFunc.X ^ 3),
      -b / (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) - b ^ 2 * RatFunc.X ^ 3),
      ?_⟩
    rw [map_div₀, map_div₀, hN, div_mul_eq_mul_div, ← add_div]
    field_simp
    rw [eq_comm, div_self]
    rwa [mul_comm y]
  have hle : K⟮x, y⟯ ≤ S.toIntermediateField hinv := by
    rw [adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨RatFunc.X, 0, by simp [artin_galois_eq_lem_5632]⟩
    · exact ⟨0, 1, by simp⟩
  have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
  obtain ⟨a, b, h⟩ := hle hg
  exact ⟨a, b, h⟩

def matrix_linear_exists_lem_470 (r : RatFunc K) : RatFunc K :=
  (algebraMap K[X] (RatFunc K) (derivative r.num) * algebraMap K[X] (RatFunc K) r.denom -
    algebraMap K[X] (RatFunc K) r.num * algebraMap K[X] (RatFunc K) (derivative r.denom)) /
    algebraMap K[X] (RatFunc K) r.denom ^ 2

theorem artin_galois_eq_lem_8014 {x : F} (hx : Transcendental K x) (D : Derivation K F F) (r : RatFunc K) :
    D (lam hx r) = lam hx (matrix_linear_exists_lem_470 r) * D x := by
  have hQ : aeval x r.denom ≠ 0 := core_arithmetic_ne_zero_lem_810 hx r.denom_ne_zero
  rw [artin_galois_eq_lem_1924, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [matrix_linear_exists_lem_470, map_div₀, map_sub, map_mul, map_pow, artin_galois_eq_lem_5826, smul_eq_mul]
  field_simp

theorem artin_galois_eq_lem_2412 [CharZero K] (r : RatFunc K) (h : matrix_linear_exists_lem_470 r = 0) :
    ∃ c : K, r = algebraMap K (RatFunc K) c := by
  have hQ : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := by simpa using r.denom_ne_zero
  have h1 : derivative r.num * r.denom - r.num * derivative r.denom = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [matrix_linear_exists_lem_470, div_eq_zero_iff] at h
    rcases h with h | h
    · simpa [map_sub, map_mul] using h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hQ
  have h2 : r.denom ∣ derivative r.denom * r.num :=
    ⟨derivative r.num, by linear_combination -h1⟩
  have h3 : r.denom ∣ derivative r.denom :=
    (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_right h2
  have h4 : derivative r.denom = 0 := Polynomial.dvd_derivative_iff.mp h3
  have h5 : derivative r.num = 0 := by
    rw [h4, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right r.denom_ne_zero
  have core_arithmetic_eq_lem_23628 := Polynomial.derivative_eq_zero.mp h5
  have h7 := Polynomial.derivative_eq_zero.mp h4
  have h_dvd_hyp_98 : r.denom = 1 := (Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom r)).mp h7
  refine ⟨r.num.coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [h_dvd_hyp_98, eq_C_of_natDegree_eq_zero core_arithmetic_eq_lem_23628, map_one, div_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, coeff_C_zero]
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem artin_galois_eq_zero_of_nat_deg_lem_2 (P Q f : K[X]) (c : K) (hQ : Q ≠ 0) (hf : f.natDegree = 3)
    (h : P ^ 2 * f = C c * Q ^ 2) : P = 0 := by
  by_contra hP
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hf
    omega
  have hL : (P ^ 2 * f).natDegree = 2 * P.natDegree + 3 := by
    rw [natDegree_mul (pow_ne_zero _ hP) core_arithmetic_eq_zero_lem_46, natDegree_pow, hf]
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul] at h
    exact mul_ne_zero (pow_ne_zero _ hP) core_arithmetic_eq_zero_lem_46 h
  · have hR : (C c * Q ^ 2).natDegree = 2 * Q.natDegree := by
      rw [natDegree_C_mul hc, natDegree_pow]
    rw [h, hR] at hL
    omega

theorem artin_galois_exists_lem_182 : matrix_linear_exists_lem_470 (0 : RatFunc K) = 0 := by simp [matrix_linear_exists_lem_470]

theorem schemes_curves_eq_zero_lem_152 [CharZero K] (hd : FinPlaceStruct8 D α x y) (g : F) (hg : D g = 0) :
    ∃ c : K, g = algebraMap K F c := by
  obtain ⟨a, b, rfl⟩ := submodule_abs_le_of_matrix_lem hd g
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [artin_galois_eq_lem_5632, artin_galois_eq_lem_1178]
  have he := convex_measure_ne_zero_lem_100 hd
  have key : lam hd.free (matrix_linear_exists_lem_470 a * (algebraMap K (RatFunc K) α * RatFunc.X + 1) +
      2 * RatFunc.X ^ 3 * matrix_linear_exists_lem_470 b + 3 * RatFunc.X ^ 2 * b) +
      lam hd.free (2 * matrix_linear_exists_lem_470 a - (algebraMap K (RatFunc K) α * RatFunc.X + 1) * matrix_linear_exists_lem_470 b -
        algebraMap K (RatFunc K) α * b) * y = 0 := by
    rw [← hg]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, artin_galois_eq_lem_8014 hd.free D, hd.field, CoreArithmeticNs834 hd,
      map_mul, map_sub, map_pow, map_ofNat, artin_galois_eq_lem_5632, hW, AlgHom.commutes]
    linear_combination (-2 * lam hd.free (matrix_linear_exists_lem_470 b)) * hd.eq
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := mvpoly_poly_val_le_lem hd _ _ key
  have K1 := congrArg (lam hd.free) linear_recurrence_eq_lem_486
  have K2 := congrArg (lam hd.free) linear_recurrence_eq_lem_500
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, artin_galois_eq_lem_5632, hW, AlgHom.commutes,
    map_zero] at K1 K2
  have h4 : D (4 : F) = 0 := by
    have := D.map_algebraMap (4 : K)
    rwa [map_ofNat] at this
  have hD0 : D (lam hd.free (b ^ 2 * ((algebraMap K (RatFunc K) α * RatFunc.X + 1) ^ 2 +
      4 * RatFunc.X ^ 3))) = 0 := by
    simp only [map_mul, map_pow, map_add, map_ofNat, hW, artin_galois_eq_lem_5632]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_mul, smul_eq_mul,
      nsmul_eq_mul, artin_galois_eq_lem_8014 hd.free D, hd.field, Derivation.map_algebraMap, map_ofNat,
      Derivation.map_one_eq_zero, h4]
    push_cast
    linear_combination (4 * (2 * y + algebraMap K F α * x + 1) * lam hd.free b) * K1 -
      (2 * (2 * y + algebraMap K F α * x + 1) * lam hd.free b * (algebraMap K F α * x + 1)) * K2
  rw [artin_galois_eq_lem_8014 hd.free D, hd.field] at hD0
  have hr := (map_eq_zero_iff _ (inj_eq_lem_42 hd.free)).mp ((mul_eq_zero.mp hD0).resolve_right he)
  obtain ⟨c, hc⟩ := artin_galois_eq_lem_2412 _ hr
  have hb : b = 0 := by
    have hQ' : algebraMap K[X] (RatFunc K) b.denom ≠ 0 := by simpa using b.denom_ne_zero
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : b.num ^ 2 * ((C α * X + 1) ^ 2 + 4 * X ^ 3) = C c * b.denom ^ 2 := by
      apply RatFunc.algebraMap_injective K
      rw [← RatFunc.num_div_denom b] at hc
      field_simp at hc
      simp only [map_add, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      simp only [RatFunc.algebraMap_eq_C] at hc
      linear_combination hc
    have := artin_galois_eq_zero_of_nat_deg_lem_2 _ _ _ c b.denom_ne_zero (by compute_degree!) matrix_linear_eq_of_mvpoly_poly_lem_444
    exact RatFunc.num_eq_zero_iff.mp this
  subst hb
  have ha : matrix_linear_exists_lem_470 a = 0 := by
    have : (2 : RatFunc K) * matrix_linear_exists_lem_470 a = 0 := by
      simp only [artin_galois_exists_lem_182, mul_zero, sub_zero] at linear_recurrence_eq_lem_500
      linear_combination linear_recurrence_eq_lem_500
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  obtain ⟨c, rfl⟩ := artin_galois_eq_lem_2412 a ha
  exact ⟨c, by simp [artin_galois_eq_lem_1178]⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem val_le_lem_234 {u : Valuation F Γ} (hu : Place K u) {p q : F} (hp : u p ≤ 1) (hq : u q ≤ 1) :
    ∀ a ∈ Algebra.adjoin K {p, q}, u a ≤ 1 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => exact artin_galois_iff_lem_338 hu c
  | add a b _ _ ha hb => exact (u.map_add a b).trans (max_le ha hb)
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_le_one' ha hb

theorem artin_galois_mem_lem_744 (D : Derivation K F F) {p q : F} (hp : D p ∈ Algebra.adjoin K {p, q})
    (hq : D q ∈ Algebra.adjoin K {p, q}) :
    ∀ a ∈ Algebra.adjoin K {p, q}, D a ∈ Algebra.adjoin K {p, q} := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => rw [D.map_algebraMap]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem artin_galois_exists_lem_186 {p q : F} (p0 q0 : K) :
    ∀ a ∈ Algebra.adjoin K {p, q}, ∃ c : K, ∃ A ∈ Algebra.adjoin K {p, q},
      ∃ B ∈ Algebra.adjoin K {p, q},
      a = algebraMap K F c + (p - algebraMap K F p0) * A + (q - algebraMap K F q0) * B := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact ⟨p0, 1, one_mem _, 0, zero_mem _, by ring⟩
    · exact ⟨q0, 0, zero_mem _, 1, one_mem _, by ring⟩
  | algebraMap c => exact ⟨c, 0, zero_mem _, 0, zero_mem _, by ring⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, A, hA, B, hB, rfl⟩ := ha
    obtain ⟨c', A', hA', B', hB', rfl⟩ := hb
    exact ⟨c + c', A + A', add_mem hA hA', B + B', add_mem hB hB', by rw [map_add]; ring⟩
  | mul a b _ hb' ha hb =>
    obtain ⟨c, A, hA, B, hB, rfl⟩ := ha
    obtain ⟨c', A', hA', B', hB', rfl⟩ := hb
    refine ⟨c * c', A * (algebraMap K F c' + (p - algebraMap K F p0) * A' +
        (q - algebraMap K F q0) * B') + algebraMap K F c * A',
      add_mem (mul_mem hA hb') (mul_mem (Subalgebra.algebraMap_mem _ c) hA'),
      B * (algebraMap K F c' + (p - algebraMap K F p0) * A' + (q - algebraMap K F q0) * B') +
        algebraMap K F c * B',
      add_mem (mul_mem hB hb') (mul_mem (Subalgebra.algebraMap_mem _ c) hB'), ?_⟩
    rw [map_mul]
    ring

theorem artin_galois_le_lem_1750 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem artin_galois_le_lem_492 {u : Valuation F Γ} (hu : Place K u) {p : F} {p0 : K}
    (h : u (p - algebraMap K F p0) ≤ 1) : u p ≤ 1 := by
  have e : p = (p - algebraMap K F p0) + algebraMap K F p0 := by ring
  rw [e]
  exact (u.map_add _ _).trans (max_le h (artin_galois_iff_lem_338 hu p0))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem artin_galois_eq_lem_7100 {u : Valuation F Γ} (hu : Place K u) (D : Derivation K F F) {p q π : F}
    {p0 q0 : K} (matrix_linear_eq_lem_8968 : u (p - algebraMap K F p0) < 1) (h_step_hyp_20832 : u (q - algebraMap K F q0) < 1)
    (nat_deg_lt_fld_2 : π ≠ 0) (hπ : u π < 1) {S1 T1 CoreArithmeticNs2740 MatrixLinearNs352 : F}
    (hS1 : S1 ∈ Algebra.adjoin K {p, q}) (val_fld_5822 : T1 ∈ Algebra.adjoin K {p, q})
    (hS2 : CoreArithmeticNs2740 ∈ Algebra.adjoin K {p, q}) (val_fld_6406 : MatrixLinearNs352 ∈ Algebra.adjoin K {p, q})
    (hu1 : u S1 = 1) (hu2 : u CoreArithmeticNs2740 = 1)
    (h1 : (p - algebraMap K F p0) * S1 = π * T1) (h2 : (q - algebraMap K F q0) * CoreArithmeticNs2740 = π * MatrixLinearNs352)
    (h_eq_hyp_7502 : ∀ g, ∃ a ∈ Algebra.adjoin K {p, q}, ∃ b ∈ Algebra.adjoin K {p, q}, g = a / b)
    (h_step_hyp_15138 : D p ∈ Algebra.adjoin K {p, q}) (h_step_hyp_14018 : D q ∈ Algebra.adjoin K {p, q}) :
    ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  have hle := val_le_lem_234 hu (artin_galois_le_lem_492 hu matrix_linear_eq_lem_8968.le) (artin_galois_le_lem_492 hu h_step_hyp_20832.le)
  have hm : ∀ a ∈ Algebra.adjoin K {p, q}, u a < 1 →
      ∃ a' ∈ Algebra.adjoin K {p, q}, ∃ s ∈ Algebra.adjoin K {p, q}, u s = 1 ∧ a * s = π * a' := by
    intro a ha hlt
    obtain ⟨c, A, hA, B, hB, rfl⟩ := artin_galois_exists_lem_186 p0 q0 a ha
    have hc : c = 0 := by
      by_contra hc
      have h_prod_mem_hyp_4 : u ((p - algebraMap K F p0) * A + (q - algebraMap K F q0) * B) < 1 := by
        apply lt_of_le_of_lt (u.map_add _ _)
        apply max_lt
        · rw [map_mul]; exact artin_galois_le_lem_1750 matrix_linear_eq_lem_8968 (hle A hA)
        · rw [map_mul]; exact artin_galois_le_lem_1750 h_step_hyp_20832 (hle B hB)
      have polynomial_rings_eq_lem_148 : u (algebraMap K F c) < 1 := by
        have e : algebraMap K F c = (algebraMap K F c + (p - algebraMap K F p0) * A +
            (q - algebraMap K F q0) * B) - ((p - algebraMap K F p0) * A +
            (q - algebraMap K F q0) * B) := by ring
        rw [e]
        exact lt_of_le_of_lt (u.map_sub _ _) (max_lt hlt h_prod_mem_hyp_4)
      rw [artin_galois_eq_lem_1544 hu hc] at polynomial_rings_eq_lem_148
      exact lt_irrefl _ polynomial_rings_eq_lem_148
    subst hc
    refine ⟨T1 * A * CoreArithmeticNs2740 + MatrixLinearNs352 * B * S1,
      add_mem (mul_mem (mul_mem val_fld_5822 hA) hS2) (mul_mem (mul_mem val_fld_6406 hB) hS1),
      S1 * CoreArithmeticNs2740, mul_mem hS1 hS2, by rw [map_mul, hu1, hu2, one_mul], ?_⟩
    rw [map_zero, zero_add]
    linear_combination (A * CoreArithmeticNs2740) * h1 + (B * S1) * h2
  have matrix_linear_eq_lem_1488 : ∀ b ∈ Algebra.adjoin K {p, q}, b ≠ 0 → 0 ≤ IsPolynomialRingsIffPred48 (u b) := fun b hb polynomial_rings_eq_lem_496 => by
    have h := (artin_galois_le_lem_3524 hu polynomial_rings_eq_lem_496 one_ne_zero).mp (by rw [map_one]; exact hle b hb)
    rwa [map_one, norm_eventually_lem_12] at h
  have h_step_hyp_60996 : 0 < IsPolynomialRingsIffPred48 (u π) := (artin_galois_iff_lem_82 hu nat_deg_lt_fld_2).mp hπ
  have hdesc : ∀ n : ℕ, ∀ a ∈ Algebra.adjoin K {p, q}, ∀ b ∈ Algebra.adjoin K {p, q}, b ≠ 0 →
      IsPolynomialRingsIffPred48 (u b) ≤ n → u (a / b) ≤ 1 →
      ∃ a' ∈ Algebra.adjoin K {p, q}, ∃ s ∈ Algebra.adjoin K {p, q}, u s = 1 ∧ a / b = a' / s := by
    intro n
    induction n with
    | zero =>
      intro a ha b hb polynomial_rings_eq_lem_496 hn _
      refine ⟨a, ha, b, hb, ?_, rfl⟩
      apply le_antisymm (hle b hb)
      have := (artin_galois_le_lem_3524 hu one_ne_zero polynomial_rings_eq_lem_496).mpr (by rw [map_one, norm_eventually_lem_12]; omega)
      rwa [map_one] at this
    | succ n ih =>
      intro a ha b hb polynomial_rings_eq_lem_496 hn hab
      by_cases hb1 : u b = 1
      · exact ⟨a, ha, b, hb, hb1, rfl⟩
      have h_val_lt_hyp_30 : u b < 1 := lt_of_le_of_ne (hle b hb) hb1
      obtain ⟨b', hb', s, hs, hus, hbs⟩ := hm b hb h_val_lt_hyp_30
      have hs0 : s ≠ 0 := by
        intro h; rw [h, map_zero] at hus; exact zero_ne_one hus
      have h_ne_zero_hyp_1856 : b' ≠ 0 := by
        intro h; rw [h, mul_zero] at hbs; exact mul_ne_zero polynomial_rings_eq_lem_496 hs0 hbs
      by_cases ha0 : a = 0
      · exact ⟨0, zero_mem _, 1, one_mem _, by rw [map_one], by rw [ha0, zero_div, zero_div]⟩
      have halt : u a < 1 := by
        have e : u a = u (a / b) * u b := by rw [← map_mul, div_mul_cancel₀ _ polynomial_rings_eq_lem_496]
        rw [e, mul_comm]
        exact artin_galois_le_lem_1750 h_val_lt_hyp_30 hab
      obtain ⟨a', ha', s', hs', h_eq_hyp_7826, convex_measure_prop_lem_1812⟩ := hm a ha halt
      have h_mvpoly_poly_ne_zero_hyp_22 : s' ≠ 0 := by
        intro h; rw [h, map_zero] at h_eq_hyp_7826; exact zero_ne_one h_eq_hyp_7826
      have heq : a / b = (a' * s) / (s' * b') := by
        rw [div_eq_div_iff polynomial_rings_eq_lem_496 (mul_ne_zero h_mvpoly_poly_ne_zero_hyp_22 h_ne_zero_hyp_1856)]
        apply mul_left_cancel₀ nat_deg_lt_fld_2
        linear_combination (π * b') * convex_measure_prop_lem_1812 - (π * a') * hbs
      have h_step_hyp_47100 : IsPolynomialRingsIffPred48 (u b) = IsPolynomialRingsIffPred48 (u π) + IsPolynomialRingsIffPred48 (u b') := by
        have := congrArg (fun z => IsPolynomialRingsIffPred48 (u z)) hbs
        rw [artin_galois_eq_lem_318 polynomial_rings_eq_lem_496 hs0, artin_galois_eq_lem_318 nat_deg_lt_fld_2 h_ne_zero_hyp_1856, hus, norm_eventually_lem_12, add_zero] at this
        exact this
      rw [heq]
      refine ih (a' * s) (mul_mem ha' hs) (s' * b') (mul_mem hs' hb') (mul_ne_zero h_mvpoly_poly_ne_zero_hyp_22 h_ne_zero_hyp_1856)
        ?_ (heq ▸ hab)
      rw [artin_galois_eq_lem_318 h_mvpoly_poly_ne_zero_hyp_22 h_ne_zero_hyp_1856, h_eq_hyp_7826, norm_eventually_lem_12, zero_add]
      omega
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := h_eq_hyp_7502 g
  by_cases polynomial_rings_eq_lem_496 : b = 0
  · rw [polynomial_rings_eq_lem_496, div_zero, map_zero, map_zero]
    exact zero_le
  obtain ⟨a', ha', s, hs, hus, he⟩ :=
    hdesc (IsPolynomialRingsIffPred48 (u b)).toNat a ha b hb polynomial_rings_eq_lem_496 (by have := matrix_linear_eq_lem_1488 b hb polynomial_rings_eq_lem_496; omega) hg
  have hs0 : s ≠ 0 := by
    intro h; rw [h, map_zero] at hus; exact zero_ne_one hus
  rw [he, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul]
  have hinv : u (s⁻¹ ^ 2) = 1 := by rw [map_pow, map_inv₀, hus, inv_one, one_pow]
  rw [hinv, one_mul]
  refine (u.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact mul_le_one' (hle s hs) (hle _ (artin_galois_mem_lem_744 D h_step_hyp_15138 h_step_hyp_14018 a' ha'))
  · rw [map_mul]; exact mul_le_one' (hle a' ha') (hle _ (artin_galois_mem_lem_744 D h_step_hyp_15138 h_step_hyp_14018 s hs))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem artin_galois_iff_lem_612 {u : Valuation F Γ} (hu : Place K u) {g : F} (hg : g ≠ 0) :
    1 < u g ↔ IsPolynomialRingsIffPred48 (u g) < 0 := by
  have h2 : u g ≤ u 1 ↔ IsPolynomialRingsIffPred48 (u 1) ≤ IsPolynomialRingsIffPred48 (u g) := artin_galois_le_lem_3524 hu hg one_ne_zero
  rw [map_one, norm_eventually_lem_12] at h2
  rw [← not_le, h2]
  omega

theorem artin_galois_eq_zero_lem_676 {u : Valuation F Γ} (hu : Place K u) {g : F} (h : u (g * g) ≤ u g) : u g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have h1 := (artin_galois_le_lem_3524 hu (mul_ne_zero hg hg) hg).mp h
  rw [artin_galois_eq_lem_318 hg hg] at h1
  have h2 := (artin_galois_le_lem_3524 hu hg one_ne_zero).mpr (by rw [map_one, norm_eventually_lem_12]; omega)
  rwa [map_one] at h2

theorem artin_galois_le_lem_136 {u : Valuation F Γ} (hu : Place K u) {g : F} (h : u (g * g * g) ≤ u g) :
    u g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have h1 := (artin_galois_le_lem_3524 hu (mul_ne_zero (mul_ne_zero hg hg) hg) hg).mp h
  rw [artin_galois_eq_lem_318 (mul_ne_zero hg hg) hg, artin_galois_eq_lem_318 hg hg] at h1
  have h2 := (artin_galois_le_lem_3524 hu hg one_ne_zero).mpr (by rw [map_one, norm_eventually_lem_12]; omega)
  rwa [map_one] at h2

variable {D : Derivation K F F} {α : K} {x y : F}

theorem artin_galois_ne_zero_lem_806 {α x0 sumDef_200 : K} (hα : α ^ 3 ≠ 27) (h0 : sumDef_200 ^ 2 + α * x0 * sumDef_200 + sumDef_200 = x0 ^ 3)
    (h1 : 2 * sumDef_200 + α * x0 + 1 = 0) : 3 * x0 ^ 2 - α * sumDef_200 ≠ 0 := by
  intro h2
  have hx3 : x0 ^ 3 = -sumDef_200 ^ 2 := by linear_combination sumDef_200 * h1 - h0
  have hy : sumDef_200 * (sumDef_200 - 1) = 0 := by linear_combination -(x0 * h2) - sumDef_200 * h1 + 3 * hx3
  rcases mul_eq_zero.mp hy with hy | hy
  · subst hy
    have : x0 = 0 := by
      have : x0 ^ 3 = 0 := by linear_combination hx3
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst this
    norm_num at h1
  · have hy1 : sumDef_200 = 1 := by linear_combination hy
    subst hy1
    apply hα
    have hax : α * x0 = -3 :=     by linear_combination h1
    have : (α * x0) ^ 3 = α ^     3 * x0 ^ 3 := by ring
    rw [hax, hx3] at this
    linear_combination this

theorem abelian_heights_le_lem_518 {u : Valuation F Γ} (hu : Place K u) (hd : FinPlaceStruct8 D α x y) (hx : u x ≤ 1) :
    u y ≤ 1 := by
  by_contra hy
  push Not at hy
  apply absurd _ (not_le.mpr hy)
  apply artin_galois_eq_zero_lem_676 hu
  have e : y * y = x ^ 3 - (algebraMap K F α * x + 1) * y := by linear_combination hd.eq
  rw [e]
  refine (u.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le
  · rw [map_mul]
    apply mul_le_of_le_one_left'
    refine (u.map_add _ _).trans (max_le ?_ (by rw [map_one]))
    rw [map_mul]; exact mul_le_one' (artin_galois_iff_lem_338 hu α) hx

theorem artin_galois_lt_lem_448 {u : Valuation F Γ} (hu : Place K u) (hd : FinPlaceStruct8 D α x y) (hx : 1 < u x) :
    1 < u y := by
  by_contra hy
  push Not at hy
  apply absurd _ (not_le.mpr hx)
  apply artin_galois_le_lem_136 hu
  have e : x * x * x = y * y + (algebraMap K F α * x + 1) * y := by linear_combination -hd.eq
  rw [e]
  refine (u.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact (mul_le_one' hy hy).trans hx.le
  · rw [map_mul]
    refine (mul_le_of_le_one_right' hy).trans ?_
    refine (u.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left' (artin_galois_iff_lem_338 hu α)
    · rw [map_one]; exact hx.le
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem artin_galois_lt_lem_814 {u : Valuation F Γ} (hu : Place K u) (hd : FinPlaceStruct8 D α x y) (hx : 1 < u x) :
    u (y⁻¹) < 1 ∧ u (x * y⁻¹) < 1 := by
  have hy := artin_galois_lt_lem_448 hu hd hx
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [map_zero] at hy; exact absurd hy (not_lt.mpr zero_le)
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hx; exact absurd hx (not_lt.mpr zero_le)
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
  have h_step_hyp_60694 : 0 < IsPolynomialRingsIffPred48 (u y⁻¹) := by
    have h1 := artin_galois_eq_lem_318 (u := u) hs0 hy0
    rw [inv_mul_cancel₀ hy0, map_one, norm_eventually_lem_12] at h1
    have := (artin_galois_iff_lem_612 hu hy0).mp hy
    omega
  have hs : u y⁻¹ < 1 := (artin_galois_iff_lem_82 hu hs0).mpr h_step_hyp_60694
  refine ⟨hs, ?_⟩
  have matrix_linear_exists_lem_1318 : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 hs0
  by_contra ht
  push Not at ht
  have h_step_hyp_40806 : IsPolynomialRingsIffPred48 (u (x * y⁻¹)) ≤ 0 := by
    have := (artin_galois_le_lem_3524 hu one_ne_zero matrix_linear_exists_lem_1318).mp (by rwa [map_one])
    rwa [map_one, norm_eventually_lem_12] at this
  have e : x * y⁻¹ * (x * y⁻¹) * x = 1 + algebraMap K F α * (x * y⁻¹) + y⁻¹ := by
    field_simp
    linear_combination -hd.eq
  have hle : u (x * y⁻¹ * (x * y⁻¹) * x) ≤ u (x * y⁻¹) := by
    rw [e]
    refine (u.map_add _ _).trans (max_le ((u.map_add _ _).trans (max_le (by rwa [map_one]) ?_))
      (hs.le.trans ht))
    rw [map_mul]
    exact mul_le_of_le_one_left' (artin_galois_iff_lem_338 hu α)
  have h1 := (artin_galois_le_lem_3524 hu (mul_ne_zero (mul_ne_zero matrix_linear_exists_lem_1318 matrix_linear_exists_lem_1318) hx0) matrix_linear_exists_lem_1318).mp hle
  rw [artin_galois_eq_lem_318 (mul_ne_zero matrix_linear_exists_lem_1318 matrix_linear_exists_lem_1318) hx0, artin_galois_eq_lem_318 matrix_linear_exists_lem_1318 matrix_linear_exists_lem_1318] at h1
  have := (artin_galois_iff_lem_612 hu hx0).mp hx
  omega

theorem nat_deg_ne_zero_lem_36 [IsAlgClosed K] {u : Valuation F Γ} (hu : Place K u) {x : F} (hx1 : u x ≤ 1)
    (hx : ∀ c : K, ¬ u (x - algebraMap K F c) < 1) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree ≤ n → P ≠ 0 → u (aeval x P) = 1 := by
  have matrixLinearDef_1242 : ∀ c : K, u (x - algebraMap K F c) = 1 := fun c =>
    le_antisymm ((u.map_sub _ _).trans (max_le hx1 (artin_galois_iff_lem_338 hu c))) (not_lt.mp (hx c))
  intro n
  induction n with
  | zero =>
    intro P hP hP0
    rw [eq_C_of_natDegree_le_zero hP, aeval_C]
    apply artin_galois_eq_lem_1544 hu
    intro h0
    apply hP0
    rw [eq_C_of_natDegree_le_zero hP, h0, C_0]
  | succ n ih =>
    intro P hP hP0
    by_cases hd : P.natDegree = 0
    · exact ih P (by omega) hP0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P
      (by rw [degree_eq_natDegree hP0]; exact_mod_cast hd)
    have h_step_hyp_1450 := mul_divByMonic_eq_iff_isRoot.mpr hr
    have h_ne_zero_hyp_604 : P /ₘ (X - C r) ≠ 0 := by
      intro h; rw [h, mul_zero] at h_step_hyp_1450; exact hP0 h_step_hyp_1450.symm
    have h_step_hyp_19510 : (P /ₘ (X - C r)).natDegree ≤ n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
    rw [← h_step_hyp_1450, map_mul, map_mul, ih _ h_step_hyp_19510 h_ne_zero_hyp_604, map_sub, aeval_X, aeval_C, matrixLinearDef_1242, mul_one]

theorem artin_galois_le_lem_1016 [IsAlgClosed K] {u : Valuation F Γ} (hu : Place K u) (hd : FinPlaceStruct8 D α x y)
    (hx1 : u x ≤ 1) (hx : ∀ c : K, ¬ u (x - algebraMap K F c) < 1) (g : F) : u g ≤ 1 := by
  have val_fld_4140 : ∀ r : RatFunc K, u (lam hd.free r) ≤ 1 := by
    intro r
    by_cases hr : r = 0
    · simp [hr]
    rw [artin_galois_eq_lem_1924, map_div₀, nat_deg_ne_zero_lem_36 hu hx1 hx _ _ le_rfl (mt RatFunc.num_eq_zero_iff.mp hr),
      nat_deg_ne_zero_lem_36 hu hx1 hx _ _ le_rfl r.denom_ne_zero, div_one]
  obtain ⟨a, b, rfl⟩ := submodule_abs_le_of_matrix_lem hd g
  refine (u.map_add _ _).trans (max_le (val_fld_4140 a) ?_)
  rw [map_mul]
  exact mul_le_one' (val_fld_4140 b) (abelian_heights_le_lem_518 hu hd hx1)

theorem artin_galois_lt_lem_436 [IsAlgClosed K] {u : Valuation F Γ} (hu : Place K u) (hd : FinPlaceStruct8 D α x y)
    {x0 : K} (hx0 : u (x - algebraMap K F x0) < 1) :
    ∃ sumDef_200 : K, sumDef_200 ^ 2 + α * x0 * sumDef_200 + sumDef_200 = x0 ^ 3 ∧ u (y - algebraMap K F sumDef_200) < 1 := by
  have hx1 : u x ≤ 1 := artin_galois_le_lem_492 hu hx0.le
  have hy1 : u y ≤ 1 := abelian_heights_le_lem_518 hu hd hx1
  have IsPolyCoeffNatDegLePred6 : (X ^ 2 + C (α * x0 + 1) * X - C (x0 ^ 3) : K[X]).degree = 2 := by
    compute_degree!
  obtain ⟨core_arithmetic_le_lem_1694, h_step_hyp_44022⟩ := IsAlgClosed.exists_root
    (X ^ 2 + C (α * x0 + 1) * X - C (x0 ^ 3) : K[X]) (by rw [IsPolyCoeffNatDegLePred6]; norm_num)
  have h1 : core_arithmetic_le_lem_1694 ^ 2 + α * x0 * core_arithmetic_le_lem_1694 + core_arithmetic_le_lem_1694 = x0 ^ 3 := by
    simp only [IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h_step_hyp_44022
    linear_combination h_step_hyp_44022
  have h2 : (-(α * x0 + 1) - core_arithmetic_le_lem_1694) ^ 2 + α * x0 * (-(α * x0 + 1) - core_arithmetic_le_lem_1694) + (-(α * x0 + 1) - core_arithmetic_le_lem_1694) =
      x0 ^ 3 := by linear_combination h1
  have hxm : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have h_step_hyp_56996 : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x, y} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have hle := val_le_lem_234 hu hx1 hy1
  have mvpoly_poly_tot_deg_le_lem_206 : (y - algebraMap K F core_arithmetic_le_lem_1694) * (y - algebraMap K F (-(α * x0 + 1) - core_arithmetic_le_lem_1694)) =
      (x - algebraMap K F x0) * (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * y) := by
    have H1 := congrArg (algebraMap K F) h1
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_one] at H1 ⊢
    linear_combination hd.eq - H1
  have h_step_hyp_47216 : u ((y - algebraMap K F core_arithmetic_le_lem_1694) * (y - algebraMap K F (-(α * x0 + 1) - core_arithmetic_le_lem_1694))) < 1 := by
    rw [mvpoly_poly_tot_deg_le_lem_206, map_mul]
    exact artin_galois_le_lem_1750 hx0 (hle _ (sub_mem (add_mem (add_mem (pow_mem hxm 2)
      (mul_mem hxm (hc x0))) (pow_mem (hc x0) 2)) (mul_mem (hc α) h_step_hyp_56996)))
  by_cases hlt : u (y - algebraMap K F core_arithmetic_le_lem_1694) < 1
  · exact ⟨core_arithmetic_le_lem_1694, h1, hlt⟩
  · refine ⟨_, h2, ?_⟩
    have heq : u (y - algebraMap K F core_arithmetic_le_lem_1694) = 1 :=
      le_antisymm (hle _ (sub_mem h_step_hyp_56996 (hc core_arithmetic_le_lem_1694))) (not_lt.mp hlt)
    rw [map_mul, heq, one_mul] at h_step_hyp_47216
    exact h_step_hyp_47216
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem val_exists_lem_84 {u : Valuation F Γ} (hu : Place K u) {c : K} (hc : c ≠ 0) {h : F}
    (hh : u h < 1) : u (algebraMap K F c + h) = 1 := by
  rw [u.map_add_eq_of_lt_left (by rwa [artin_galois_eq_lem_1544 hu hc]), artin_galois_eq_lem_1544 hu hc]

theorem artin_galois_le_lem_2296 [CharZero K] (hα : α ^ 3 ≠ 27) {u : Valuation F Γ} (hu : Place K u)
    (hd : FinPlaceStruct8 D α x y) {x0 sumDef_200 : K} (h0 : sumDef_200 ^ 2 + α * x0 * sumDef_200 + sumDef_200 = x0 ^ 3)
    (hx0 : u (x - algebraMap K F x0) < 1) (hy0 : u (y - algebraMap K F sumDef_200) < 1) :
    ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  have hxm : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have h_step_hyp_56996 : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x, y} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have H0 := congrArg (algebraMap K F) h0
  simp only [map_add, map_mul, map_pow] at H0
  have h_eq_hyp_7502 : ∀ g, ∃ a ∈ Algebra.adjoin K {x, y}, ∃ b ∈ Algebra.adjoin K {x, y}, g = a / b := by
    intro g
    have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
    exact mem_adjoin_iff_div.mp hg
  have h_coeff_ne_zero_hyp_14 : D x ∈ Algebra.adjoin K {x, y} := by
    rw [hd.field]
    exact add_mem (add_mem (mul_mem (by simpa using hc 2) h_step_hyp_56996) (mul_mem (hc α) hxm)) (one_mem _)
  have h_step_hyp_13630 : D y ∈ Algebra.adjoin K {x, y} := by
    rw [CoreArithmeticNs834 hd]
    exact sub_mem (mul_mem (by simpa using hc 3) (pow_mem hxm 2)) (mul_mem (hc α) h_step_hyp_56996)
  have h_ne_zero_hyp_2016 : x - algebraMap K F x0 ≠ 0 := by
    intro h
    apply core_arithmetic_ne_zero_lem_810 hd.free (X_sub_C_ne_zero x0)
    simpa using h
  have h_ne_zero_hyp_98 : y - algebraMap K F sumDef_200 ≠ 0 := by
    intro h
    apply artin_galois_eq_zero_lem_248 hd (RatFunc.C sumDef_200)
    rw [artin_galois_eq_lem_1178]
    linear_combination -h
  have hAB : (y - algebraMap K F sumDef_200) * (y + algebraMap K F sumDef_200 + algebraMap K F α * x + 1) =
      (x - algebraMap K F x0) * (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * algebraMap K F sumDef_200) := by
    linear_combination hd.eq - H0
  have h_measurable_hyp_14 : y + algebraMap K F sumDef_200 + algebraMap K F α * x + 1 ∈ Algebra.adjoin K {x, y} :=
    add_mem (add_mem (add_mem h_step_hyp_56996 (hc sumDef_200)) (mul_mem (hc α) hxm)) (one_mem _)
  have val_fld_3706 : x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
      algebraMap K F α * algebraMap K F sumDef_200 ∈ Algebra.adjoin K {x, y} :=
    sub_mem (add_mem (add_mem (pow_mem hxm 2) (mul_mem hxm (hc x0))) (pow_mem (hc x0) 2))
      (mul_mem (hc α) (hc sumDef_200))
  have hle := val_le_lem_234 hu (artin_galois_le_lem_492 hu hx0.le) (artin_galois_le_lem_492 hu hy0.le)
  by_cases he : 2 * sumDef_200 + α * x0 + 1 = 0
  · have hB1 : u (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * algebraMap K F sumDef_200) = 1 := by
      have e : x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
          algebraMap K F α * algebraMap K F sumDef_200 = algebraMap K F (3 * x0 ^ 2 - α * sumDef_200) +
          (x - algebraMap K F x0) * (x + 2 * algebraMap K F x0) := by
        simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
      rw [e]
      refine val_exists_lem_84 hu (artin_galois_ne_zero_lem_806 hα h0 he) ?_
      rw [map_mul]
      exact artin_galois_le_lem_1750 hx0 (hle _ (add_mem hxm (mul_mem (by simpa using hc 2) (hc x0))))
    exact artin_galois_eq_lem_7100 hu D hx0 hy0 h_ne_zero_hyp_98 hy0 val_fld_3706 h_measurable_hyp_14 (one_mem _) (one_mem _) hB1 (map_one u)
      hAB.symm (by ring) h_eq_hyp_7502 h_coeff_ne_zero_hyp_14 h_step_hyp_13630
  · have hA1 : u (y + algebraMap K F sumDef_200 + algebraMap K F α * x + 1) = 1 := by
      have e : y + algebraMap K F sumDef_200 + algebraMap K F α * x + 1 =
          algebraMap K F (2 * sumDef_200 + α * x0 + 1) + ((y - algebraMap K F sumDef_200) +
          algebraMap K F α * (x - algebraMap K F x0)) := by
        simp only [map_add, map_mul, map_one, map_ofNat]; ring
      rw [e]
      refine val_exists_lem_84 hu he ((u.map_add _ _).trans_lt (max_lt hy0 ?_))
      rw [map_mul, mul_comm]
      exact artin_galois_le_lem_1750 hx0 (artin_galois_iff_lem_338 hu α)
    exact artin_galois_eq_lem_7100 hu D hx0 hy0 h_ne_zero_hyp_2016 hx0 (one_mem _) (one_mem _) h_measurable_hyp_14 val_fld_3706 (map_one u) hA1
      (by ring) hAB h_eq_hyp_7502 h_coeff_ne_zero_hyp_14 h_step_hyp_13630
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem artin_galois_le_lem_2172 [CharZero K] {u : Valuation F Γ} (hu : Place K u) (hd : FinPlaceStruct8 D α x y)
    (hx : 1 < u x) : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  obtain ⟨hs, ht⟩ := artin_galois_lt_lem_814 hu hd hx
  have hy0 : y ≠ 0 := by
    have hy := artin_galois_lt_lem_448 hu hd hx
    rintro rfl; rw [map_zero] at hy; exact absurd hy (not_lt.mpr zero_le)
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hx; exact absurd hx (not_lt.mpr zero_le)
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
  have matrix_linear_exists_lem_1318 : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 hs0
  have htm : x * y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := Algebra.subset_adjoin (by simp)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have tensorPower : ∀ a ∈ Algebra.adjoin K {x, y}, ∃ n : ℕ,
      a * y⁻¹ ^ n ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ⟨1, by rw [pow_one]; exact htm⟩
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hy0]; exact one_mem _⟩
    | algebraMap c => exact ⟨0, by rw [pow_zero, mul_one]; exact hc c⟩
    | add a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      have e : (a + b) * y⁻¹ ^ (n + m) = a * y⁻¹ ^ n * y⁻¹ ^ m + b * y⁻¹ ^ m * y⁻¹ ^ n := by ring
      rw [e]
      exact add_mem (mul_mem hn (pow_mem polynomial_rings_eq_of_mvpoly_poly_lem_560 m)) (mul_mem hm (pow_mem polynomial_rings_eq_of_mvpoly_poly_lem_560 n))
    | mul a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      have e : a * b * y⁻¹ ^ (n + m) = a * y⁻¹ ^ n * (b * y⁻¹ ^ m) := by ring
      rw [e]
      exact mul_mem hn hm
  have h_eq_hyp_7502 : ∀ g, ∃ a ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹},
      ∃ b ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹}, g = a / b := by
    intro g
    have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.mp hg
    obtain ⟨n, hn⟩ := tensorPower a ha
    obtain ⟨m, hm⟩ := tensorPower b hb
    refine ⟨a * y⁻¹ ^ n * y⁻¹ ^ m, mul_mem hn (pow_mem polynomial_rings_eq_of_mvpoly_poly_lem_560 m),
      b * y⁻¹ ^ m * y⁻¹ ^ n, mul_mem hm (pow_mem polynomial_rings_eq_of_mvpoly_poly_lem_560 n), ?_⟩
    field_simp
  have hDs : D y⁻¹ = -3 * (x * y⁻¹) ^ 2 + algebraMap K F α * y⁻¹ := by
    rw [Derivation.leibniz_inv, CoreArithmeticNs834 hd, smul_eq_mul]
    field_simp
    ring
  have h_step_hyp_24056 : D (x * y⁻¹) = -1 - algebraMap K F α * (x * y⁻¹) - 2 * y⁻¹ := by
    rw [Derivation.leibniz, hDs, hd.field, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination 3 * hd.eq
  have h_step_hyp_16856 : D (x * y⁻¹) ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    rw [h_step_hyp_24056]
    exact sub_mem (sub_mem (neg_mem (one_mem _)) (mul_mem (hc α) htm))
      (mul_mem (by simpa using hc 2) polynomial_rings_eq_of_mvpoly_poly_lem_560)
  have h_step_hyp_14184 : D y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    rw [hDs]
    exact add_mem (mul_mem (by simpa using hc (-3)) (pow_mem htm 2)) (mul_mem (hc α) polynomial_rings_eq_of_mvpoly_poly_lem_560)
  have hS : u (1 + algebraMap K F α * (x * y⁻¹) + y⁻¹) = 1 := by
    rw [add_assoc]
    apply u.map_one_add_of_lt
    refine (u.map_add _ _).trans_lt (max_lt ?_ hs)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (artin_galois_iff_lem_338 hu α)) ht
  have h2 : (y⁻¹ - algebraMap K F 0) * (1 + algebraMap K F α * (x * y⁻¹) + y⁻¹) =
      x * y⁻¹ * (x * y⁻¹) ^ 2 := by
    rw [map_zero, sub_zero]
    field_simp
    linear_combination hd.eq
  exact artin_galois_eq_lem_7100 hu D (p0 := 0) (q0 := 0) (by simpa using ht) (by simpa using hs) matrix_linear_exists_lem_1318 ht
    (one_mem _) (one_mem _)
    (add_mem (add_mem (one_mem _) (mul_mem (hc α) htm)) polynomial_rings_eq_of_mvpoly_poly_lem_560) (pow_mem htm 2)
    (map_one u) hS (by simp) h2 h_eq_hyp_7502 h_step_hyp_16856 h_step_hyp_14184

theorem core_arithmetic_eq_lem_16044 [CharZero K] [IsAlgClosed K] (hα : α ^ 3 ≠ 27) (hd : FinPlaceStruct8 D α x y) :
    ∀ u, Place K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  intro u hu g hg
  by_cases hx : u x ≤ 1
  · by_cases hc : ∃ c : K, u (x - algebraMap K F c) < 1
    · obtain ⟨x0, hx0⟩ := hc
      obtain ⟨sumDef_200, h0, hy0⟩ := artin_galois_lt_lem_436 hu hd hx0
      exact artin_galois_le_lem_2296 hα hu hd h0 hx0 hy0 g hg
    · exact artin_galois_le_lem_1016 hu hd hx (fun c h => hc ⟨c, h⟩) _
  · exact artin_galois_le_lem_2172 hu hd (not_le.mp hx) g hg
end

def MatrixLinearNs108 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun n => toLex ((0 : ℝ), n)
      map_zero' := rfl
      map_add' := fun a b => by rw [← toLex_add, Prod.mk_add_mk, add_zero] }

theorem mono_le_lem_104 : Monotone MatrixLinearNs108 := by
  intro a b h
  change Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd a)) ≤
    Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd b))
  rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem artin_galois_eq_lem_9506 (a : Multiplicative ℤ) : IsPolynomialRingsIffPred48 ((MatrixLinearNs108 a : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    -Multiplicative.toAdd a := by
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rfl

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem artin_galois_prop_lem_486 (v : Valuation F (WithZero (Multiplicative ℤ)))
    (core_arithmetic_eq_lem_15176 : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1) :
    Place K (v.map (WithZero.map' MatrixLinearNs108) (WithZero.map'_mono mono_le_lem_104)) := by
  constructor
  · intro g
    rw [Valuation.map_apply]
    rcases eq_or_ne (v g) 0 with h | h
    · rw [h, map_zero]; simp [matrixLinearDef_900]
    · obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp h
      rw [← ha, WithZero.map'_coe]
      simp only [matrixLinearDef_900, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      rfl
  · intro c
    rw [Valuation.map_apply]
    rcases eq_or_ne c 0 with h | h
    · rw [h, map_zero, map_zero, map_zero]; simp [IsPolynomialRingsIffPred48]
    · rw [core_arithmetic_eq_lem_15176 c h, map_one]; exact norm_eventually_lem_12

theorem artin_galois_lt_lem_304 (v : Valuation F (WithZero (Multiplicative ℤ)))
    (core_arithmetic_eq_lem_15176 : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1) {z : F} (hz : z ≠ 0) (h : v z < 1) :
    v.map (WithZero.map' MatrixLinearNs108) (WithZero.map'_mono mono_le_lem_104) z < 1 := by
  rw [artin_galois_iff_lem_82 (artin_galois_prop_lem_486 v core_arithmetic_eq_lem_15176) hz, Valuation.map_apply]
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hz)
  rw [← ha, WithZero.map'_coe, artin_galois_eq_lem_9506]
  rw [← ha, ← WithZero.coe_one, WithZero.coe_lt_coe] at h
  have : Multiplicative.toAdd a < 0 := h
  omega

theorem artin_galois_eq_lem_8158 {x z : F} (hx : Transcendental K x) (hz : Transcendental K z) (w : RatFunc K)
    (hw : lam hz w = x) (r : RatFunc K) : ∃ r' : RatFunc K, lam hx r = lam hz r' := by
  refine ⟨aeval w r.num / aeval w r.denom, ?_⟩
  rw [artin_galois_eq_lem_1924, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hw]
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem polynomial_rings_eq_lem_5426 [CharZero K] {z y : F} (hz : Transcendental K z)
    (hfin : ∀ g : F, ∃ r s : RatFunc K, g = lam hz r + lam hz s * y) :
    ∃ u : Valuation F Γ, Place K u ∧ u z < 1 := by
  let _ : Algebra K[X] F := (aeval z).toRingHom.toAlgebra
  let _ : Algebra (RatFunc K) F := (lam hz).toRingHom.toAlgebra
  have _ : IsScalarTower K[X] (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (fun P => (artin_galois_eq_lem_5826 hz P).symm)
  have _ : FiniteDimensional (RatFunc K) F := by
    refine Module.finite_def.mpr ⟨{1, y}, ?_⟩
    rw [eq_top_iff]
    intro g _
    obtain ⟨r, s, rfl⟩ := hfin g
    simp only [Finset.coe_insert, Finset.coe_singleton]
    refine Submodule.add_mem _ ?_ ?_
    · have e : lam hz r = r • (1 : F) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : lam hz s * y = s • y := by rw [Algebra.smul_def]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have _ : Algebra.IsSeparable (RatFunc K) F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := integralClosure.isDedekindDomain K[X] (RatFunc K) F
  have := integralClosure.isFractionRing_of_finite_extension (A := K[X]) (RatFunc K) F
  have h_step_hyp_35344 : IsIntegral K[X] z := by
    have e : z = algebraMap K[X] F X := by
      change z = aeval z X
      rw [aeval_X]
    rw [e]
    exact isIntegral_algebraMap
  have h_step_hyp_21172 : z ≠ 0 := fun h => hz (by rw [h]; exact isAlgebraic_zero)
  let zmodZmodDef_114 : integralClosure K[X] F := ⟨z, h_step_hyp_35344⟩
  have h_eq_hyp_2426 : ¬ IsUnit zmodZmodDef_114 := by
    rintro ⟨w, hw⟩
    have h1 : z * ((w⁻¹ : (integralClosure K[X] F)ˣ) : integralClosure K[X] F).1 = 1 := by
      have := congrArg Subtype.val w.mul_inv
      rw [hw] at this
      exact this
    have hint : IsIntegral K[X] z⁻¹ := by
      rw [← eq_inv_of_mul_eq_one_right h1]
      exact ((w⁻¹ : (integralClosure K[X] F)ˣ) : integralClosure K[X] F).2
    have hint' : IsIntegral K[X] (RatFunc.X⁻¹ : RatFunc K) := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom K[X] (RatFunc K) F) (inj_eq_lem_42 hz)]
      convert hint
      change lam hz RatFunc.X⁻¹ = z⁻¹
      rw [map_inv₀, artin_galois_eq_lem_5632]
    obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
    have h_eq_hyp_7576 : P * X = 1 := by
      apply RatFunc.algebraMap_injective K
      rw [map_mul, hP, RatFunc.algebraMap_X, map_one, inv_mul_cancel₀ RatFunc.X_ne_zero]
    have := congrArg (eval 0) h_eq_hyp_7576
    simp at this
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {zmodZmodDef_114})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact h_eq_hyp_2426)
  have hMb : M ≠ ⊥ := by
    intro h
    have := hle (Ideal.mem_span_singleton_self zmodZmodDef_114)
    rw [h, Ideal.mem_bot] at this
    exact h_step_hyp_21172 (congrArg Subtype.val this)
  let P : IsDedekindDomain.HeightOneSpectrum (integralClosure K[X] F) := ⟨M, hM.isPrime, hMb⟩
  have hvc : ∀ c : K, c ≠ 0 → P.valuation F (algebraMap K F c) = 1 := by
    have h_val_hyp_138 : ∀ c : K, P.valuation F (algebraMap K F c) ≤ 1 := by
      intro c
      have h_eq_hyp_5226 : IsIntegral K[X] (algebraMap K F c) := by
        have e : algebraMap K F c = algebraMap K[X] F (C c) := by
          change algebraMap K F c = aeval z (C c)
          rw [aeval_C]
        rw [e]
        exact isIntegral_algebraMap
      exact P.valuation_le_one ⟨_, h_eq_hyp_5226⟩
    intro c hc
    have hmul : P.valuation F (algebraMap K F c) * P.valuation F (algebraMap K F c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    apply le_antisymm (h_val_hyp_138 c)
    rw [← hmul]
    exact mul_le_of_le_one_right' (h_val_hyp_138 c⁻¹)
  refine ⟨_, artin_galois_prop_lem_486 _ hvc, artin_galois_lt_lem_304 _ hvc h_step_hyp_21172 ?_⟩
  exact (P.valuation_lt_one_iff_mem zmodZmodDef_114).mpr (hle (Ideal.mem_span_singleton_self zmodZmodDef_114))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

def coeff_eq_lem_6 (hd : FinPlaceStruct8 D α x y) (g : F) : RatFunc K × RatFunc K :=
  ((submodule_abs_le_of_matrix_lem hd g).choose, (submodule_abs_le_of_matrix_lem hd g).choose_spec.choose)

theorem artin_galois_eq_lem_7666 (hd : FinPlaceStruct8 D α x y) (g : F) :
    g = lam hd.free (coeff_eq_lem_6 hd g).1 + lam hd.free (coeff_eq_lem_6 hd g).2 * y :=
  (submodule_abs_le_of_matrix_lem hd g).choose_spec.choose_spec

theorem mvpoly_poly_sum_exists_lem_34 (hd : FinPlaceStruct8 D α x y) (a b : RatFunc K) :
    coeff_eq_lem_6 hd (lam hd.free a + lam hd.free b * y) = (a, b) := by
  have h := artin_galois_eq_lem_7666 hd (lam hd.free a + lam hd.free b * y)
  have h2 := mvpoly_poly_val_le_lem hd (a - (coeff_eq_lem_6 hd (lam hd.free a + lam hd.free b * y)).1)
    (b - (coeff_eq_lem_6 hd (lam hd.free a + lam hd.free b * y)).2)
    (by rw [map_sub, map_sub]; linear_combination h)
  ext
  · exact (sub_eq_zero.mp h2.1).symm
  · exact (sub_eq_zero.mp h2.2).symm

def conj (hd : FinPlaceStruct8 D α x y) (g : F) : F :=
  lam hd.free ((coeff_eq_lem_6 hd g).1 - (coeff_eq_lem_6 hd g).2 * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
    lam hd.free (-(coeff_eq_lem_6 hd g).2) * y

theorem submodule_matrix_det_exists_lem (hd : FinPlaceStruct8 D α x y) (a b : RatFunc K) :
    conj hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
        lam hd.free (-b) * y := by
  rw [conj, mvpoly_poly_sum_exists_lem_34]

def sig (hd : FinPlaceStruct8 D α x y) : F →+* F where
  toFun := conj hd
  map_one' := by
    have h := submodule_matrix_det_exists_lem hd 1 0
    simp only [map_one, map_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
    exact h
  map_zero' := by
    have h := submodule_matrix_det_exists_lem hd 0 0
    simp only [map_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
    exact h
  map_add' g h := by
    rw [artin_galois_eq_lem_7666 hd g, artin_galois_eq_lem_7666 hd h]
    have e : lam hd.free (coeff_eq_lem_6 hd g).1 + lam hd.free (coeff_eq_lem_6 hd g).2 * y +
        (lam hd.free (coeff_eq_lem_6 hd h).1 + lam hd.free (coeff_eq_lem_6 hd h).2 * y) =
        lam hd.free ((coeff_eq_lem_6 hd g).1 + (coeff_eq_lem_6 hd h).1) + lam hd.free ((coeff_eq_lem_6 hd g).2 + (coeff_eq_lem_6 hd h).2) * y := by
      simp only [map_add]; ring
    rw [e, submodule_matrix_det_exists_lem, submodule_matrix_det_exists_lem, submodule_matrix_det_exists_lem]
    simp only [map_add, map_sub, map_mul, map_neg]
    ring
  map_mul' g h := by
    rw [artin_galois_eq_lem_7666 hd g, artin_galois_eq_lem_7666 hd h]
    have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
        algebraMap K F α * x + 1 := by simp [artin_galois_eq_lem_5632, artin_galois_eq_lem_1178]
    set a := (coeff_eq_lem_6 hd g).1
    set b := (coeff_eq_lem_6 hd g).2
    set c := (coeff_eq_lem_6 hd h).1
    set d := (coeff_eq_lem_6 hd h).2
    have e : (lam hd.free a + lam hd.free b * y) * (lam hd.free c + lam hd.free d * y) =
        lam hd.free (a * c + b * d * RatFunc.X ^ 3) + lam hd.free (a * d + b * c -
          b * d * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) * y := by
      simp only [map_add, map_mul, map_sub, map_pow, artin_galois_eq_lem_5632, hW]
      linear_combination (lam hd.free b * lam hd.free d) * hd.eq
    rw [e, submodule_matrix_det_exists_lem, submodule_matrix_det_exists_lem, submodule_matrix_det_exists_lem]
    simp only [map_add, map_mul, map_sub, map_pow, map_neg, artin_galois_eq_lem_5632, hW]
    linear_combination (-(lam hd.free b * lam hd.free d)) * hd.eq

theorem artin_galois_eq_lem_8252 (hd : FinPlaceStruct8 D α x y) (c : K) :
    sig hd (algebraMap K F c) = algebraMap K F c := by
  have h := submodule_matrix_det_exists_lem hd (algebraMap K (RatFunc K) c) 0
  simp only [map_zero, zero_mul, add_zero, sub_zero, neg_zero, AlgHom.commutes] at h
  exact h

theorem artin_galois_eq_lem_1322 (hd : FinPlaceStruct8 D α x y) (a b : RatFunc K) :
    (lam hd.free a + lam hd.free b * y) + sig hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (2 * a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) := by
  change _ + conj hd _ = _
  rw [submodule_matrix_det_exists_lem]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

theorem combinatorics_graph_lt_lem_544 (hd : FinPlaceStruct8 D α x y) (a b : RatFunc K) :
    (lam hd.free a + lam hd.free b * y) * sig hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) -
        b ^ 2 * RatFunc.X ^ 3) := by
  change _ * conj hd _ = _
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [artin_galois_eq_lem_5632, artin_galois_eq_lem_1178]
  rw [submodule_matrix_det_exists_lem]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, artin_galois_eq_lem_5632, hW]
  linear_combination -(lam hd.free b) ^ 2 * hd.eq

theorem artin_galois_prop_lem_1832 (hd : FinPlaceStruct8 D α x y) {u : Valuation F Γ} (hu : Place K u) :
    Place K (u.comap (sig hd)) :=
  ⟨fun g => hu.1 _, fun c => by rw [Valuation.comap_apply, artin_galois_eq_lem_8252]; exact hu.2 c⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem abelian_heights_le_lem_600 {u : Valuation F Γ} (hu : Place K u) {x : F} (hx : u x ≤ 1) (P : K[X]) :
    u (aeval x P) ≤ 1 := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact artin_galois_iff_lem_338 hu a
  | add p q hp hq => rw [map_add]; exact (u.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow]
    exact mul_le_one' (artin_galois_iff_lem_338 hu a) (pow_le_one' hx _)

theorem nat_deg_lt_lem_10 {u : Valuation F Γ} (hu : Place K u) {x : F} (hx : 1 < u x) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree = n + 1 → 1 < u (aeval x P) := by
  have step : ∀ P : K[X], 1 ≤ u (aeval x (divX P)) → 1 < u (aeval x P) := by
    intro P hQ
    have e := X_mul_divX_add P
    have h1 : 1 < u (x * aeval x (divX P)) := by
      rw [map_mul]
      exact lt_of_lt_of_le hx (le_mul_of_one_le_right' hQ)
    rw [← e, map_add, map_mul, aeval_X, aeval_C,
      u.map_add_eq_of_lt_left (lt_of_le_of_lt (artin_galois_iff_lem_338 hu _) h1)]
    exact h1
  intro n
  induction n with
  | zero =>
    intro P hP
    apply step
    have hQ : (divX P).natDegree = 0 := by rw [natDegree_divX_eq_natDegree_tsub_one, hP]
    have h_ne_zero_hyp_604 : divX P ≠ 0 := by
      intro h
      have e := X_mul_divX_add P
      rw [h, mul_zero, zero_add] at e
      rw [← e, natDegree_C] at hP
      omega
    rw [eq_C_of_natDegree_eq_zero hQ, aeval_C, artin_galois_eq_lem_1544 hu]
    intro h0
    apply h_ne_zero_hyp_604
    rw [eq_C_of_natDegree_eq_zero hQ, h0, C_0]
  | succ n ih =>
    intro P hP
    apply step
    exact (ih _ (by rw [natDegree_divX_eq_natDegree_tsub_one, hP]; rfl)).le

theorem artin_galois_lt_lem_516 [CharZero K] (hd : FinPlaceStruct8 D α x y) (a : K) :
    ∃ u : Valuation F Γ, Place K u ∧ u (x - algebraMap K F a) < 1 := by
  have hz : Transcendental K (x - algebraMap K F a) := fun h => hd.free (by
    have := h.add (isAlgebraic_algebraMap (A := F) a)
    rwa [sub_add_cancel] at this)
  have hw : lam hz (RatFunc.X + RatFunc.C a) = x := by
    rw [map_add, artin_galois_eq_lem_5632, artin_galois_eq_lem_1178, sub_add_cancel]
  apply polynomial_rings_eq_lem_5426 hz (y := y)
  intro g
  obtain ⟨r, s, rfl⟩ := submodule_abs_le_of_matrix_lem hd g
  obtain ⟨r', hr'⟩ := artin_galois_eq_lem_8158 hd.free hz _ hw r
  obtain ⟨s', hs'⟩ := artin_galois_eq_lem_8158 hd.free hz _ hw s
  exact ⟨r', s', by rw [hr', hs']⟩

theorem core_arithmetic_le_lem_5420 [CharZero K] (hd : FinPlaceStruct8 D α x y) :
    ∃ u : Valuation F Γ, Place K u ∧ 1 < u x := by
  have hz : Transcendental K x⁻¹ := fun h => hd.free (IsAlgebraic.inv_iff.mp h)
  have hw : lam hz RatFunc.X⁻¹ = x := by rw [map_inv₀, artin_galois_eq_lem_5632, inv_inv]
  obtain ⟨u, hu, h_step_hyp_61118⟩ : ∃ u : Valuation F Γ, Place K u ∧ u x⁻¹ < 1 := by
    apply polynomial_rings_eq_lem_5426 hz (y := y)
    intro g
    obtain ⟨r, s, rfl⟩ := submodule_abs_le_of_matrix_lem hd g
    obtain ⟨r', hr'⟩ := artin_galois_eq_lem_8158 hd.free hz _ hw r
    obtain ⟨s', hs'⟩ := artin_galois_eq_lem_8158 hd.free hz _ hw s
    exact ⟨r', s', by rw [hr', hs']⟩
  refine ⟨u, hu, ?_⟩
  have hx0 : x ≠ 0 := fun h => hd.free (by rw [h]; exact isAlgebraic_zero)
  have h1 := (artin_galois_iff_lem_82 hu (inv_ne_zero hx0)).mp h_step_hyp_61118
  have h2 := artin_galois_eq_lem_318 (u := u) (inv_ne_zero hx0) hx0
  rw [inv_mul_cancel₀ hx0, map_one, norm_eventually_lem_12] at h2
  exact (artin_galois_iff_lem_612 hu hx0).mpr (by omega)

theorem artin_galois_eq_lem_2584 [CharZero K] [IsAlgClosed K] (hd : FinPlaceStruct8 D α x y) (r : RatFunc K)
    (h : ∀ u : Valuation F Γ, Place K u → u (lam hd.free r) ≤ 1) :
    ∃ c : K, r = algebraMap K (RatFunc K) c := by
  have hden : r.denom = 1 := by
    by_contra coeff_ne_zero_of_val_lem
    have core_arithmetic_exists_lem_828 : r.denom.natDegree ≠ 0 := fun h0 =>
      coeff_ne_zero_of_val_lem ((Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom r)).mp h0)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r.denom
      (by rw [degree_eq_natDegree r.denom_ne_zero]; exact_mod_cast core_arithmetic_exists_lem_828)
    obtain ⟨u, hu, hua⟩ := artin_galois_lt_lem_516 hd a
    have hx1 : u x ≤ 1 := artin_galois_le_lem_492 hu hua.le
    have h_step_hyp_43062 : u (aeval x r.denom) < 1 := by
      rw [← mul_divByMonic_eq_iff_isRoot.mpr ha, map_mul, map_mul, map_sub, aeval_X, aeval_C]
      exact artin_galois_le_lem_1750 hua (abelian_heights_le_lem_600 hu hx1 _)
    have hna : r.num.eval a ≠ 0 := by
      intro h0
      obtain ⟨p, q, hpq⟩ := RatFunc.isCoprime_num_denom r
      have := congrArg (eval a) hpq
      rw [eval_add, eval_mul, eval_mul, h0, ha.eq_zero, eval_one] at this
      simp at this
    have hnum : u (aeval x r.num) = 1 := by
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : (r.num - C (r.num.eval a)).IsRoot a := by simp [IsRoot]
      have e := mul_divByMonic_eq_iff_isRoot.mpr witt_subspace_prop_of_mvpoly_poly_lem_138
      have e2 : aeval x r.num = algebraMap K F (r.num.eval a) + (x - algebraMap K F a) *
          aeval x ((r.num - C (r.num.eval a)) /ₘ (X - C a)) := by
        have := congrArg (aeval x) e
        simp only [map_mul, map_sub, aeval_X, aeval_C] at this
        rw [this]
        ring
      rw [e2]
      exact val_exists_lem_84 hu hna (by rw [map_mul]; exact artin_galois_le_lem_1750 hua (abelian_heights_le_lem_600 hu hx1 _))
    have matrix_linear_eq_lem_9940 : aeval x r.num = lam hd.free r * aeval x r.denom := by
      rw [artin_galois_eq_lem_1924]
      field_simp [core_arithmetic_ne_zero_lem_810 hd.free r.denom_ne_zero]
    have hlt : u (aeval x r.num) < 1 := by
      rw [matrix_linear_eq_lem_9940, map_mul, mul_comm]
      exact artin_galois_le_lem_1750 h_step_hyp_43062 (h u hu)
    rw [hnum] at hlt
    exact lt_irrefl _ hlt
  have h_step_hyp_35132 : r.num.natDegree = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨u, hu, h_step_hyp_61118⟩ := core_arithmetic_le_lem_5420 hd
    have hgt := nat_deg_lt_lem_10 hu h_step_hyp_61118 (r.num.natDegree - 1) r.num (by omega)
    have hl := h u hu
    rw [artin_galois_eq_lem_1924, hden, map_one, div_one] at hl
    exact absurd hgt (not_lt.mpr hl)
  refine ⟨r.num.coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [hden, eq_C_of_natDegree_eq_zero h_step_hyp_35132, map_one, div_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, coeff_C_zero]

theorem sum_mem_lem_1602 [CharZero K] [IsAlgClosed K] (hd : FinPlaceStruct8 D α x y) (g : F)
    (hg : ∀ u : Valuation F Γ, Place K u → u g ≤ 1) : ∃ c : K, g = algebraMap K F c := by
  obtain ⟨a, b, rfl⟩ := submodule_abs_le_of_matrix_lem hd g
  have hs : ∀ u : Valuation F Γ, Place K u →
      u (sig hd (lam hd.free a + lam hd.free b * y)) ≤ 1 :=
    fun u hu => hg (u.comap (sig hd)) (artin_galois_prop_lem_1832 hd hu)
  obtain ⟨t, ht⟩ := artin_galois_eq_lem_2584 hd _ (fun u hu => by
    rw [← artin_galois_eq_lem_1322 hd]
    exact (u.map_add _ _).trans (max_le (hg u hu) (hs u hu)))
  obtain ⟨n, hn⟩ := artin_galois_eq_lem_2584 hd _ (fun u hu => by
    rw [← combinatorics_graph_lt_lem_544 hd, map_mul]
    exact mul_le_one' (hg u hu) (hs u hu))
  have matrix_linear_mem_lem_1702 := artin_galois_eq_lem_1322 hd a b
  have hnm := combinatorics_graph_lt_lem_544 hd a b
  rw [ht, AlgHom.commutes] at matrix_linear_mem_lem_1702
  rw [hn, AlgHom.commutes] at hnm
  have IsPolyCoeffNatDegLePred6 : (X ^ 2 - C t * X + C n : K[X]).degree = 2 := by compute_degree!
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root (X ^ 2 - C t * X + C n : K[X])
    (by rw [IsPolyCoeffNatDegLePred6]; norm_num)
  have hr : r1 ^ 2 - t * r1 + n = 0 := by
    simpa [IsRoot] using hr1
  have hR := congrArg (algebraMap K F) hr
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at hR
  have hfac : (lam hd.free a + lam hd.free b * y - algebraMap K F r1) *
      (lam hd.free a + lam hd.free b * y - algebraMap K F (t - r1)) = 0 := by
    rw [map_sub]
    linear_combination (lam hd.free a + lam hd.free b * y) * matrix_linear_mem_lem_1702 - hnm - hR
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨r1, sub_eq_zero.mp h⟩
  · exact ⟨t - r1, sub_eq_zero.mp h⟩
end

end ArtinGaloisNs892

theorem ArtinGaloisNs892 : IsArtinGaloisNePred4 := by
  intro p _ F _ _ D α x y hd hα
  exact ⟨ArtinGaloisNs892.schemes_curves_eq_zero_lem_152 hd, ArtinGaloisNs892.core_arithmetic_eq_lem_16044 hα hd, ArtinGaloisNs892.sum_mem_lem_1602 hd⟩

end Arithmetic2.ArtinGaloisNs304
