module
public import Proofs.AbelianHeights.CorollariesPrimeCoeffLe
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLtPart8
public import Proofs.AbelianHeights.CorollariesAbelianHeights200
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries

open PeriodPair

private lemma abelian_heights_eq_of_prime_lem_12 (p : ℕ) (hp : p.Prime) (e : ℤ) (τ₀ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (h_step_hyp_52704 : τ₀.im ≠ 0) (β u v : ℤ)
    (hN : u ^ 2 - e * u * v + v ^ 2 = p) (h₁ : (p : ℤ) ∣ u - β * v)
    (h₂ : (p : ℤ) ∣ v + (u - e * v) * β) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      polynomialRingsDef_410 a' b' c' d' ((τ₀ + β) / p) = τ₀ := by
  obtain ⟨d', hd⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_lt_hyp_808 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have core_arithmetic_eq_lem_15176 : v ≠ 0 := by
    rintro rfl
    have hu : u ^ 2 = (p : ℤ) := by linear_combination hN
    have h2 : u.natAbs ^ 2 = p := by
      have := congrArg Int.natAbs hu
      simpa [Int.natAbs_pow] using this
    have hdvd : u.natAbs ∣ p := ⟨u.natAbs, by rw [← h2]; ring⟩
    have h_val_le_hyp_16 := hp.two_le
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · rw [h] at h2
      omega
    · rw [h] at h2
      nlinarith
  refine ⟨u - e * v, -q, v, d', ?_, ?_⟩
  · apply mul_left_cancel₀ hp0
    linear_combination -(u - e * v) * hd - v * hq + hN
  · unfold polynomialRingsDef_410
    generalize h_step_hyp_7552 : (τ₀ + β) / (p : ℂ) = τ'
    have hτ' : (p : ℂ) * τ' = τ₀ + β := by
      rw [← h_step_hyp_7552]
      field_simp
    have h_mvpoly_poly_hyp_58 : (u : ℂ) - β * v = p * d' := by exact_mod_cast hd
    have h_ne_zero_hyp_136 : (v : ℂ) + (u - e * v) * β = p * q := by exact_mod_cast hq
    have hden : (v : ℂ) * τ' + d' ≠ 0 := by
      intro h0
      have h1 : (v : ℂ) * (τ₀ + β) + p * d' = 0 := by
        linear_combination (p : ℂ) * h0 - (v : ℂ) * hτ'
      have := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        add_zero, Complex.add_re, zero_mul, Complex.natCast_re, mul_zero, Complex.natCast_im,
        Complex.zero_im, mul_eq_zero, Int.cast_eq_zero] at this
      rcases this with h | h
      · exact core_arithmetic_eq_lem_15176 (by exact_mod_cast h)
      · exact h_step_hyp_52704 h
    push_cast
    rw [div_eq_iff hden]
    apply mul_left_cancel₀ h_lt_hyp_808
    linear_combination (u - e * v - τ₀ * v) * hτ' + h_ne_zero_hyp_136 + τ₀ * h_mvpoly_poly_hyp_58 - v * hτ

private lemma zmod_eq_zero_lem_34 (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (P Q : ℤ)
    (h : ((P : ℂ) * L.ω₁ + Q * L.ω₂) / p ∈ L.lattice) :
    (P : ZMod p) = 0 ∧ (Q : ZMod p) = 0 := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp h
  have h_lt_hyp_808 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [eq_div_iff h_lt_hyp_808] at hmn
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep ((p * m - P : ℤ) : ℝ)
    ((p * n - Q : ℤ) : ℝ) (by
      simp only [Complex.real_smul]
      push_cast
      linear_combination hmn)
  have h_eq_hyp_8490 : (p : ℤ) * m - P = 0 := by exact_mod_cast h1
  have h2' : (p : ℤ) * n - Q = 0 := by exact_mod_cast h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨m, by linarith⟩,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨n, by linarith⟩⟩

private lemma abelian_heights_eq_lem_1558 (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    τ₀ * (A * ω₁ + B * ω₂) = ((B - e * A : ℤ) : ℂ) * ω₁ + ((-A : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (A * ω₂) * hτ

private lemma abelian_heights_eq_lem_766 (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    (-e - τ₀) * (A * ω₁ + B * ω₂) = ((-B : ℤ) : ℂ) * ω₁ + ((A - e * B : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (-A * ω₂) * hτ

private lemma abelian_heights_eq_lem_3108 {e : ℤ} {τ₀ θ : ℂ} (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0)
    (hθ : θ ^ 2 + e * θ + 1 = 0) : θ = τ₀ ∨ θ = -e - τ₀ := by
  have : (θ - τ₀) * (θ - (-e - τ₀)) = 0 := by linear_combination hθ - hτ
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private lemma matrix_linear_mem_lem_1768 (L : PeriodPair) (e : ℤ) {τ₀ ζ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hζ : ζ = τ₀ ∨ ζ = -e - τ₀) {v : ℂ}
    (core_arithmetic_eq_lem_15176 : v ∈ L.lattice) : ζ * v ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp core_arithmetic_eq_lem_15176
  rcases hζ with rfl | rfl
  · rw [abelian_heights_eq_lem_1558 e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩
  · rw [abelian_heights_eq_lem_766 e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩

private lemma abelian_heights_eq_lem_1462 {e : ℤ} {τ₀ θ : ℂ} (h_cont_hyp_32 : θ = τ₀ ∨ θ = -e - τ₀) :
    -e - θ = τ₀ ∨ -e - θ = -e - τ₀ := by
  rcases h_cont_hyp_32 with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by ring)

private lemma abelian_heights_iff_lem_16 (L : PeriodPair) (e : ℤ) {τ₀ θ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (w : ℂ) :
    w ∈ L.lattice ↔ ∃ v ∈ L.lattice, w = θ * v := by
  have h_cont_hyp_32 := abelian_heights_eq_lem_3108 hτ hθ
  constructor
  · intro hw
    refine ⟨(-e - θ) * w, matrix_linear_mem_lem_1768 L e hω hτ (abelian_heights_eq_lem_1462 h_cont_hyp_32) hw, ?_⟩
    linear_combination w * hθ
  · rintro ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    exact matrix_linear_mem_lem_1768 L e hω hτ h_cont_hyp_32 core_arithmetic_eq_lem_15176

private lemma zmod_eq_lem_1142 (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (θ : ℂ) (A B A' B' X Y : ℤ)
    (hX : θ * (A * L.ω₁ + B * L.ω₂) = X * L.ω₁ + Y * L.ω₂)
    (h : (A' * L.ω₁ + B' * L.ω₂) / p - θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice ∨
      (A' * L.ω₁ + B' * L.ω₂) / p + θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice) :
    ∃ s : ZMod p, s ^ 2 = 1 ∧ (A' : ZMod p) = s * X ∧ (B' : ZMod p) = s * Y := by
  rw [← mul_div_assoc, hX] at h
  rcases h with h | h
  · have h' : (((A' - X : ℤ) : ℂ) * L.ω₁ + ((B' - Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := zmod_eq_zero_lem_34 L hp _ _ h'
    push_cast at h1 h2
    exact ⟨1, one_pow _, by linear_combination h1, by linear_combination h2⟩
  · have h' : (((A' + X : ℤ) : ℂ) * L.ω₁ + ((B' + Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := zmod_eq_zero_lem_34 L hp _ _ h'
    push_cast at h1 h2
    exact ⟨-1, by ring, by linear_combination h1, by linear_combination h2⟩

private lemma abelian_heights_ne_zero_of_prime_zmod_lem_2 (L : PeriodPair) (p : ℕ) [Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hω : L.ω₁ = τ₀ * L.ω₂) (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0)
    (l : ℕ) (hl : (l : ZMod p) ≠ 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h_le_hyp_352 : L.weierstrassP (matrixZmodZmodDef_12 L p (l • a₀)) =
      L.weierstrassP (θ * matrixZmodZmodDef_12 L p a₀)) :
    a₀ 0 ≠ 0 ∧ (a₀ 1 / a₀ 0) ^ 2 - e * (a₀ 1 / a₀ 0) + 1 = 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have log_height_le_lem_26 : ∀ c : Fin 2 → ZMod p, matrixZmodZmodDef_12 L p c =
      ((((c 0).val : ℤ) : ℂ) * L.ω₁ + (((c 1).val : ℤ) : ℂ) * L.ω₂) / p := by
    intro c
    simp [matrixZmodZmodDef_12]
  have hcast : ∀ u : ZMod p, (((u.val : ℤ)) : ZMod p) = u := by
    intro u
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ i, (l • a₀) i = (l : ZMod p) * a₀ i := by
    intro i
    simp [nsmul_eq_mul]
  have hnot : ∀ c : Fin 2 → ZMod p, c ≠ 0 → matrixZmodZmodDef_12 L p c ∉ L.lattice := by
    intro c hc hmem
    rw [log_height_le_lem_26] at hmem
    obtain ⟨h1, h2⟩ := zmod_eq_zero_lem_34 L hp0 _ _ hmem
    rw [hcast] at h1 h2
    exact hc (funext fun i ↦ by fin_cases i <;> simp [h1, h2])
  have hla : l • a₀ ≠ 0 := by
    intro h
    apply ha₀
    funext i
    have := congrFun h i
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560] at this
    simpa [hl] using this
  have h_cont_hyp_32 := abelian_heights_eq_lem_3108 hτ hθ
  have h_step_hyp_55702 : θ * matrixZmodZmodDef_12 L p a₀ ∉ L.lattice := by
    intro hmem
    apply hnot a₀ ha₀
    have := matrix_linear_mem_lem_1768 L e hω hτ (abelian_heights_eq_lem_1462 h_cont_hyp_32) hmem
    have hinv : (-(e : ℂ) - θ) * θ = 1 := by linear_combination -hθ
    rwa [← mul_assoc, hinv, one_mul] at this
  have h_step_hyp_26934 := (deriv_eq_lem_500 L).2 _ (hnot _ hla) _ h_step_hyp_55702 h_le_hyp_352
  rw [log_height_le_lem_26, log_height_le_lem_26] at h_step_hyp_26934
  have hQ : a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2 = 0 := by
    rcases h_cont_hyp_32 with rfl | rfl
    · obtain ⟨s, hs, h1, h2⟩ := zmod_eq_lem_1142 L hp0 _ _ _ _ _ _ _ (abelian_heights_eq_lem_1558 e hω hτ _ _) h_step_hyp_26934
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, polynomial_rings_eq_of_mvpoly_poly_lem_560] at h1 h2
      linear_combination (-s * a₀ 1) * h1 + (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
    · obtain ⟨s, hs, h1, h2⟩ := zmod_eq_lem_1142 L hp0 _ _ _ _ _ _ _ (abelian_heights_eq_lem_766 e hω hτ _ _) h_step_hyp_26934
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, polynomial_rings_eq_of_mvpoly_poly_lem_560] at h1 h2
      linear_combination (s * a₀ 1) * h1 - (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
  have hx : a₀ 0 ≠ 0 := by
    intro hx0
    have hy : a₀ 1 = 0 := by
      rw [hx0] at hQ
      simpa using hQ
    apply ha₀
    funext i
    fin_cases i <;> simp [hx0, hy]
  refine ⟨hx, ?_⟩
  generalize hb : a₀ 1 / a₀ 0 = β
  have hy : a₀ 1 = β * a₀ 0 := by rw [← hb, div_mul_cancel₀ _ hx]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  linear_combination hQ - (a₀ 1 + β * a₀ 0 - e * a₀ 0) * hy

private lemma abelian_heights_prop_of_prime_zmod_lem (p : ℕ) [hp : Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (h_step_hyp_52704 : τ₀.im ≠ 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (a b : ℤ)
    (l : ℕ) (hN : a ^ 2 - e * a * b + b ^ 2 = p) (hl : (p : ℤ) ∣ (l : ℤ) ^ 2 + e * l + 1)
    (hab : (p : ℤ) ∣ a + b * l) (L : PeriodPair) (hω : L.ω₁ = τ₀ * L.ω₂)
    {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h_le_hyp_352 : L.weierstrassP (matrixZmodZmodDef_12 L p (l • a₀)) =
      L.weierstrassP (θ * matrixZmodZmodDef_12 L p a₀)) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      polynomialRingsDef_410 a' b' c' d' (polynomialRingsDef_410 (IsAbelianHeightsLtPred22 p (primeZmodDef_30 a₀))
        (IsAbelianHeightsLtPred26 p (primeZmodDef_30 a₀)) 0 (IsPrimeZmodLtPred p (primeZmodDef_30 a₀)) τ₀) = τ₀ := by
  have h_log_norm_hyp_2 : (l : ZMod p) ^ 2 + e * l + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hl
    push_cast at this
    exact this
  have h_eq_hyp_4792 : (a : ZMod p) + b * l = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hab
    push_cast at this
    exact this
  have h_ne_zero_hyp_608 : (l : ZMod p) ≠ 0 := by
    intro h
    rw [h] at h_log_norm_hyp_2
    simp at h_log_norm_hyp_2
  obtain ⟨hx, hβ⟩ := abelian_heights_ne_zero_of_prime_zmod_lem_2 L p e τ₀ θ hω hτ hθ l h_ne_zero_hyp_608 ha₀ h_le_hyp_352
  have hidx : primeZmodDef_30 a₀ = (a₀ 1 / a₀ 0).val := by simp [primeZmodDef_30, hx]
  have hlt : primeZmodDef_30 a₀ < p := hidx ▸ ZMod.val_lt _
  have h_step_hyp_7210 : polynomialRingsDef_410 (IsAbelianHeightsLtPred22 p (primeZmodDef_30 a₀)) (IsAbelianHeightsLtPred26 p (primeZmodDef_30 a₀)) 0
      (IsPrimeZmodLtPred p (primeZmodDef_30 a₀)) τ₀ = (τ₀ + ((primeZmodDef_30 a₀ : ℤ) : ℂ)) / (p : ℂ) := by
    simp [polynomialRingsDef_410, IsAbelianHeightsLtPred22, IsAbelianHeightsLtPred26, IsPrimeZmodLtPred, hlt]
  rw [h_step_hyp_7210]
  have h_zmod_eq_hyp_54 : ((primeZmodDef_30 a₀ : ℕ) : ZMod p) = a₀ 1 / a₀ 0 := by
    rw [hidx]
    exact ZMod.natCast_zmod_val _
  generalize a₀ 1 / a₀ 0 = β at hβ h_zmod_eq_hyp_54
  have hfac : (β + l) * (β - e - l) = 0 := by linear_combination hβ - h_log_norm_hyp_2
  rcases mul_eq_zero.mp hfac with hc | hc
  · refine abelian_heights_eq_of_prime_lem_12 p hp.out e τ₀ hτ h_step_hyp_52704 _ a b hN ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [h_zmod_eq_hyp_54]
      linear_combination h_eq_hyp_4792 - b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [h_zmod_eq_hyp_54]
      linear_combination b * hβ + β * (h_eq_hyp_4792 - b * hc)
  · refine abelian_heights_eq_of_prime_lem_12 p hp.out e τ₀ hτ h_step_hyp_52704 _ (a - e * b) (-b)
      (by linear_combination hN) ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [h_zmod_eq_hyp_54]
      linear_combination h_eq_hyp_4792 + b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [h_zmod_eq_hyp_54]
      linear_combination β * h_eq_hyp_4792 - b * h_log_norm_hyp_2 - b * l * hc

private lemma abelian_heights_eq_zero_lem_114 (ρ : ℂ) (hρ : ρ = Complex.exp (2 * Real.pi * Complex.I / 3)) :
    ρ ^ 2 + (1 : ℤ) * ρ + 1 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat] at h
  rw [hρ]
  push_cast
  linear_combination h

private lemma abelian_heights_ne_zero_lem_110 {e : ℤ} (he : e = 0 ∨ e = 1) {τ₀ : ℂ}
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) : τ₀.im ≠ 0 := by
  intro core_arithmetic_eq_of_has_deriv_lem
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hτ
  simp [pow_two, core_arithmetic_eq_of_has_deriv_lem] at core_arithmetic_eq_of_has_deriv_lem_2
  rcases he with rfl | rfl
  · simp at core_arithmetic_eq_of_has_deriv_lem_2
    nlinarith [sq_nonneg τ₀.re]
  · simp at core_arithmetic_eq_of_has_deriv_lem_2
    nlinarith [sq_nonneg (τ₀.re + 1 / 2)]

theorem abelian_heights_eq_of_prime_zmod_lem_28 (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) [Fact p.Prime]
    (a b : ℤ) (l : ℕ) (θ : ℂ) (hab : IsAbelianHeightsEqZeroPred p j₀ a b l θ) {μ₀ : ℂ}
    (L : PeriodPair) (hL₁ : L.ω₁ = 2 * Real.pi / μ₀ * IsAbelianHeightsLtPred20 j₀)
    (hL₂ : L.ω₂ = 2 * Real.pi / μ₀) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h_le_hyp_352 : L.weierstrassP (matrixZmodZmodDef_12 L p (l • a₀)) =
      abelianHeightsDef_506 j₀ θ (L.weierstrassP (matrixZmodZmodDef_12 L p a₀))) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      polynomialRingsDef_410 a' b' c' d' (polynomialRingsDef_410 (IsAbelianHeightsLtPred22 p (primeZmodDef_30 a₀))
        (IsAbelianHeightsLtPred26 p (primeZmodDef_30 a₀)) 0 (IsPrimeZmodLtPred p (primeZmodDef_30 a₀)) (IsAbelianHeightsLtPred20 j₀)) =
        IsAbelianHeightsLtPred20 j₀ := by
  have hω : L.ω₁ = IsAbelianHeightsLtPred20 j₀ * L.ω₂ := by
    rw [hL₁, hL₂]
    ring
  obtain ⟨h_mem_hyp_3830, h_eq_hyp_3356⟩ := hab
  rcases hj with rfl | rfl
  · rcases h_mem_hyp_3830 with ⟨h, -⟩ | ⟨-, hθ, hN, hl⟩
    · norm_num at h
    have hτ : IsAbelianHeightsLtPred20 0 ^ 2 + (1 : ℤ) * IsAbelianHeightsLtPred20 0 + 1 = 0 :=
      abelian_heights_eq_zero_lem_114 _ (by simp [IsAbelianHeightsLtPred20])
    have h_step_hyp_27092 : θ ^ 2 + ((1 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have h_step_hyp_19684 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have h_step_hyp_53306 := abelian_heights_eq_lem_212 L θ h_step_hyp_19684
      (abelian_heights_iff_lem_16 L 1 hω hτ h_step_hyp_27092) (matrixZmodZmodDef_12 L p a₀)
    refine abelian_heights_prop_of_prime_zmod_lem p 1 _ θ hτ (abelian_heights_ne_zero_lem_110 (Or.inr rfl) hτ) h_step_hyp_27092 a b l
      (by linear_combination hN) (by simpa using hl) h_eq_hyp_3356 L hω ha₀ ?_
    rw [h_le_hyp_352, h_step_hyp_53306]
    simp [abelianHeightsDef_506]
  · rcases h_mem_hyp_3830 with ⟨-, hθ, hN, hl⟩ | ⟨h, -⟩
    swap
    · norm_num at h
    have hτ : IsAbelianHeightsLtPred20 1728 ^ 2 + (0 : ℤ) * IsAbelianHeightsLtPred20 1728 + 1 = 0 := by
      simp [IsAbelianHeightsLtPred20]
    have h_step_hyp_27092 : θ ^ 2 + ((0 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have h_step_hyp_16452 : θ ^ 2 = -1 := by linear_combination hθ
    have h_step_hyp_53306 := abelian_heights_eq_lem_2246 L θ h_step_hyp_16452
      (abelian_heights_iff_lem_16 L 0 hω hτ h_step_hyp_27092) (matrixZmodZmodDef_12 L p a₀)
    refine abelian_heights_prop_of_prime_zmod_lem p 0 _ θ hτ (abelian_heights_ne_zero_lem_110 (Or.inl rfl) hτ) h_step_hyp_27092 a b l
      (by linear_combination hN) (by simpa using hl) h_eq_hyp_3356 L hω ha₀ ?_
    rw [h_le_hyp_352, h_step_hyp_53306]
    simp [abelianHeightsDef_506]

end Corollaries
