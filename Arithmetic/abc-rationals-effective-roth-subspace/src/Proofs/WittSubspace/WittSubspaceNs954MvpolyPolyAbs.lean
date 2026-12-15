import Proofs.AbelianHeights.TowerConstantsMvpolyPolyPred112
import Proofs.PolynomialRings.CountingFieldsBoundsWittSubspaceEq
import Proofs.CombinatoricsGraph.PolynomialRingsNs54MvpolyPolySupp

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.WittSubspaceNs954
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial Height Arithmetic2.V.EffectiveForm
open Fintype (card)

def mvpolyPolyAbsDef_88 {ι : Type} (u : ℚ) (y : ι → ℚ) : Option ι → ℚ := fun o => o.elim u y

def mvpolyPolyDef_416 {ι Φ : Type} (ξ : Φ → MvPolynomial ι ℤ) : Option (Φ ⊕ Φ ⊕ Φ) →
    MvPolynomial (Option ι) ℤ
  | none => X none
  | some (Sum.inl i) => rename some (ξ i)
  | some (Sum.inr (Sum.inl i)) => rename some (ξ i) + X none
  | some (Sum.inr (Sum.inr i)) => rename some (ξ i) + C 1

def mvpolyPolyDef_928 {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (P : MvPolynomial ι ℤ) :
    Fin s → ℚ := fun a => mvpolyPolyDerivDef_50 y (v a) P / aeval y P

def mvpolyPolyDef_580 (K : ℕ) (t : ℚ) : Fin (2 * K + 1) :=
  ⟨min (Int.toNat (⌊(2 : ℚ) * t⌋ + K)) (2 * K),
      lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_418 {σ : Type} [Fintype σ] (e v : σ → ℚ) (p q : MvPolynomial σ ℤ) :
    mvpolyPolyDerivDef_50 e v (p + q) = mvpolyPolyDerivDef_50 e v p + mvpolyPolyDerivDef_50 e v q := by
  simp [mvpolyPolyDerivDef_50, mul_add, Finset.sum_add_distrib]

theorem witt_subspace_eq_of_mvpoly_poly_lem_154 {σ : Type} [Fintype σ] (e v w : σ → ℚ) (f : MvPolynomial σ ℤ) :
    mvpolyPolyDerivDef_50 e (v - w) f = mvpolyPolyDerivDef_50 e v f - mvpolyPolyDerivDef_50 e w f := by
  simp [mvpolyPolyDerivDef_50, sub_mul, Finset.sum_sub_distrib]

theorem witt_subspace_eq_zero_lem_96 {σ : Type} [Fintype σ] (e v : σ → ℚ) (c : ℤ) : mvpolyPolyDerivDef_50 e v (C c) = 0 := by
  simp [mvpolyPolyDerivDef_50]

theorem mvpoly_poly_deriv_eq_lem_246 {σ : Type} [Fintype σ] (e v : σ → ℚ) (j : σ) : mvpolyPolyDerivDef_50 e v (X j) = v j := by
  unfold mvpolyPolyDerivDef_50
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [pderiv_X_of_ne (Ne.symm hi)]; simp) (by simp)]
  simp [pderiv_X_self]

theorem sum_eq_of_mvpoly_poly_lem_30 {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (z : Fin s → ℚ)
    (P : MvPolynomial ι ℤ) : z ⬝ᵥ mvpolyPolyDef_928 y v P = mvpolyPolyDerivDef_50 y (∑ a, z a • v a) P / aeval y P := by
  rw [CountingFieldsBounds.PolynomialRingsNs1406.sum_eq_of_mvpoly_poly_lem_90, Finset.sum_div]
  simp only [dotProduct, mvpolyPolyDef_928, mul_div_assoc]

variable {ι Φ : Type} [Fintype ι]

omit [Fintype ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_382 (u : ℚ) (y : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (mvpolyPolyAbsDef_88 u y) (rename some f) = aeval y f := by
  rw [aeval_rename]; rfl

theorem witt_subspace_eq_of_mvpoly_poly_lem_26 (u : ℚ) (y : ι → ℚ) (w : Option ι → ℚ) (f : MvPolynomial ι ℤ) :
    mvpolyPolyDerivDef_50 (mvpolyPolyAbsDef_88 u y) w (rename some f) = mvpolyPolyDerivDef_50 y (w ∘ some) f :=
  CountingFieldsBounds.PolynomialRingsNs1406.mvpoly_poly_eq_lem_2510 (Option.some_injective ι) _ _ _

omit [Fintype ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_118 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) :
    aeval (mvpolyPolyAbsDef_88 u y) (mvpolyPolyDef_416 ξ none) = u := by
  simp [mvpolyPolyDef_416, mvpolyPolyAbsDef_88]

omit [Fintype ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_232 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (mvpolyPolyAbsDef_88 u y) (mvpolyPolyDef_416 ξ (some (Sum.inl i))) = aeval y (ξ i) :=
  witt_subspace_eq_of_mvpoly_poly_lem_382 u y (ξ i)

omit [Fintype ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_272 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (mvpolyPolyAbsDef_88 u y) (mvpolyPolyDef_416 ξ (some (Sum.inr (Sum.inl i)))) = aeval y (ξ i) + u := by
  show aeval (mvpolyPolyAbsDef_88 u y) (rename some (ξ i) + X none) = _
  rw [map_add, witt_subspace_eq_of_mvpoly_poly_lem_382, aeval_X]; rfl

omit [Fintype ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_60 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (mvpolyPolyAbsDef_88 u y) (mvpolyPolyDef_416 ξ (some (Sum.inr (Sum.inr i)))) = aeval y (ξ i) + 1 := by
  show aeval (mvpolyPolyAbsDef_88 u y) (rename some (ξ i) + C 1) = _
  rw [map_add, witt_subspace_eq_of_mvpoly_poly_lem_382, aeval_C, map_one]

theorem witt_subspace_eq_of_mvpoly_poly_lem_386 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ) :
    mvpolyPolyDerivDef_50 (mvpolyPolyAbsDef_88 u y) w (mvpolyPolyDef_416 ξ none) = w none :=
  mvpoly_poly_deriv_eq_lem_246 _ _ _

theorem witt_subspace_eq_of_mvpoly_poly_lem_130 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ)
    (i : Φ) :
    mvpolyPolyDerivDef_50 (mvpolyPolyAbsDef_88 u y) w (mvpolyPolyDef_416 ξ (some (Sum.inl i))) = mvpolyPolyDerivDef_50 y (w ∘ some) (ξ i) :=
  witt_subspace_eq_of_mvpoly_poly_lem_26 u y w (ξ i)

theorem witt_subspace_eq_of_mvpoly_poly_lem_128 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    mvpolyPolyDerivDef_50 (mvpolyPolyAbsDef_88 u y) w (mvpolyPolyDef_416 ξ (some (Sum.inr (Sum.inl i)))) =
        mvpolyPolyDerivDef_50 y (w ∘ some) (ξ i) + w none := by
  show mvpolyPolyDerivDef_50 (mvpolyPolyAbsDef_88 u y) w (rename some (ξ i) + X none) = _
  rw [witt_subspace_eq_of_mvpoly_poly_lem_418, witt_subspace_eq_of_mvpoly_poly_lem_26, mvpoly_poly_deriv_eq_lem_246]

theorem witt_subspace_eq_of_mvpoly_poly_lem_340 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    mvpolyPolyDerivDef_50 (mvpolyPolyAbsDef_88 u y) w (mvpolyPolyDef_416 ξ (some (Sum.inr (Sum.inr i)))) =
        mvpolyPolyDerivDef_50 y (w ∘ some) (ξ i) := by
  show mvpolyPolyDerivDef_50 (mvpolyPolyAbsDef_88 u y) w (rename some (ξ i) + C 1) = _
  rw [witt_subspace_eq_of_mvpoly_poly_lem_418, witt_subspace_eq_of_mvpoly_poly_lem_26, witt_subspace_eq_zero_lem_96, add_zero]

theorem log_height_padic_norm_log_eq_zero_lem (n : ℕ) : logHeight₁ ((2 : ℚ) ^ n) = n * Real.log 2 := by
  rw [logHeight₁_pow]
  congr 1
  simpa using Rat.logHeight₁_natCast 2

theorem witt_subspace_eq_zero_of_padic_norm_prime_lem {x : ℚ} (h : ∀ q : ℕ, q.Prime → padicNorm q x ≤ 1)
    (hx : |x| < 1) :
    x = 0 := by
  have hden : x.den = 1 := by
    by_contra hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    haveI := Fact.mk hp
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have h2 := Nat.dvd_gcd (Int.natCast_dvd.1 hn) hpd
      rw [x.reduced.gcd_eq_one] at h2
      exact hp.not_dvd_one h2
    have hn1 : padicNorm p (x.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hnum
    have core_arithmetic_eq_lem_3242 : padicNorm p (x.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hpd
    have core_arithmetic_exists_lem_828 : 0 < padicNorm p (x.den : ℚ) := by
      rcases (padicNorm.nonneg (p := p) (x.den : ℚ)).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (padicNorm.zero_of_padicNorm_eq_zero h'.symm) (by exact_mod_cast x.den_nz)
    have h3 := h p hp
    rw [← Rat.num_div_den x, padicNorm.div, hn1, div_le_one core_arithmetic_exists_lem_828] at h3
    linarith
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, x = z := ⟨x.num, (Rat.coe_int_num_of_den_eq_one hden).symm⟩
  have h3 : |z| < 1 := by exact_mod_cast hx
  have h4 : z = 0 := by rw [abs_lt] at h3; omega
  simp [h4]

theorem padic_norm_le_of_prime_lem_14 {M n q : ℕ} (hq : q.Prime) {x z : ℚ} (hz : z = 2 ^ n)
    (h : padicNorm q x ≤ ((if q ∣ M ∨ padicNorm q z = 1 then 1 else q : ℕ) : ℚ)) :
        padicNorm q (2 * x) ≤ 1 := by
  haveI := Fact.mk hq
  subst hz
  rw [padicNorm.mul]
  by_cases h2 : q = 2
  · subst h2
    have h_step_hyp_13280 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
      have := padicNorm.padicNorm_p_of_prime (p := 2)
      exact_mod_cast this
    have hle : padicNorm 2 x ≤ 2 := h.trans (by split_ifs <;> norm_num)
    rw [h_step_hyp_13280]
    linarith
  · have hnd : ¬ q ∣ 2 ^ n := fun hd => h2
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hd))
    have hu : padicNorm q ((2 : ℚ) ^ n) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) (2 ^ n)).2 hnd
      exact_mod_cast this
    have h2' : padicNorm q (2 : ℚ) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) 2).2
        (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd))
      exact_mod_cast this
    rw [if_pos (Or.inr hu), Nat.cast_one] at h
    rw [h2', one_mul]
    exact h

end WittSubspaceNs954

open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial Height Arithmetic2.V.EffectiveForm
open Fintype (card)

open WittSubspaceNs954 in
theorem witt_subspace_le_lem_1186 : WittSubspaceNs954 := by
  intro _ h_step_hyp_56438 h_step_hyp_56518 A m k M ρ C ι Φ _ _ y ξ t J abs_eq_lem_500 hA hk hM hξ hy matrix_eq_zero_lem_168 h_le_hyp_4602 h_card_hyp_132
  classical
  have hJ1 : (1 : ℝ) ≤ J := le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))) matrix_eq_zero_lem_168
  set n : ℕ := ⌈J⌉₊ with hn
  have h_mem_hyp_1250 : J ≤ n := Nat.le_ceil J
  have hn1 : (n : ℝ) < J + 1 := Nat.ceil_lt_add_one (by linarith)
  have h_log_eq_hyp_6 := Real.log_two_gt_d9
  have h_log_lt_hyp_34 := Real.log_two_lt_d9
  have matrix_linear_eq_lem_5150 : Real.exp (J / 2) < (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_right h_mem_hyp_1250 (le_of_lt (lt_trans (by norm_num) h_log_eq_hyp_6))]
  have h_le_hyp_9114 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have h_step_hyp_46682 : 2 ^ A ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAn : 2 ^ A + 1 ≤ 2 ^ (3 * A + 2) := by
    calc 2 ^ A + 1 ≤ 2 ^ A + 2 ^ A := Nat.add_le_add_left h_le_hyp_9114 _
      _ = 2 ^ (A + 1) := by ring
      _ ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard : card (Option ι) + card (Option (Φ ⊕ Φ ⊕ Φ)) ≤ 3 * A + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum]; omega
  have hsym : ∀ o, Bounded2 (2 ^ (3 * A + 2)) (mvpolyPolyDef_416 ξ o) := by
    have hX : Bounded2 (2 ^ A) (X none : MvPolynomial (Option ι) ℤ) :=
      MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_9114 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)
    have hC : Bounded2 (2 ^ A) (MvPolynomial.C 1 : MvPolynomial (Option ι) ℤ) :=
      MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    rintro (_ | i | i | i)
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 Nat.one_le_two_pow
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_46682
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hξ i) _)
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hAn
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020
              (hξ i) _) hX)
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hAn
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020
              (hξ i) _) hC)
  have val_fld_5760 : (4 : ℝ) ≤ 2 ^ (3 * A + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_le_hyp_10848 : (2 : ℝ) ^ A ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_eq_hyp_7622 : ∀ l, logHeight₁ (mvpolyPolyAbsDef_88 (2 ^ n) y l) ≤ 2 ^ (3 * A + 2) * J := by
    rintro (_ | l)
    · show logHeight₁ ((2 : ℚ) ^ n) ≤ _
      rw [log_height_padic_norm_log_eq_zero_lem]
      nlinarith [mul_le_mul_of_nonneg_left h_log_lt_hyp_34.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        mul_le_mul_of_nonneg_right val_fld_5760 (by linarith : (0 : ℝ) ≤ J)]
    · exact (hy l).trans (mul_le_mul_of_nonneg_right h_le_hyp_10848 (by linarith))
  rcases h_step_hyp_56518 (3 * A + 2) m k (Option ι) (Option (Φ ⊕ Φ ⊕ Φ)) (mvpolyPolyAbsDef_88 (2 ^ n) y)
      (mvpolyPolyDef_416 ξ)
      (t.trans Function.Embedding.some) J hcard hk hsym h_eq_hyp_7622 matrix_eq_zero_lem_168 with h_step_hyp_30148 | ⟨s, v, matrix_linear_exists_of_surj_lem, hli, hfr⟩
  · exact Or.inl h_step_hyp_30148
  right
  have hsA : s ≤ A + 1 := by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at this
    omega
  have h_lt_hyp_184 : (0 : ℝ) < (ρ : ℝ) ^ k := lt_of_le_of_lt (by positivity) h_card_hyp_132
  have h_le_hyp_10326 : 1 ≤ ρ := by
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_pow hk.ne'] at h_lt_hyp_184
      exact absurd h_lt_hyp_184 (lt_irrefl 0)
    · exact h0
  set R : ℕ := (A + 1) * ρ with hR
  have h_le_hyp_3848 : (4 * (R : ℚ)) < 2 ^ n := by
    have h : 4 * (R : ℝ) < (2 : ℝ) ^ n := by
      have : (R : ℝ) = (A + 1) * ρ := by rw [hR]; push_cast; ring
      rw [this]
      linarith [h_le_hyp_4602, matrix_linear_eq_lem_5150]
    exact_mod_cast h
  set N : ℕ := 2 * (2 * R) + 1 with hN
  let h_eq_hyp_2304 : (Fin s → ℚ) → Fin (C * N) := fun x =>
    finProdFinEquiv (abs_eq_lem_500 (fun l => (∑ a, x a • v a) (some l)),
      mvpolyPolyDef_580 (2 * R) (x ⬝ᵥ mvpolyPolyDef_928 (mvpolyPolyAbsDef_88 (2 ^ n) y) v (mvpolyPolyDef_416 ξ none)))
  have h_sum_hyp_304 : ((C * N : ℕ) : ℝ) * M * Real.exp (2 * J) < (ρ : ℝ) ^ s := by
    have h_lt_hyp_872 : (ρ : ℝ) ^ k ≤ (ρ : ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast h_le_hyp_10326) matrix_linear_exists_of_surj_lem
    have : ((C * N : ℕ) : ℝ) = C * (4 * ((A + 1) * ρ) + 1) := by rw [hN, hR]; push_cast; ring
    rw [this]
    linarith
  obtain ⟨x, x', coeff_ne_zero_of_val_lem, hcol, supp_coeff_le_of_mvpoly_poly_lem_80, diff_on_diff_exists_lem_8⟩ :=
      h_step_hyp_56438 s {o // aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ o) ≠ 0}
      (fun o => aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ o.1))
      (fun o => mvpolyPolyDef_928 (mvpolyPolyAbsDef_88 (2 ^ n) y) v (mvpolyPolyDef_416 ξ o.1)) (2 * J) M ρ
      (C * N) h_eq_hyp_2304 (fun o => o.2) hM hfr h_sum_hyp_304
  set X₁ : Option ι → ℚ := ∑ a, x a • v a with hX₁
  set X₂ : Option ι → ℚ := ∑ a, x' a • v a with hX₂
  set W : Option ι → ℚ := ∑ a, (x - x') a • v a with hW
  have h_eq_hyp_8822 : W = X₁ - X₂ := by
    simp only [hW, hX₁, hX₂, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.1 hli (x - x') h0
    exact coeff_ne_zero_of_val_lem (sub_eq_zero.1 (funext fun a => by simpa using this a))
  have h_step_hyp_18170 : abs_eq_lem_500 (fun l => X₁ (some l)) = abs_eq_lem_500 (fun l => X₂ (some l)) ∧
      mvpolyPolyDef_580 (2 * R) (x ⬝ᵥ mvpolyPolyDef_928 (mvpolyPolyAbsDef_88 (2 ^ n) y) v (mvpolyPolyDef_416 ξ none)) =
        mvpolyPolyDef_580 (2 * R) (x' ⬝ᵥ mvpolyPolyDef_928 (mvpolyPolyAbsDef_88 (2 ^ n) y) v (mvpolyPolyDef_416 ξ none)) :=
    Prod.mk.inj (finProdFinEquiv.injective hcol)
  have h_tot_deg_le_hyp_12 : ∀ P, (x - x') ⬝ᵥ mvpolyPolyDef_928 (mvpolyPolyAbsDef_88 (2 ^ n) y) v P =
      mvpolyPolyDerivDef_50 (mvpolyPolyAbsDef_88 (2 ^ n) y) W P / aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) P :=
    fun P => sum_eq_of_mvpoly_poly_lem_30 _ _ (x - x') P
  have h_lt_hyp_96 : (s : ℚ) * ρ ≤ (R : ℚ) := by
    rw [hR]; push_cast; gcongr; exact_mod_cast hsA
  have hbd' : ∀ o, aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ o) ≠ 0 →
      |x ⬝ᵥ mvpolyPolyDef_928 (mvpolyPolyAbsDef_88 (2 ^ n) y) v (mvpolyPolyDef_416 ξ o)| ≤ R ∧
      |x' ⬝ᵥ mvpolyPolyDef_928 (mvpolyPolyAbsDef_88 (2 ^ n) y) v (mvpolyPolyDef_416 ξ o)| ≤ R := by
    intro o ho
    have h := supp_coeff_le_of_mvpoly_poly_lem_80 ⟨o, ho⟩
    exact ⟨h.1.trans h_lt_hyp_96, h.2.trans h_lt_hyp_96⟩
  have h_step_hyp_16680 : ∀ o, aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ o) ≠ 0 →
      |mvpolyPolyDerivDef_50 (mvpolyPolyAbsDef_88 (2 ^ n) y) X₁ (mvpolyPolyDef_416 ξ o)| ≤
          R * |aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ o)| ∧
      |mvpolyPolyDerivDef_50 (mvpolyPolyAbsDef_88 (2 ^ n) y) X₂ (mvpolyPolyDef_416 ξ o)| ≤
          R * |aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ o)| := by
    intro o ho
    have h := hbd' o ho
    rw [sum_eq_of_mvpoly_poly_lem_30, sum_eq_of_mvpoly_poly_lem_30, abs_div, abs_div,
      div_le_iff₀ (abs_pos.2 ho), div_le_iff₀ (abs_pos.2 ho)] at h
    exact h
  have h_log_hyp_218 : ∀ o, aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ o) ≠ 0 → ∀ q : ℕ, q.Prime →
      padicNorm q ((x - x') ⬝ᵥ mvpolyPolyDef_928 (mvpolyPolyAbsDef_88 (2 ^ n) y) v (mvpolyPolyDef_416 ξ o)) ≤
        ((if q ∣ M ∨ padicNorm q (aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ o)) =
            1 then 1 else q : ℕ) : ℚ) :=
    fun o ho q hq => diff_on_diff_exists_lem_8 ⟨o, ho⟩ q hq
  have witt_subspace_eq_zero_lem_174 : ∀ o, aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ o) = 2 ^ n →
      |2 * ((x - x') ⬝ᵥ mvpolyPolyDef_928 (mvpolyPolyAbsDef_88 (2 ^ n) y) v (mvpolyPolyDef_416 ξ o))| < 1 →
      (x - x') ⬝ᵥ mvpolyPolyDef_928 (mvpolyPolyAbsDef_88 (2 ^ n) y) v (mvpolyPolyDef_416 ξ o) = 0 := by
    intro o core_arithmetic_eq_lem_15176 h_step_hyp_47216
    have ho : aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ o) ≠ 0 := by rw [core_arithmetic_eq_lem_15176]; positivity
    have := witt_subspace_eq_zero_of_padic_norm_prime_lem (fun q hq =>
        padic_norm_le_of_prime_lem_14 hq core_arithmetic_eq_lem_15176 (h_log_hyp_218 o ho q hq)) h_step_hyp_47216
    linarith
  have h_mem_hyp_204 : W none = 0 := by
    have finrank_le_lem_38 : aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ none) ≠ 0 := by
      rw [witt_subspace_eq_of_mvpoly_poly_lem_118]; positivity
    have hb := hbd' none finrank_le_lem_38
    have h_eq_hyp_3334 := CountingFieldsBounds.PolynomialRingsNs1406.abs_lt_lem_40 (c := 2) (B := (R : ℚ))
      (K := 2 * R) (by norm_num) (le_of_eq (by push_cast; ring)) hb.1 hb.2
      (congrArg Fin.val h_step_hyp_18170.2)
    have h0 := witt_subspace_eq_zero_lem_174 none (witt_subspace_eq_of_mvpoly_poly_lem_118 _ y ξ) (by
      rw [sub_dotProduct, abs_mul, abs_two]
      linarith)
    rw [h_tot_deg_le_hyp_12, witt_subspace_eq_of_mvpoly_poly_lem_386, witt_subspace_eq_of_mvpoly_poly_lem_118] at h0
    exact (div_eq_zero_iff.1 h0).resolve_right (by positivity)
  have h_step_hyp_52424 : W ∘ some = X₁ ∘ some - X₂ ∘ some := by rw [h_eq_hyp_8822]; rfl
  have hD : ∀ i, aeval y (ξ i) = 0 → mvpolyPolyDerivDef_50 y (W ∘ some) (ξ i) = 0 := by
    intro i h0
    have hv1 : aeval (mvpolyPolyAbsDef_88 (2 ^ n) y)
        (mvpolyPolyDef_416 ξ (some (Sum.inr (Sum.inr i)))) = 1 := by
      rw [witt_subspace_eq_of_mvpoly_poly_lem_60, h0, zero_add]
    have hb := h_step_hyp_16680 _ (by rw [hv1]; exact one_ne_zero)
    rw [hv1, witt_subspace_eq_of_mvpoly_poly_lem_340, witt_subspace_eq_of_mvpoly_poly_lem_340, abs_one, mul_one] at hb
    have val_fld_5152 : |mvpolyPolyDerivDef_50 y (W ∘ some) (ξ i)| ≤ 2 * R := by
      rw [h_step_hyp_52424, witt_subspace_eq_of_mvpoly_poly_lem_154]
      have h1 := abs_le.1 hb.1
      have h2 := abs_le.1 hb.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hvu : aeval (mvpolyPolyAbsDef_88 (2 ^ n) y) (mvpolyPolyDef_416 ξ (some (Sum.inr (Sum.inl i)))) =
        2 ^ n := by
      rw [witt_subspace_eq_of_mvpoly_poly_lem_272, h0, zero_add]
    have hz := witt_subspace_eq_zero_lem_174 _ hvu (by
      rw [h_tot_deg_le_hyp_12, hvu, witt_subspace_eq_of_mvpoly_poly_lem_128, h_mem_hyp_204, add_zero, abs_mul, abs_two, abs_div,
        abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n)]
      rw [show 2 * (|mvpolyPolyDerivDef_50 y (W ∘ some) (ξ i)| / 2 ^ n) =
          2 * |mvpolyPolyDerivDef_50 y (W ∘ some) (ξ i)| / 2 ^ n by ring,
        div_lt_one (by positivity)]
      linarith)
    rw [h_tot_deg_le_hyp_12, hvu, witt_subspace_eq_of_mvpoly_poly_lem_128, h_mem_hyp_204, add_zero] at hz
    exact (div_eq_zero_iff.1 hz).resolve_right (by positivity)
  have hsome : (fun l => X₁ (some l)) - (fun l => X₂ (some l)) = W ∘ some := by rw [h_eq_hyp_8822]; rfl
  refine ⟨fun l => X₁ (some l), fun l => X₂ (some l), ?_, h_step_hyp_18170.1, fun i => ⟨?_, fun hi => ?_⟩⟩
  · intro h
    apply h_prod_ne_zero_hyp_6
    funext o
    rcases o with _ | l
    · exact h_mem_hyp_204
    · have hl := congrFun h l
      show W (some l) = 0
      rw [h_eq_hyp_8822, Pi.sub_apply]
      exact sub_eq_zero.2 hl
  · intro q hq
    rw [hsome]
    by_cases h0 : aeval y (ξ i) = 0
    · rw [hD i h0, h0]
      simp
    · haveI := Fact.mk hq
      have core_arithmetic_eq_lem_15176 := witt_subspace_eq_of_mvpoly_poly_lem_232 (2 ^ n) y ξ i
      have h := h_log_hyp_218 (some (Sum.inl i)) (by rw [core_arithmetic_eq_lem_15176]; exact h0) q hq
      rw [h_tot_deg_le_hyp_12, core_arithmetic_eq_lem_15176, witt_subspace_eq_of_mvpoly_poly_lem_130] at h
      rw [show mvpolyPolyDerivDef_50 y (W ∘ some) (ξ i) =
          aeval y (ξ i) * (mvpolyPolyDerivDef_50 y (W ∘ some) (ξ i) / aeval y (ξ i)) by
        field_simp, padicNorm.mul]
      exact mul_le_mul_of_nonneg_left h (padicNorm.nonneg _)
  · have core_arithmetic_eq_lem_15176 := witt_subspace_eq_of_mvpoly_poly_lem_232 (2 ^ n) y ξ i
    have hb := h_step_hyp_16680 (some (Sum.inl i)) (by rw [core_arithmetic_eq_lem_15176]; exact hi)
    rw [core_arithmetic_eq_lem_15176, witt_subspace_eq_of_mvpoly_poly_lem_130, witt_subspace_eq_of_mvpoly_poly_lem_130] at hb
    exact hb

end ExplicitBounds.CountingFieldsBounds.TowerConstants

end
