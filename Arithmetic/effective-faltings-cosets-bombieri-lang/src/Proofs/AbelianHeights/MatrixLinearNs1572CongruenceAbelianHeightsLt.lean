module
public import Proofs.AbelianHeights.MatrixLinearNs1572AbelianHeights716

@[expose] public section

namespace Corollaries.MatrixLinearNs1572

open NumberField IsDedekindDomain Polynomial WithZero

section Congruence

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation R Γ₀)

private theorem abelian_heights_lt_lem_80 [Nontrivial Γ₀] {x y : R} (hx : v x ≤ 1)
    (hy : v y ≤ 1) (hxy : v (x - y) < 1) (n : ℕ) : v (x ^ n - y ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' hx).trans_lt ih
    · exact (mul_le_of_le_one_right' ((v.map_pow _ _).trans_le (pow_le_one' hy _))).trans_lt hxy

private theorem mvpoly_poly_val_le_lem_4 {P : R[X]} (hP : ∀ k, v (P.coeff k) ≤ 1) {x : R}
    (hx : v x ≤ 1) : v (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine v.map_sum_le fun k _ ↦ ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hP k) (pow_le_one' hx _)

private theorem abelian_heights_lt_of_coeff_lem [Nontrivial Γ₀] {P : R[X]}
    (hP : ∀ k, v (P.coeff k) ≤ 1) {x y : R} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x - y) < 1) :
    v (P.eval x - P.eval y) < 1 := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun k _ ↦ ?_
  rw [← mul_sub, map_mul]
  exact (mul_le_of_le_one_left' (hP k)).trans_lt (abelian_heights_lt_lem_80 v hx hy hxy k)

end Congruence

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private theorem abelian_heights_le_lem_186 {x : ℤᵐ⁰} (hx0 : x ≠ 0) (hx : x < 1) : log x < 0 :=
  (log_lt_iff_lt_exp hx0).2 (by simpa using hx)

private theorem val_abs_ne_zero_lem_6 {x : ℤᵐ⁰} (hx : x ≤ 1) : log x ≤ 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (log_le_iff_le_exp hx0).2 (by simpa using hx)

private theorem abelian_heights_le_of_val_lem_2 {y : F} (hy0 : y ≠ 0) (hy : v.valuation F y < 1) :
    1 ≤ primeSpectrumValPrimeSpectrumDef v y := by
  have := abelian_heights_le_lem_186 ((Valuation.ne_zero_iff _).2 hy0) hy
  rw [primeSpectrumValPrimeSpectrumDef]
  omega

private theorem val_eq_lem_406 {x y r : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : x * y = r ^ 2) :
    log (v.valuation F x) + log (v.valuation F y) = 2 * log (v.valuation F r) := by
  have hxy := congrArg (fun t ↦ log (v.valuation F t)) h
  simp only [map_mul, map_pow, log_pow, nsmul_eq_mul] at hxy
  rw [log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)] at hxy
  exact_mod_cast hxy

private theorem val_lt_of_coeff_lem_2 {τ : F ≃ₐ[ℚ] F} {A B : F[X]} {z a : F}
    (ha : v.valuation F a ≤ 1) (h_step_hyp_2296 : v.valuation F (τ a) ≤ 1)
    (hA : ∀ k, v.valuation F (A.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (h_le_hyp_5712 : abelianHeightsDef_716 A B a (τ a) = 0) (hsq : ∃ q : ℚ, (z - a) * τ (z - a) = (q : F) ^ 2)
    (hza : z ≠ a) (h_step_hyp_30152 : log (v.valuation F (z - a)) = -1) :
    1 < v.valuation F (τ z) ∨ v.valuation F (abelianHeightsDef_716 A B z (τ z)) < 1 := by
  obtain ⟨q, hq⟩ := hsq
  have h_le_hyp_8702 : τ (z - a) ≠ 0 := (map_ne_zero τ).2 (sub_ne_zero.2 hza)
  have heven := val_eq_lem_406 v (sub_ne_zero.2 hza) h_le_hyp_8702 hq
  rw [map_sub τ] at heven
  rcases lt_trichotomy (v.valuation F (τ z - τ a)) 1 with hlt | heq | hgt
  · right
    have h_val_hyp_128 : v.valuation F (z - a) < 1 := by
      have h := (log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hza))).1
        (show log (v.valuation F (z - a)) < 0 by omega)
      simpa using h
    have h_eq_hyp_4402 : v.valuation F (τ z) ≤ 1 := by
      simpa using Valuation.map_add_le _ hlt.le h_step_hyp_2296
    have hL : abelianHeightsDef_716 A B z (τ z) = (z - a) * A.eval (τ z) +
        a * (A.eval (τ z) - A.eval (τ a)) + (B.eval (τ z) - B.eval (τ a)) := by
      rw [← sub_zero (abelianHeightsDef_716 A B z (τ z)), ← h_le_hyp_5712, abelianHeightsDef_716, abelianHeightsDef_716]
      ring
    rw [hL]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' (mvpoly_poly_val_le_lem_4 _ hA h_eq_hyp_4402)).trans_lt h_val_hyp_128
    · rw [map_mul]
      exact (mul_le_of_le_one_left' ha).trans_lt
        (abelian_heights_lt_of_coeff_lem _ hA h_eq_hyp_4402 h_step_hyp_2296 hlt)
    · exact abelian_heights_lt_of_coeff_lem _ hB h_eq_hyp_4402 h_step_hyp_2296 hlt
  · rw [heq, log_one] at heven
    omega
  · left
    by_contra h
    exact absurd hgt (not_lt.2 (Valuation.map_sub_le _ (not_lt.1 h) h_step_hyp_2296))

open scoped Classical in
theorem abelian_heights_mem_lem_58 : PrimeSpectrumCoeffValStruct := by
  intro F _ _ τ M p A B v z hR _ hA hB hL hsq h_mem_hyp_2100 h_step_hyp_58444 h_step_hyp_35970
  have h_eq_hyp_7056 : ∀ i, p i ∈ artinGaloisDef_966 τ p := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h_step_hyp_17338 : ∀ i, τ (p i) ∈ artinGaloisDef_966 τ p := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j ↦ τ (p j)) (Finset.mem_univ i))
  have hS : 0 ≤ ∑ ρ ∈ artinGaloisDef_966 τ p \ Finset.univ.image p,
      (if v.valuation F (z - ρ) < 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
  have h_step_hyp_21172 : 0 ≤ (if 1 < v.valuation F z then (1 : ℝ) else 0) := ite_nonneg zero_le_one le_rfl
  have h_le_hyp_3204 : 0 ≤ (if 1 < v.valuation F (τ z) then (1 : ℝ) else 0) :=
    ite_nonneg zero_le_one le_rfl
  have h_le_hyp_4022 : (0 : ℝ) ≤ primeSpectrumValPrimeSpectrumDef v (abelianHeightsDef_716 A B z (τ z)) := Nat.cast_nonneg _
  have h_step_hyp_1454 : (0 : ℝ) ≤ ∑ i, (primeSpectrumValPrimeSpectrumDef v (z - p i) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  by_cases hz : 1 < v.valuation F z
  · simp only [hz, ↓reduceIte]
    linarith
  obtain ⟨ρ, h_le_hyp_13792, hρ⟩ := h_step_hyp_35970.resolve_left hz
  by_cases h_padic_norm_hyp : ρ ∈ Finset.univ.image p
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h_padic_norm_hyp
    have hzi : z ≠ p i := fun h ↦ h_mem_hyp_2100 (h ▸ h_eq_hyp_7056 i)
    have hi : (primeSpectrumValPrimeSpectrumDef v (z - p i) : ℝ) ≤ ∑ j, (primeSpectrumValPrimeSpectrumDef v (z - p j) : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ (primeSpectrumValPrimeSpectrumDef v (z - p j) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    have h1 := abelian_heights_le_of_val_lem_2 v (sub_ne_zero.2 hzi) hρ
    by_cases h2 : 2 ≤ primeSpectrumValPrimeSpectrumDef v (z - p i)
    · have h2' : (2 : ℝ) ≤ primeSpectrumValPrimeSpectrumDef v (z - p i) := by exact_mod_cast h2
      linarith
    have h_step_hyp_30152 : log (v.valuation F (z - p i)) = -1 := by
      have := val_abs_ne_zero_lem_6 hρ.le
      rw [primeSpectrumValPrimeSpectrumDef] at h1 h2
      omega
    rcases val_lt_of_coeff_lem_2 v (hR _ (h_eq_hyp_7056 i)) (hR _ (h_step_hyp_17338 i)) hA hB (hL i) (hsq i) hzi
      h_step_hyp_30152 with h_eq_hyp_4402 | h_step_hyp_62280
    · simp only [h_eq_hyp_4402, ↓reduceIte]
      linarith
    · have h_eq_hyp_8490 : (1 : ℝ) ≤ primeSpectrumValPrimeSpectrumDef v (z - p i) := by exact_mod_cast h1
      have val_fld_5668 : (1 : ℝ) ≤ primeSpectrumValPrimeSpectrumDef v (abelianHeightsDef_716 A B     z (τ z)) := by
        exact_mod_cast abelian_heights_le_of_val_lem_2 v h_step_hyp_58444 h_step_hyp_62280
      linarith
  · have h_le_hyp_10326 := Finset.single_le_sum
      (f := fun ρ ↦ if v.valuation F (z - ρ) < 1 then (1 : ℝ) else 0)
      (fun _ _ ↦ ite_nonneg zero_le_one le_rfl) (Finset.mem_sdiff.2 ⟨h_le_hyp_13792, h_padic_norm_hyp⟩)
    simp only [hρ, ↓reduceIte] at h_le_hyp_10326
    linarith

end Corollaries.MatrixLinearNs1572
