module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart101

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology

private def coreArithmeticDef_1684 {R : Type*} [CommRing R] (x c j Y₁ Z₂ Z₃ w : R) : R :=
  (2 * Y₁ * Z₃ - 3 * Z₂ ^ 2) * (x + c) ^ 2 * (w ^ 2 * (x * w + c) ^ 2) +
    Y₁ ^ 4 * ((j + x * w) ^ 2 - 1968 * (j + x * w) + 2654208) * (x + c) ^ 2 -
    Y₁ ^ 2 * ((j + x) ^ 2 - 1968 * (j + x) + 2654208) * (w ^ 2 * (x * w + c) ^ 2)

private def coreArithmeticDef_1808 {R : Type*} [CommRing R] (x c j Y₁ Z₂ Z₃ w e p G H δ : R) : R :=
  (2 * (p * (Z₃ + e * H) + Y₁ * H) - 3 * G * (2 * Z₂ + e * G)) * (x + c) ^ 2 *
      ((w + e * δ) ^ 2 * (x * (w + e * δ) + c) ^ 2) +
    (2 * Y₁ * Z₃ - 3 * Z₂ ^ 2) * (x + c) ^ 2 *
      (δ * (w + e * δ + w) * (x * (w + e * δ) + c) ^ 2 +
        w ^ 2 * (x * δ * (x * (w + e * δ) + c + x * w + c))) +
    p * ((Y₁ + e * p) ^ 3 + (Y₁ + e * p) ^ 2 * Y₁ + (Y₁ + e * p) * Y₁ ^ 2 + Y₁ ^ 3) *
      ((j + x * (w + e * δ)) ^ 2 - 1968 * (j + x * (w + e * δ)) + 2654208) * (x + c) ^ 2 +
    Y₁ ^ 4 * (x * δ * (x * (w + e * δ) + x * w + 2 * j - 1968)) * (x + c) ^ 2 -
    (p * (Y₁ + e * p + Y₁) * ((j + x) ^ 2 - 1968 * (j + x) + 2654208) *
        ((w + e * δ) ^ 2 * (x * (w + e * δ) + c) ^ 2) +
      Y₁ ^ 2 * ((j + x) ^ 2 - 1968 * (j + x) + 2654208) *
        (δ * (w + e * δ + w) * (x * (w + e * δ) + c) ^ 2 +
          w ^ 2 * (x * δ * (x * (w + e * δ) + c + x * w + c))))

private lemma core_arithmetic_eq_lem_18208 {R : Type*} [CommRing R] (x c j Y₁ Z₂ Z₃ w e p G H δ : R) :
    coreArithmeticDef_1684 x c j (Y₁ + e * p) (Z₂ + e * G) (Z₃ + e * H) (w + e * δ) -
        coreArithmeticDef_1684 x c j Y₁ Z₂ Z₃ w = e * coreArithmeticDef_1808 x c j Y₁ Z₂ Z₃ w e p G H δ := by
  unfold coreArithmeticDef_1684 coreArithmeticDef_1808
  ring

private lemma core_arithmetic_eq_lem_1918 {R : Type*} [CommRing R] (c j Y₁ w p G H δ : R) :
    coreArithmeticDef_1808 0 c j Y₁ 0 0 w 0 p G H δ =
      2 * Y₁ * H * c ^ 2 * (w ^ 2 * c ^ 2) + 4 * p * Y₁ ^ 3 * (j ^ 2 - 1968 * j + 2654208) * c ^ 2 -
        (2 * p * Y₁ * (j ^ 2 - 1968 * j + 2654208) * (w ^ 2 * c ^ 2) +
          Y₁ ^ 2 * (j ^ 2 - 1968 * j + 2654208) * (2 * δ * w * c ^ 2)) := by
  unfold coreArithmeticDef_1808
  ring

private lemma core_arithmetic_eq_lem_21540 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x c j Y₁ Z₂ Z₃ w e p G H δ : R) :
    f (coreArithmeticDef_1808 x c j Y₁ Z₂ Z₃ w e p G H δ) =
      coreArithmeticDef_1808 (f x) (f c) (f j) (f Y₁) (f Z₂) (f Z₃) (f w) (f e) (f p) (f G) (f H)
        (f δ) := by
  simp only [coreArithmeticDef_1808, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma deriv_eq_lem_554 (n : ℕ) (g : ℂ⟦X⟧) :
    derivative (X ^ (n + 1) * g) = X ^ n * ((n + 1 : ℂ⟦X⟧) * g + X * derivative g) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, derivative_X]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private lemma deriv_eq_lem_820 (n : ℕ) (g : ℂ⟦X⟧) :
    X * derivative (X ^ n * g) = X ^ n * ((n : ℂ⟦X⟧) * g + X * derivative g) := by
  rcases n with _ | n
  · simp
  · rw [deriv_eq_lem_554]
    push_cast
    ring

private lemma deriv_eq_zero_lem_30 {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {u : ℂ} {φ w : ℂ⟦X⟧}
    (hφ : IsMvpolyPolyCoeffEqZeroPred2 (j₀ : ℂ) u φ) (hw : φ = X * w) :
    coreArithmeticDef_1684 X (C (2 * (j₀ : ℂ) - 1728)) (C (j₀ : ℂ)) (derivative φ)
      (X * derivative (derivative φ)) (X ^ 2 * derivative (derivative (derivative φ))) w = 0 := by
  obtain ⟨-, -, h⟩ := hφ
  have h' := h _ _ rfl rfl
  have hX : (X : ℂ⟦X⟧) ^ 2 ≠ 0 := pow_ne_zero 2 X_ne_zero
  refine (mul_eq_zero.mp ?_).resolve_left hX
  unfold coreArithmeticDef_1684
  rcases hj with rfl | rfl
  · simp only [Int.cast_zero, mul_zero, zero_sub, map_zero, zero_add, map_neg, map_ofNat] at h' ⊢
    rw [hw] at h' ⊢
    linear_combination h'
  · simp only [Int.cast_ofNat, map_sub, map_mul, map_ofNat] at h' ⊢
    rw [hw] at h' ⊢
    linear_combination h'

theorem core_arithmetic_eq_lem_17598 {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {u : ℂ} (hu : u ≠ 0) {φ ψ : ℂ⟦X⟧}
    (h₁ : IsMvpolyPolyCoeffEqZeroPred2 (j₀ : ℂ) u φ) (h₂ : IsMvpolyPolyCoeffEqZeroPred2 (j₀ : ℂ) u ψ) : φ = ψ := by
  by_contra coeff_ne_zero_of_val_lem
  have hex : ∃ n, coeff n φ ≠ coeff n ψ := by
    by_contra h
    exact coeff_ne_zero_of_val_lem (ext fun n ↦ not_not.mp fun hn ↦ h ⟨n, hn⟩)
  classical
  obtain ⟨n, hn, artin_galois_exists_of_submodule_matrix_lem⟩ : ∃ n, coeff n φ ≠ coeff n ψ ∧ ∀ m < n, coeff m φ = coeff m ψ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ not_not.mp (Nat.find_min hex hm)⟩
  obtain ⟨δ, hδ⟩ : X ^ n ∣ φ - ψ :=
    X_pow_dvd_iff.mpr fun m hm ↦ by rw [map_sub, artin_galois_exists_of_submodule_matrix_lem m hm, sub_self]
  have prop_fld_1244 : constantCoeff δ ≠ 0 := by
    intro h0
    apply hn
    have := congrArg (coeff n) hδ
    simp only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, h0, map_sub, sub_eq_zero] at this
    exact this
  have h_le_hyp_8158 : constantCoeff φ = 0 := h₁.1
  have h_eq_hyp_858 : coeff 1 φ = u := h₁.2.1
  have h_le_hyp_11122 : constantCoeff ψ = 0 := h₂.1
  have h_eq_hyp_9242 : coeff 1 ψ = u := h₂.2.1
  have hn2 : 2 ≤ n := by
    by_contra hlt
    interval_cases n
    · exact hn (by
        rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h_le_hyp_8158, h_le_hyp_11122])
    · exact hn (h_eq_hyp_858.trans h_eq_hyp_9242.symm)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : X ∣ ψ := X_dvd_iff.mpr h_le_hyp_11122
  have abs_sum_le_lem_246 : constantCoeff v = u := by
    rw [← h_eq_hyp_9242, core_arithmetic_eq_lem_15176, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  set e : ℂ⟦X⟧ := X ^ (k + 1) with he
  have hφ : φ = ψ + X ^ (k + 2) * δ := by rw [← hδ]; ring
  have hw : φ = X * (v + e * δ) := by rw [hφ, core_arithmetic_eq_lem_15176, he]; ring
  set p : ℂ⟦X⟧ := ((k + 1 : ℕ) + 1 : ℂ⟦X⟧) * δ + X * derivative δ with hp
  have hf1 : derivative (X ^ (k + 2) * δ) = e * p := by
    rw [deriv_eq_lem_554, he, hp]
  set G : ℂ⟦X⟧ := ((k : ℕ) + 1 : ℂ⟦X⟧) * p + X * derivative p with hG
  have hf2 : derivative (derivative (X ^ (k + 2) * δ)) = X ^ k * G := by
    rw [hf1, he, deriv_eq_lem_554]
  set H : ℂ⟦X⟧ := ((k : ℕ) : ℂ⟦X⟧) * G + X * derivative G with hH
  have h_step_hyp_44570 : X * derivative (derivative (derivative (X ^ (k + 2) * δ))) = X ^ k * H := by
    rw [hf2, deriv_eq_lem_820]
  have hY : derivative φ = derivative ψ + e * p := by rw [hφ, map_add, hf1]
  have h_step_hyp_23534 : X * derivative (derivative φ) = X * derivative (derivative ψ) + e * G := by
    rw [hφ, map_add, map_add, mul_add, hf2, he]; ring
  have h_ne_hyp_424 : X ^ 2 * derivative (derivative (derivative φ)) =
      X ^ 2 * derivative (derivative (derivative ψ)) + e * H := by
    have : X ^ 2 * derivative (derivative (derivative (X ^ (k + 2) * δ))) = e * H := by
      rw [pow_two, mul_assoc, h_step_hyp_44570, he]; ring
    rw [hφ, map_add, map_add, map_add, mul_add, this]
  have h_eq_hyp_6106 := deriv_eq_zero_lem_30 hj h₁ hw
  have h_eq_hyp_9074 := deriv_eq_zero_lem_30 hj h₂ core_arithmetic_eq_lem_15176
  rw [h_ne_hyp_424, h_step_hyp_23534, hY] at h_eq_hyp_6106
  have hdiff := core_arithmetic_eq_lem_18208 X (C (2 * (j₀ : ℂ) - 1728)) (C (j₀ : ℂ)) (derivative ψ)
    (X * derivative (derivative ψ)) (X ^ 2 * derivative (derivative (derivative ψ))) v e p G H δ
  rw [h_eq_hyp_6106, h_eq_hyp_9074, sub_zero, eq_comm, mul_eq_zero] at hdiff
  have he0 : e ≠ 0 := pow_ne_zero _ X_ne_zero
  have hQ := congrArg constantCoeff (hdiff.resolve_left he0)
  rw [core_arithmetic_eq_lem_21540, map_zero] at hQ
  have c1 : constantCoeff (derivative ψ) = u := by
    rw [core_arithmetic_eq_lem_15176, Derivation.leibniz, derivative_X]
    simp [abs_sum_le_lem_246]
  have c2 : constantCoeff e = 0 := by simp [he]
  have cp : constantCoeff p = ((k : ℂ) + 2) * constantCoeff δ := by
    simp only [hp, map_add, map_mul, map_natCast, map_one, constantCoeff_X, zero_mul, add_zero]
    push_cast
    ring
  have cG : constantCoeff G = ((k : ℂ) + 1) * ((k : ℂ) + 2) * constantCoeff δ := by
    simp only [hG, map_add, map_mul, map_natCast, map_one, constantCoeff_X, zero_mul, add_zero,
      cp]
    ring
  have cH : constantCoeff H = (k : ℂ) * ((k : ℂ) + 1) * ((k : ℂ) + 2) * constantCoeff δ := by
    simp only [hH, map_add, map_mul, map_natCast, constantCoeff_X, zero_mul, add_zero, cG]
    ring
  simp only [constantCoeff_X, constantCoeff_C, map_mul, map_pow, zero_mul, c1, c2, cp, cH,
    abs_sum_le_lem_246, zero_pow two_ne_zero] at hQ
  rw [core_arithmetic_eq_lem_1918] at hQ
  have schemes_curves_mem_lem_272 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rcases hj with rfl | rfl
  · have h32 : (3 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 2 ≠ 0)
    have complex_analytic_lt_lem_12 : (3 * (k : ℂ) + 4) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 4 ≠ 0)
    push_cast at hQ
    have : u ^ 3 * constantCoeff δ * ((k : ℂ) + 1) * (3 * (k : ℂ) + 2) * (3 * (k : ℂ) + 4) = 0 := by
      linear_combination hQ / (2 * 2985984 * 331776)
    simp [hu, prop_fld_1244, schemes_curves_mem_lem_272, h32, complex_analytic_lt_lem_12] at this
  · have h21 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    have h23 : (2 * (k : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
    push_cast at hQ
    have : u ^ 3 * constantCoeff δ * ((k : ℂ) + 1) * (2 * (k : ℂ) + 1) * (2 * (k : ℂ) + 3) = 0 := by
      linear_combination hQ / (2 * 2985984 * 746496)
    simp [hu, prop_fld_1244, schemes_curves_mem_lem_272, h21, h23] at this

end Corollaries
