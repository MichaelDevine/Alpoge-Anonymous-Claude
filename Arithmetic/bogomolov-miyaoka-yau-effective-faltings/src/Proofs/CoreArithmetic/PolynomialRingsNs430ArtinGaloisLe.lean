module
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs430
open scoped WithZero

variable {E K : Type} [Field E] [Field K] [Algebra E K]

private theorem artin_galois_le_lem_166 {a : ℤᵐ⁰} (ha : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le'
  rw [← WithZero.exp_log h0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  exact WithZero.exp_le_exp.mpr (by omega)

private theorem core_arithmetic_le_lem_5210 {a : ℤᵐ⁰} (h0 : a ≠ 0) (h : a ≤ 1) : ∃ n : ℕ, a = WithZero.exp (-(n : ℤ)) := by
  have : WithZero.log a ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  refine ⟨(-WithZero.log a).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log h0]

private theorem core_arithmetic_ne_zero_lem_210 {a : ℤᵐ⁰} (h : 1 < a) : ∃ n : ℕ, 0 < n ∧ a = WithZero.exp (n : ℤ) := by
  have h0 : a ≠ 0 := (lt_trans zero_lt_one h).ne'
  have : 0 < WithZero.log a := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  exact ⟨(WithZero.log a).toNat, by omega, by rw [Int.toNat_of_nonneg this.le, WithZero.exp_log h0]⟩

private theorem artin_galois_eq_lem_7778 {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  refine le_antisymm hb (not_lt.mp fun hlt => ?_)
  have : a * b < 1 := lt_of_le_of_lt (mul_le_of_le_one_left' ha) hlt
  exact (ne_of_lt this) h

private theorem val_eq_of_prime_spectrum_lem_48 (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {e : E}
    (he : e ≠ 0) : v (algebraMap E K e) = 1 := by
  refine le_antisymm (hE e) ?_
  have h := hE e⁻¹
  rw [map_inv₀, map_inv₀] at h
  exact (inv_le_one₀ (v.pos_iff.mpr ((map_ne_zero _).mpr he))).mp h

private theorem val_le_of_mvpoly_poly_lem_2 (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {x : K}
    (hx : v x ≤ 1) (p : Polynomial E) : v (Polynomial.aeval x p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (hE a) (pow_le_one' hx n)

private theorem polynomial_rings_eq_lem_98 (δ : Derivation E K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    δ (x * y) / (x * y) = δ x / x + δ y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem witt_subspace_eq_lem_22 (δ : Derivation E K K) {π : K} (hπ : π ≠ 0) (n : ℕ) :
    δ (π ^ n) / π ^ n = n * (δ π / π) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, polynomial_rings_eq_lem_98 δ (pow_ne_zero _ hπ) hπ, ih]
    push_cast
    ring

theorem core_arithmetic_ne_zero_of_poly_lem_6 [CharZero E] (v : Valuation K ℤᵐ⁰)
    {π : K} (hπ : v π = WithZero.exp (-1 : ℤ)) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1)
    (hres : ∀ x, v x ≤ 1 → ∃ f : Polynomial E, f ≠ 0 ∧ v (Polynomial.aeval x f) < 1) {D : Derivation E K K}
    {c : K} (hD : D ≠ 0) (hc : c ≠ 0) (h_step_hyp_3686 : ∀ x, v x ≤ 1 → v (c * D x) ≤ 1) :
    ∃ δ : Derivation E K K, (∀ x, v x ≤ 1 → v (δ x) ≤ 1) ∧ (∀ x, v x ≤ 1 → x ≠ 0 → v (δ x / x) ≤ 1) ∧
      ∀ s, 1 < v s → 1 < v (δ s) := by
  classical
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_step_hyp_33902 : v π ≤ 1 := by rw [hπ]; exact WithZero.exp_le_one_iff.mpr (by norm_num)
  have h_lt_hyp_1410 : v π < 1 := by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  obtain ⟨y, hy⟩ : ∃ y, D y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hD (Derivation.ext h)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (map_zero D)
  obtain ⟨x₁, hx₁, h_step_hyp_2286⟩ : ∃ x, v x ≤ 1 ∧ D x ≠ 0 := by
    by_cases hy1 : v y ≤ 1
    · exact ⟨y, hy1, hy⟩
    · refine ⟨y⁻¹, ?_, ?_⟩
      · rw [map_inv₀]
        exact (inv_le_one₀ (v.pos_iff.mpr hy0)).mpr (le_of_lt (not_le.mp hy1))
      · rw [Derivation.leibniz_inv, smul_eq_mul]
        simp [hy0, hy]
  have hc0 : v c ≠ 0 := (map_ne_zero v).mpr hc
  obtain ⟨J, ⟨x₀, hx₀, h_step_hyp_23428, hJ₀⟩, matrix_eq_zero_lem_168⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ x, v x ≤ 1 ∧ D x ≠ 0 ∧ WithZero.log (v (D x)) = n)
    ⟨-WithZero.log (v c), by
      rintro _ ⟨x, hx, h_coeff_ne_zero_hyp_14, rfl⟩
      have h := h_step_hyp_3686 x hx
      rw [map_mul, ← WithZero.exp_log hc0, ← WithZero.exp_log ((map_ne_zero v).mpr h_coeff_ne_zero_hyp_14), ← WithZero.exp_add,
        WithZero.exp_le_one_iff] at h
      omega⟩
    ⟨_, x₁, hx₁, h_step_hyp_2286, rfl⟩
  have h_step_hyp_27838 : v (π ^ J) = WithZero.exp (-J) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    simp
  set pa : Derivation E K K := (π ^ J) • D with h_step_hyp_47226
  have hpa : ∀ x, pa x = π ^ J * D x := fun x => rfl
  have hP1 : ∀ x, v x ≤ 1 → v (pa x) ≤ 1 := by
    intro x hx
    rw [hpa, map_mul]
    by_cases h_coeff_ne_zero_hyp_14 : D x = 0
    · rw [h_coeff_ne_zero_hyp_14, map_zero, mul_zero]
      exact zero_le'
    rw [h_step_hyp_27838, ← WithZero.exp_log ((map_ne_zero v).mpr h_coeff_ne_zero_hyp_14), ← WithZero.exp_add, WithZero.exp_le_one_iff]
    have := matrix_eq_zero_lem_168 _ ⟨x, hx, h_coeff_ne_zero_hyp_14, rfl⟩
    omega
  have hP2 : v (pa x₀) = 1 := by
    rw [hpa, map_mul, h_step_hyp_27838, ← WithZero.exp_log ((map_ne_zero v).mpr h_step_hyp_23428), ← WithZero.exp_add, hJ₀]
    simp
  have hex : ∃ d, ∃ f : Polynomial E, f ≠ 0 ∧ f.natDegree = d ∧ v (Polynomial.aeval x₀ f) < 1 := by
    obtain ⟨f, hf, hfv⟩ := hres x₀ hx₀
    exact ⟨_, f, hf, rfl, hfv⟩
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hfd, hfv⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ g : Polynomial E, g ≠ 0 → g.natDegree < f.natDegree → 1 ≤ v (Polynomial.aeval x₀ g) := by
    intro g hg hlt
    rw [hfd] at hlt
    by_contra h
    exact Nat.find_min hex hlt ⟨g, hg, rfl, not_le.mp h⟩
  have IsPolyCoeffNatDegLePred6 : f.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hfv core_arithmetic_eq_zero_lem_46
    rw [Polynomial.aeval_C, val_eq_of_prime_spectrum_lem_48 v hE (fun h' => core_arithmetic_eq_zero_lem_46 (by simp [h']))] at hfv
    exact lt_irrefl _ hfv
  have hf' : Polynomial.derivative f ≠ 0 := fun h => IsPolyCoeffNatDegLePred6 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
  have h_step_hyp_52994 : v (Polynomial.aeval x₀ (Polynomial.derivative f)) = 1 :=
    le_antisymm (val_le_of_mvpoly_poly_lem_2 v hE hx₀ _) (artin_galois_exists_of_submodule_matrix_lem _ hf' (Polynomial.natDegree_derivative_lt IsPolyCoeffNatDegLePred6))
  set z := Polynomial.aeval x₀ f / π with h_step_hyp_18292
  have hz : Polynomial.aeval x₀ f = π * z := by rw [h_step_hyp_18292, mul_div_cancel₀ _ nat_deg_lt_fld_2]
  have witt_subspace_prop_lem_538 : v z ≤ 1 := by
    rw [h_step_hyp_18292, map_div₀, hπ, div_le_one₀ WithZero.exp_pos]
    exact artin_galois_le_lem_166 hfv
  have h_step_hyp_14804 : v (pa (π * z)) = 1 := by
    rw [← hz, Derivation.map_aeval, smul_eq_mul, map_mul, h_step_hyp_52994, hP2, mul_one]
  have h_step_hyp_47216 : v (π * pa z) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hP1 z witt_subspace_prop_lem_538)) h_lt_hyp_1410
  have h_eq_hyp_6070 : v (z * pa π) = 1 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h_step_hyp_14804
    by_contra coeff_ne_zero_of_val_lem
    have hlt : v (z * pa π) < 1 :=
      lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' witt_subspace_prop_lem_538 (hP1 π h_step_hyp_33902)) coeff_ne_zero_of_val_lem
    have := (v.map_add _ _).trans_lt (max_lt h_step_hyp_47216 hlt)
    rw [h_step_hyp_14804] at this
    exact lt_irrefl _ this
  have h_step_hyp_38000 : v (pa π) = 1 := by
    rw [map_mul] at h_eq_hyp_6070
    exact artin_galois_eq_lem_7778 witt_subspace_prop_lem_538 (hP1 π h_step_hyp_33902) h_eq_hyp_6070
  set δ : Derivation E K K := π • pa with h_step_hyp_17576
  have hδ : ∀ x, δ x = π * pa x := fun x => rfl
  have h_step_hyp_9322 : ∀ x, v x ≤ 1 → v (δ x) ≤ WithZero.exp (-1 : ℤ) := by
    intro x hx
    rw [hδ, map_mul, hπ]
    exact mul_le_of_le_one_right' (hP1 x hx)
  have h_exp_le_hyp_80 : WithZero.exp (-1 : ℤ) ≤ 1 := WithZero.exp_le_one_iff.mpr (by norm_num)
  have h_step_hyp_45206 : WithZero.exp (-1 : ℤ) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have h_step_hyp_25770 : v (δ π / π) = 1 := by
    rw [hδ, mul_div_cancel_left₀ _ nat_deg_lt_fld_2, h_step_hyp_38000]
  have h_step_hyp_44248 : ∀ n : ℕ, v (π ^ n) = WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have log_height_abs_le_lem : ∀ n : ℕ, v (n : K) ≤ 1 := fun n => by
    rw [← map_natCast (algebraMap E K)]
    exact hE _
  refine ⟨δ, fun x hx => (h_step_hyp_9322 x hx).trans h_exp_le_hyp_80, fun x hx hx0 => ?_, fun s hs => ?_⟩
  · obtain ⟨n, hn⟩ := core_arithmetic_le_lem_5210 ((map_ne_zero v).mpr hx0) hx
    set w := x / π ^ n with h_step_hyp_2108
    have hw0 : w ≠ 0 := div_ne_zero hx0 (pow_ne_zero _ nat_deg_lt_fld_2)
    have hwv : v w = 1 := by
      rw [h_step_hyp_2108, map_div₀, hn, h_step_hyp_44248, div_self WithZero.exp_ne_zero]
    have hxw : x = π ^ n * w := by rw [h_step_hyp_2108, mul_div_cancel₀ _ (pow_ne_zero _ nat_deg_lt_fld_2)]
    rw [hxw, polynomial_rings_eq_lem_98 δ (pow_ne_zero _ nat_deg_lt_fld_2) hw0, witt_subspace_eq_lem_22 δ nat_deg_lt_fld_2]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, h_step_hyp_25770, mul_one]
      exact log_height_abs_le_lem n
    · rw [map_div₀, hwv, div_one]
      exact (h_step_hyp_9322 w (le_of_eq hwv)).trans h_exp_le_hyp_80
  · obtain ⟨n, core_arithmetic_le_lem_1142, hn⟩ := core_arithmetic_ne_zero_lem_210 hs
    have hs0 : s ≠ 0 := (map_ne_zero v).mp (lt_trans zero_lt_one hs).ne'
    set w := s * π ^ n with h_step_hyp_2108
    have hw0 : w ≠ 0 := mul_ne_zero hs0 (pow_ne_zero _ nat_deg_lt_fld_2)
    have hwv : v w = 1 := by
      rw [h_step_hyp_2108, map_mul, hn, h_step_hyp_44248, ← WithZero.exp_add]
      simp
    have hL : δ s / s = δ w / w - n * (δ π / π) := by
      rw [h_step_hyp_2108, polynomial_rings_eq_lem_98 δ hs0 (pow_ne_zero _ nat_deg_lt_fld_2), witt_subspace_eq_lem_22 δ nat_deg_lt_fld_2]
      ring
    have h_eq_hyp_8556 : v ((n : K) * (δ π / π)) = 1 := by
      rw [map_mul, h_step_hyp_25770, mul_one, ← map_natCast (algebraMap E K)]
      exact val_eq_of_prime_spectrum_lem_48 v hE (Nat.cast_ne_zero.mpr core_arithmetic_le_lem_1142.ne')
    have h_step_hyp_40134 : v (δ w / w) < 1 := by
      rw [map_div₀, hwv, div_one]
      exact lt_of_le_of_lt (h_step_hyp_9322 w (le_of_eq hwv)) h_step_hyp_45206
    have h_le_hyp_1048 : v (δ s / s) = 1 := by
      rw [hL, Valuation.map_sub_eq_of_lt_right _ (h_eq_hyp_8556 ▸ h_step_hyp_40134), h_eq_hyp_8556]
    have : δ s = δ s / s * s := by rw [div_mul_cancel₀ _ hs0]
    rw [this, map_mul, h_le_hyp_1048, one_mul]
    exact hs

end Corollaries.LogCotangent.PolynomialRingsNs430
