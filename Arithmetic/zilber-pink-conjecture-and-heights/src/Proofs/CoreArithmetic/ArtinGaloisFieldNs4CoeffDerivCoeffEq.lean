import Mathlib
import Proofs.ArtinGalois.ArtinGaloisFieldNs4FieldArtinGalois104
import Proofs.MatrixLinear.ArtinGaloisFieldNs4FieldMatrixLinearNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.M.ArtinGaloisFieldNs4

open Polynomial

noncomputable section

section Coeff

variable {ackermannBound : Type} [Field ackermannBound]

theorem deriv_coeff_eq_lem_80 (G : (ackermannBound[X])[X]) (i : ℕ) :
    ((X : (ackermannBound[X])[X]) ^ 2 * derivative G).coeff i = ((i : ackermannBound[X]) - 1) * (X * G).coeff i := by
  rcases i with _ | _ | j
  · rw [coeff_X_pow_mul', if_neg (by omega), coeff_X_mul_zero]; simp
  · rw [coeff_X_pow_mul', if_neg (by omega)]; simp
  · rw [coeff_X_pow_mul', if_pos (by omega), coeff_X_mul, coeff_derivative]
    push_cast; ring_nf

theorem deriv_coeff_eq_lem_36 (G : (ackermannBound[X])[X]) (i : ℕ) :
    (derivDef_14 G).coeff i = 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (G.coeff (i + 1) * ((i : ackermannBound[X]) + 1)) - ((i : ackermannBound[X]) - 1) * (X * G).coeff i := by
  rw [derivDef_14, coeff_sub, coeff_C_mul, deriv_coeff_nat_deg_eq_lem_12, add_mul, coeff_add, coeff_C_mul, coeff_derivative,
    deriv_coeff_eq_lem_80]
  ring

theorem coeff_eq_lem_216 (G : (ackermannBound[X])[X]) (b c : ackermannBound[X]) (i : ℕ) :
    ((C b - C c * X) * G).coeff i = b * G.coeff i - c * (X * G).coeff i := by
  rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]

end Coeff

section PolynomialRingsNs1928

variable {ackermannBound K : Type} [Field ackermannBound] [Field K] [Algebra ackermannBound K]

theorem nat_deg_eq_lem_162 (l r : K) (G : (ackermannBound[X])[X]) (hG : G ≠ 0) (matrix_linear_eq_of_mvpoly_poly_lem_12 : ev l r G = 0)
    (hm1 : 1 ≤ G.natDegree)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ H : (ackermannBound[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0)
    (hprim : ∀ c : ackermannBound[X], C c ∣ G → IsUnit c) (hL : ev l r (derivDef_14 G) = 0) :
    ∃ b : ackermannBound[X], derivDef_14 G = (C b - C (G.natDegree : ackermannBound[X]) * X) * G := by
  set m := G.natDegree with hm
  set g := G.leadingCoeff with hg
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.mpr hG
  set H := derivDef_14 G + C (m : ackermannBound[X]) * X * G with hH
  have h_ne_zero_hyp_124 : ∀ i, m < i → H.coeff i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hH, coeff_add, deriv_coeff_eq_lem_36, show C (m : ackermannBound[X]) * X * G = C (m : ackermannBound[X]) * (X * G) by ring,
      coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 by omega),
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 + 1 by omega)]
    by_cases hj : j = m
    · subst hj; simp only [derivative_zero, mul_zero, zero_mul, sub_zero]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (show m < j by omega)]; simp
  have h_step_hyp_52890 : H.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr h_ne_zero_hyp_124
  have h_ne_zero_hyp_1658 : ev l r H = 0 := by
    rw [hH, matrix_linear_eq_lem_3936, matrix_linear_prop_lem_644, matrix_linear_prop_lem_644, hL, matrix_linear_eq_of_mvpoly_poly_lem_12]; simp
  set H' := C g * H - C (H.coeff m) * G with h_lt_hyp_1960
  have h_step_hyp_16582 : ev l r H' = 0 := by
    rw [h_lt_hyp_1960, core_arithmetic_eq_lem_15990, matrix_linear_prop_lem_644, matrix_linear_prop_lem_644, h_ne_zero_hyp_1658, matrix_linear_eq_of_mvpoly_poly_lem_12]; simp
  have h_coeff_lt_hyp : ∀ i, m - 1 < i → H'.coeff i = 0 := by
    intro i hi
    rw [h_lt_hyp_1960, coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases core_arithmetic_eq_of_has_deriv_lem : i = m
    · subst core_arithmetic_eq_of_has_deriv_lem
      have : G.coeff m = g := by rw [hg, hm]; rfl
      rw [this]; ring
    · rw [h_ne_zero_hyp_124 i (by omega), coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega)]; ring
  have prop_fld_520 : H' = 0 := artin_galois_exists_of_submodule_matrix_lem H' h_step_hyp_16582 (by
    have := natDegree_le_iff_coeff_eq_zero.mpr h_coeff_lt_hyp
    omega)
  have log_height_le_lem_26 : C g ∣ C (H.coeff m) * G := ⟨H, by rw [h_lt_hyp_1960, sub_eq_zero] at prop_fld_520; rw [prop_fld_520]⟩
  obtain ⟨b, hb⟩ := matrix_linear_dvd_of_ideal_prime_lem G hprim g hg0 (H.coeff m) log_height_le_lem_26
  refine ⟨b, ?_⟩
  have h1 : C g * H = C g * (C b * G) := by
    rw [h_lt_hyp_1960, sub_eq_zero] at prop_fld_520; rw [prop_fld_520, hb, C_mul, mul_assoc]
  have h2 : H = C b * G := mul_left_cancel₀ (by simpa using hg0) h1
  rw [hH] at h2
  linear_combination h2

end PolynomialRingsNs1928

section Pure

variable {ackermannBound : Type} [Field ackermannBound]

theorem coreArithmeticDef_42 (p : ackermannBound[X]) (n : ℕ) : (2 * X * (X - 1) * derivative p).coeff (n + 1) =
    2 * ((n : ackermannBound) * p.coeff n - ((n : ackermannBound) + 1) * p.coeff (n + 1)) := by
  have e : (2 * X * (X - 1) * derivative p : ackermannBound[X]) =
      C 2 * (X ^ 2 * derivative p) - C 2 * (X * derivative p) := by simp only [map_ofNat]; ring
  rw [e, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_derivative]
  rcases n with _ | n
  · simp [coeff_derivative]
  · rw [if_pos (by omega), coeff_derivative]
    simp only [show n + 1 + 1 - 2 = n by omega]
    push_cast; ring

theorem deriv_coeff_eq_zero_lem_2 (p : ackermannBound[X]) : (2 * X * (X - 1) * derivative p).coeff 0 = 0 := by
  simp [mul_coeff_zero]

theorem IsCoreArithmeticLePred4 (q : ackermannBound[X]) (n : ℕ) : ((X ^ 2 - X) * q).coeff (n + 1) = (X * q).coeff n - q.coeff n := by
  rw [sub_mul, coeff_sub, pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]

theorem deriv_coeff_nat_deg_eq_zero_lem (q : ackermannBound[X]) : ((X ^ 2 - X) * q).coeff 0 = 0 := by
  simp [mul_coeff_zero]

variable (G : (ackermannBound[X])[X]) (b : ackermannBound[X])

theorem deriv_coeff_nat_deg_eq_lem_10 (h_ne_zero_hyp_1758 : derivDef_14 G = (C b - C (G.natDegree : ackermannBound[X]) * X) * G) (i : ℕ) :
    2 * X * (X - 1) * derivative (G.coeff i) - (X ^ 2 - X) * (C ((i : ackermannBound) + 1) * G.coeff (i + 1))
      - C ((i : ackermannBound) - 1) * (X * G).coeff i
      = b * G.coeff i - C (G.natDegree : ackermannBound) * (X * G).coeff i := by
  have h := congrArg (fun p => p.coeff i) h_ne_zero_hyp_1758
  simp only [deriv_coeff_eq_lem_36, coeff_eq_lem_216] at h
  simp only [map_add, map_sub, map_natCast, map_one]
  linear_combination h

theorem core_arithmetic_eq_zero_of_nat_deg_lem_2 (hprim : ∀ c : ackermannBound[X], C c ∣ G → IsUnit c)
    (h_ne_zero_hyp_1758 : derivDef_14 G = (C b - C (G.natDegree : ackermannBound[X]) * X) * G) (c : ackermannBound) (hc : c * (c - 1) = 0) :
    b.eval c = 0 := by
  have hex : ∃ i, (G.coeff i).eval c ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    simp only [not_exists, not_not] at core_arithmetic_eq_lem_7230
    have : C (X - C c) ∣ G := (C_dvd_iff_dvd_coeff _ _).mpr (fun i => dvd_iff_isRoot.mpr (core_arithmetic_eq_lem_7230 i))
    exact not_isUnit_X_sub_C c (hprim _ this)
  classical
  obtain ⟨j, hj, h_step_hyp_13330⟩ : ∃ j, (G.coeff j).eval c ≠ 0 ∧ ∀ i < j, (G.coeff i).eval c = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  have hxg : ((X * G).coeff j).eval c = 0 := by
    rcases j with _ | j'
    · simp
    · rw [coeff_X_mul]; exact h_step_hyp_13330 j' (by omega)
  have h := congrArg (eval c) (deriv_coeff_nat_deg_eq_lem_10 G b h_ne_zero_hyp_1758 j)
  simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat, eval_C, eval_one, hxg] at h
  have h3 : b.eval c * (G.coeff j).eval c = 0 := by
    linear_combination (-1 : ackermannBound) * h + (2 * eval c (derivative (G.coeff j))
      - (((j : ackermannBound) + 1) * eval c (G.coeff (j + 1)))) * hc
  exact (mul_eq_zero.mp h3).resolve_right hj

end Pure

section h_step_hyp_51062

variable {ackermannBound : Type} [Field ackermannBound] (G : (ackermannBound[X])[X])

theorem matrix_linear_exists_lem_8 (hG : G ≠ 0) : ∃ k i₀ : ℕ, (∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) ∧
    G.coeff i₀ ≠ 0 ∧ (G.coeff i₀).natDegree + i₀ = k := by
  obtain ⟨i₀, hi₀, core_arithmetic_exists_lem_758⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    (fun i => (G.coeff i).natDegree + i)
  refine ⟨_, i₀, fun i hi => ?_, mem_support_iff.mp hi₀, core_arithmetic_exists_lem_758.symm⟩
  exact Finset.le_sup (f := fun i => (G.coeff i).natDegree + i) (mem_support_iff.mpr hi)

theorem coeff_eq_zero_of_nat_deg_lem_4 (k : ℕ) (hk : ∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) (i n : ℕ)
    (h : k + 1 < n + i) : ((X * G).coeff i).coeff n = 0 := by
  rcases i with _ | j
  · simp
  · rw [coeff_X_mul]
    by_cases hj : G.coeff j = 0
    · simp [hj]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk j hj; omega)

theorem mvpoly_poly_eq_lem_1076 (b : ackermannBound[X]) (h_ne_zero_hyp_1758 : derivDef_14 G = (C b - C (G.natDegree : ackermannBound[X]) * X) * G) (hG : G ≠ 0)
    (polynomial_rings_eq_lem_496 : b.eval 0 = 0) (hb1 : b.eval 1 = 0) : b = 0 := by
  by_contra hb
  have hb2 : 2 ≤ b.natDegree := by
    by_contra h
    have e := eq_X_add_C_of_natDegree_le_one (show b.natDegree ≤ 1 by omega)
    rw [e] at polynomial_rings_eq_lem_496 hb1 hb
    simp at polynomial_rings_eq_lem_496 hb1
    rw [polynomial_rings_eq_lem_496, add_zero] at hb1
    apply hb; rw [polynomial_rings_eq_lem_496, hb1]; simp
  obtain ⟨k, i₀, hk, hgi, core_arithmetic_exists_lem_758⟩ := matrix_linear_exists_lem_8 G hG
  set d := (G.coeff i₀).natDegree with hd
  have h := congrArg (fun p => p.coeff (b.natDegree + d)) (deriv_coeff_nat_deg_eq_lem_10 G b h_ne_zero_hyp_1758 i₀)
  simp only [coeff_sub, coeff_C_mul] at h
  have t1 : (2 * X * (X - 1) * derivative (G.coeff i₀)).coeff (b.natDegree + d) = 0 := by
    by_cases core_arithmetic_exists_lem_828 : d = 0
    · rw [eq_C_of_natDegree_eq_zero core_arithmetic_exists_lem_828]; simp
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (2 * X * (X - 1) : ackermannBound[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_derivative_le (G.coeff i₀)
      have matrix_linear_eq_lem_9940 := natDegree_mul_le (p := (2 * X * (X - 1) : ackermannBound[X])) (q := derivative (G.coeff i₀))
      omega
  have t2 : ((X ^ 2 - X) * (C ((i₀ : ackermannBound) + 1) * G.coeff (i₀ + 1))).coeff (b.natDegree + d) = 0 := by
    by_cases hz : G.coeff (i₀ + 1) = 0
    · simp [hz]
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (X ^ 2 - X : ackermannBound[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_C_mul_le ((i₀ : ackermannBound) + 1) (G.coeff (i₀ + 1))
      have matrix_linear_eq_lem_9940 := natDegree_mul_le (p := (X ^ 2 - X : ackermannBound[X])) (q := C ((i₀ : ackermannBound) + 1) * G.coeff (i₀ + 1))
      have matrix_linear_eq_lem_662 := hk (i₀ + 1) hz
      omega
  have matrix_linear_le_lem_2088 := coeff_eq_zero_of_nat_deg_lem_4 G k hk i₀ (b.natDegree + d) (by omega)
  have matrix_linear_lt_lem_352 : (b * G.coeff i₀).coeff (b.natDegree + d) = b.leadingCoeff * (G.coeff i₀).leadingCoeff := by
    rw [hd]; exact coeff_mul_degree_add_degree _ _
  rw [t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352] at h
  simp at h
  rcases h with h | h
  · exact hb h
  · exact hgi h

end h_step_hyp_51062

section Top

variable {ackermannBound : Type} [Field ackermannBound] [CharZero ackermannBound] (G : (ackermannBound[X])[X])

theorem core_arithmetic_not_of_nat_deg_lem (h_ne_zero_hyp_1758 : derivDef_14 G = (C 0 - C (G.natDegree : ackermannBound[X]) * X) * G) (hG : G ≠ 0)
    (hm1 : 1 ≤ G.natDegree) : False := by
  obtain ⟨k, i₀, hk, hgi, core_arithmetic_exists_lem_758⟩ := matrix_linear_exists_lem_8 G hG
  set m := G.natDegree with hm
  have PolynomialRingsNs1186 : ∀ i n, k < n + i → (G.coeff i).coeff n = 0 := by
    intro i n h
    by_cases hi : G.coeff i = 0
    · simp [hi]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk i hi; omega)
  have artin_galois_eq_lem_782 : m ≤ k := by
    have hgm : G.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr hG
    have := hk m hgm; omega
  have PolynomialRingsNs1206 : ∀ i, 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (C ((i : ackermannBound) + 1) * G.coeff (i + 1))
      - C ((i : ackermannBound) - 1) * (X * G).coeff i + C (m : ackermannBound) * (X * G).coeff i = 0 := by
    intro i; linear_combination deriv_coeff_nat_deg_eq_lem_10 G 0 h_ne_zero_hyp_1758 i
  set a : ℕ → ackermannBound := fun i => (G.coeff i).coeff (k - i) with ha
  have h_eq_hyp_6070 : ∀ j, k < j → a j = 0 := fun j hj => PolynomialRingsNs1186 j (k - j) (by omega)
  have hXC : ∀ (c : ackermannBound) (p : ackermannBound[X]) (n : ℕ), (X * (C c * p)).coeff n = c * (X * p).coeff n := by
    intro c p n; rw [show X * (C c * p) = C c * (X * p) by ring, coeff_C_mul]
  have h_step_hyp_5936 : ∀ i, (X * G.coeff i).coeff (k + 1 - i) = a i := by
    intro i
    by_cases hi : k + 1 - i = 0
    · rw [hi, coeff_X_mul_zero]; exact (h_eq_hyp_6070 i (by omega)).symm
    · obtain ⟨n, hn⟩ : ∃ n, k + 1 - i = n + 1 := ⟨k - i, by omega⟩
      rw [hn, coeff_X_mul]; simp only [ha]; congr 1; omega
  have MatrixLinearNs1918 : 2 * (k : ackermannBound) * a 0 - a 1 = 0 := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (k + 1)) (PolynomialRingsNs1206 0)
    simp only [coeff_add, coeff_sub, coeff_zero, coreArithmeticDef_42, IsCoreArithmeticLePred4, coeff_C_mul, coeff_X_mul_zero, hXC] at h
    have e1 := h_step_hyp_5936 1
    rw [PolynomialRingsNs1186 0 (k + 1) (by omega), PolynomialRingsNs1186 (0 + 1) k (by omega), show k + 1 - 1 = k by omega] at *
    simp only [ha, Nat.sub_zero] at e1 ⊢
    rw [e1] at h
    linear_combination h
  have PolynomialRingsNs1156 : ∀ j, 2 * ((k : ackermannBound) - j - 1) * a (j + 1) - ((j : ackermannBound) + 2) * a (j + 2)
      + ((m : ackermannBound) - j) * a j = 0 := by
    intro j
    by_cases hjk : k < j
    · rw [h_eq_hyp_6070 j hjk, h_eq_hyp_6070 (j + 1) (by omega), h_eq_hyp_6070 (j + 2) (by omega)]; ring
    by_cases h_lt_hyp_428 : j = k
    · subst h_lt_hyp_428
      have h := congrArg (fun p => p.coeff 0) (PolynomialRingsNs1206 (j + 1))
      simp only [coeff_add, coeff_sub, deriv_coeff_eq_zero_lem_2, deriv_coeff_nat_deg_eq_zero_lem, coeff_C_mul, coeff_X_mul, coeff_zero] at h
      rw [h_eq_hyp_6070 (j + 1) (by omega), h_eq_hyp_6070 (j + 2) (by omega)]
      have e : a j = (G.coeff j).coeff 0 := by simp [ha]
      rw [e]; push_cast at h ⊢; linear_combination h
    obtain ⟨n, hn⟩ : ∃ n, k = n + j + 1 := ⟨k - j - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (n + 1)) (PolynomialRingsNs1206 (j + 1))
    simp only [coeff_add, coeff_sub, coreArithmeticDef_42, IsCoreArithmeticLePred4, coeff_C_mul, hXC, coeff_X_mul, coeff_zero] at h
    have e1 : (X * G.coeff (j + 1 + 1)).coeff n = a (j + 2) := by
      rw [show n = k + 1 - (j + 2) by omega]; exact h_step_hyp_5936 (j + 2)
    have e2 : (G.coeff (j + 1)).coeff n = a (j + 1) := by simp only [ha]; congr 1; omega
    have matrix_linear_eq_lem_9940 : (G.coeff (j + 1)).coeff (n + 1) = 0 := PolynomialRingsNs1186 _ _ (by omega)
    have matrix_linear_eq_lem_662 : (G.coeff (j + 1 + 1)).coeff n = 0 := PolynomialRingsNs1186 _ _ (by omega)
    have matrix_linear_eq_lem_8308 : (G.coeff j).coeff (n + 1) = a j := by simp only [ha]; congr 1; omega
    rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308] at h
    have hn' : (n : ackermannBound) = (k : ackermannBound) - j - 1 := by rw [hn]; push_cast; ring
    rw [hn'] at h; push_cast at h ⊢; linear_combination h
  set A : ackermannBound[X] := ∑ i ∈ Finset.range (k + 2), monomial i (a i) with h_step_hyp_60346
  have h_step_hyp_34548 : ∀ j, A.coeff j = a j := by
    intro j
    simp only [h_step_hyp_60346, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; simp only [Finset.mem_range, not_lt] at hj; simp [h_eq_hyp_6070 j (by omega)]
  have hA : (X + C 1) ^ 2 * derivative A = (C (2 * (k : ackermannBound)) + C (m : ackermannBound) * X) * A := by
    have e : (X + C (1 : ackermannBound)) ^ 2 * derivative A =
        X ^ 2 * derivative A + C 2 * (X * derivative A) + derivative A := by
      simp only [map_one, map_ofNat]; ring
    rw [e]
    ext j
    simp only [coeff_add, coeff_C_mul, add_mul, mul_assoc]
    rcases j with _ | _ | t
    · simp [coeff_derivative, h_step_hyp_34548]
      linear_combination -MatrixLinearNs1918
    · simp [coeff_X_pow_mul', coeff_derivative, h_step_hyp_34548, coeff_X_mul]
      linear_combination -(PolynomialRingsNs1156 0)
    · rw [coeff_X_pow_mul', if_pos (by omega)]
      simp [coeff_derivative, h_step_hyp_34548, coeff_X_mul]
      have := PolynomialRingsNs1156 (t + 1)
      push_cast at this ⊢
      linear_combination -this
  have h_ne_zero_hyp_1368 : A ≠ 0 := by
    intro h0
    have := h_step_hyp_34548 i₀
    rw [h0, coeff_zero] at this
    have e : a i₀ = (G.coeff i₀).leadingCoeff := by
      simp only [ha, leadingCoeff]; congr 1; omega
    exact leadingCoeff_ne_zero.mpr hgi (e ▸ this.symm)
  refine artin_galois_not_of_deriv_lem A h_ne_zero_hyp_1368 (2 * (k : ackermannBound)) (m : ackermannBound) hA ?_
  have e : (2 * (k : ackermannBound) - m) = ((2 * k - m : ℕ) : ackermannBound) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]; exact_mod_cast (show 2 * k - m ≠ 0 by omega)

end Top

section Main

theorem core_arithmetic_eq_lem_7372 : IsMatrixLinearNeZeroPred28 := by
  intro ackermannBound K _ _ _ _ s mvpoly_poly_det_exists_lem_2 l hS r h_ne_zero_hyp_1614
  obtain ⟨-, hfin, hdl, -, -⟩ := hS
  have hl := artin_galois_prop_lem_104 mvpoly_poly_det_exists_lem_2 l hdl
  have hinj : Function.Injective (aeval l : ackermannBound[X] →ₐ[ackermannBound] K) := transcendental_iff_injective.mp hl
  obtain ⟨MatrixLinearNs1222, h_ne_zero_hyp_1506, h_step_hyp_13654⟩ := mvpoly_poly_tot_deg_ne_zero_lem_24 l r hl (artin_galois_prop_lem_652 s l hfin hl r)
  classical
  have hex : ∃ m, ∃ G : (ackermannBound[X])[X], G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = m :=
    ⟨_, MatrixLinearNs1222, h_ne_zero_hyp_1506, h_step_hyp_13654, rfl⟩
  have h_exists_hyp_24 : ∃ d, ∃ G : (ackermannBound[X])[X], (G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = Nat.find hex) ∧
      G.leadingCoeff.natDegree = d := by
    obtain ⟨G, hG⟩ := Nat.find_spec hex; exact ⟨_, G, hG, rfl⟩
  obtain ⟨G, ⟨hG, matrix_linear_eq_of_mvpoly_poly_lem_12, hm⟩, hd⟩ := Nat.find_spec h_exists_hyp_24
  have artin_galois_exists_of_submodule_matrix_lem : ∀ H : (ackermannBound[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0 := by
    intro H hH hlt
    by_contra h_ne_zero_hyp_280
    rw [hm] at hlt
    exact Nat.find_min hex hlt ⟨H, h_ne_zero_hyp_280, hH, rfl⟩
  have hprim : ∀ c : ackermannBound[X], C c ∣ G → IsUnit c := by
    rintro c ⟨CoreArithmeticNs3954, val_fld_2938⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at val_fld_2938; exact hG val_fld_2938
    have h_le_hyp_13034 : CoreArithmeticNs3954 ≠ 0 := by rintro rfl; simp at val_fld_2938; exact hG val_fld_2938
    have h_eventually_hyp_10 : ev l r CoreArithmeticNs3954 = 0 := by
      rw [val_fld_2938, matrix_linear_prop_lem_644, matrix_linear_eq_lem_2896] at matrix_linear_eq_of_mvpoly_poly_lem_12
      exact (mul_eq_zero.mp matrix_linear_eq_of_mvpoly_poly_lem_12).resolve_left (fun h => hc0 (hinj (by rw [h, map_zero])))
    have h_nat_deg_hyp_56 : CoreArithmeticNs3954.natDegree = Nat.find hex := by rw [← hm, val_fld_2938, natDegree_C_mul hc0]
    have hlc : G.leadingCoeff.natDegree = c.natDegree + CoreArithmeticNs3954.leadingCoeff.natDegree := by
      rw [val_fld_2938, leadingCoeff_mul, leadingCoeff_C, natDegree_mul hc0 (leadingCoeff_ne_zero.mpr h_le_hyp_13034)]
    have h1 := Nat.find_min' h_exists_hyp_24 ⟨CoreArithmeticNs3954, ⟨h_le_hyp_13034, h_eventually_hyp_10, h_nat_deg_hyp_56⟩, rfl⟩
    have hc : c.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hc
    obtain ⟨c0, rfl⟩ := hc
    have : c0 ≠ 0 := by rintro rfl; exact hc0 (by simp)
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr this)
  have hm1 : 1 ≤ G.natDegree := by
    by_contra h0
    have h_step_hyp_49946 : G.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h_step_hyp_49946, matrix_linear_eq_lem_2896] at matrix_linear_eq_of_mvpoly_poly_lem_12
    have : G.coeff 0 = 0 := hinj (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, map_zero])
    exact hG (by rw [eq_C_of_natDegree_eq_zero h_step_hyp_49946, this, map_zero])
  have hL := artin_galois_eq_zero_lem_198 mvpoly_poly_det_exists_lem_2 l r hdl h_ne_zero_hyp_1614 G matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨b, hb⟩ := nat_deg_eq_lem_162 l r G hG matrix_linear_eq_of_mvpoly_poly_lem_12 hm1 artin_galois_exists_of_submodule_matrix_lem hprim hL
  have polynomial_rings_eq_lem_496 := core_arithmetic_eq_zero_of_nat_deg_lem_2 G b hprim hb 0 (by ring)
  have hb1 := core_arithmetic_eq_zero_of_nat_deg_lem_2 G b hprim hb 1 (by ring)
  have hbz := mvpoly_poly_eq_lem_1076 G b hb hG polynomial_rings_eq_lem_496 hb1
  rw [hbz] at hb
  exact core_arithmetic_not_of_nat_deg_lem G hb hG hm1

theorem core_arithmetic_eq_lem_23070 (hM2 : CoreArithmeticNs180) : LinearRecurrenceNs110 := matrix_linear_eq_lem_4612 hM2 core_arithmetic_eq_lem_7372

end Main

end

end AbelianHeightsNs446.M.ArtinGaloisFieldNs4
