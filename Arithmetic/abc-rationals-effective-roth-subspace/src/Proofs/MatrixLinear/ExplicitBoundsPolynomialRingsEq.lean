import Mathlib

noncomputable section
namespace ExplicitBounds
open MvPolynomial

variable {K : Type} [Field K]

theorem polynomial_rings_eq_zero_lem_390 (d : Fin 2 →₀ ℕ) : Finsupp.weight 1 d = d 0 + d 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem polynomial_rings_eq_lem_5478 {d : Fin 2 →₀ ℕ} {k : ℕ} (h0 : d 0 = 0)
    (hk : d 0 + d 1 = k) : d = Finsupp.single 1 k := by
  ext i
  fin_cases i <;> simp_all

theorem polynomial_rings_prop_of_mvpoly_poly_lem_912 {φ : MvPolynomial (Fin 2) K} {m : ℕ} (hφ : φ.IsHomogeneous m)
    (c : K) :
    (C c * φ).IsHomogeneous m :=
  hφ.C_mul c

theorem coeff_eq_of_mvpoly_poly_lem_394 {P : MvPolynomial (Fin 2) K} {k : ℕ}
    (hP : P.IsHomogeneous k) :
    eval ![0, 1] P = P.coeff (Finsupp.single 1 k) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 1 k)]
  · simp [Finsupp.single_apply]
  · intro b hb coeff_ne_zero_of_val_lem
    have hw := hP (mem_support_iff.1 hb)
    rw [polynomial_rings_eq_zero_lem_390] at hw
    have h0 : b 0 ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (polynomial_rings_eq_lem_5478 h0 hw)
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.1 h]

private theorem polynomial_rings_exists_of_mvpoly_poly_lem_66 {R : MvPolynomial (Fin 2) K} (h : ∀ d ∈ R.support, 1 ≤ d 0) :
    ∃ Q, R = X 0 * Q := by
  refine ⟨∑ d ∈ R.support, monomial (d - Finsupp.single 0 1) (R.coeff d), ?_⟩
  rw [Finset.mul_sum]
  refine R.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
  rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (h d hd))]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_328 {Q : MvPolynomial (Fin 2) K} {k : ℕ}
    (h : (X 0 * Q).IsHomogeneous k) : Q.IsHomogeneous (k - 1) := by
  intro d hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by rwa [coeff_X_mul]
  have hw := h hc
  rw [polynomial_rings_eq_zero_lem_390] at hw ⊢
  simp at hw
  omega

private theorem coeff_ne_zero_of_mvpoly_poly_lem_12 {Q : MvPolynomial (Fin 2) K}
    (h : (X 0 * Q).IsHomogeneous 0) : Q = 0 := by
  ext d
  by_contra hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by simpa [coeff_X_mul] using hd
  have hw := h hc
  rw [polynomial_rings_eq_zero_lem_390] at hw
  simp at hw

private theorem mvpoly_poly_coeff_eq_zero_lem_14 {P : MvPolynomial (Fin 2) K} {k : ℕ}
    (hP : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial (Fin 2) K, Q.IsHomogeneous (k - 1) ∧ (k = 0 → Q = 0) ∧
      P = C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k + X 0 * Q := by
  have hR := hP.sub ((isHomogeneous_X_pow (1 : Fin 2) k).C_mul (P.coeff (Finsupp.single 1 k)))
  obtain ⟨Q, hQ⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_66 fun d hd => by
    by_contra h0
    have hw := hR (mem_support_iff.1 hd)
    rw [polynomial_rings_eq_zero_lem_390] at hw
    obtain rfl := polynomial_rings_eq_lem_5478 (by omega) hw
    exact (mem_support_iff.1 hd) (by simp [coeff_X_pow])
  rw [hQ] at hR
  refine ⟨Q, polynomial_rings_prop_of_mvpoly_poly_lem_328 hR, ?_, by rw [← hQ]; ring⟩
  rintro rfl
  exact coeff_ne_zero_of_mvpoly_poly_lem_12 hR

theorem mvpoly_poly_eq_lem_1116 {K : Type} [Field K] {Δ : MvPolynomial (Fin 2) K}
    {δ T n L : ℕ} (hΔ : Δ.IsHomogeneous δ) (matrix_linear_le_lem_662 : eval ![0, 1] Δ ≠ 0) (hL : T * δ + n ≤ L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous L) :
    ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * X 0 ^ (n + 1) ∧
      A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1)) := by
  let S : Submodule K (MvPolynomial (Fin 2) K) :=
    (homogeneousSubmodule (Fin 2) K (L - T * δ)).map (LinearMap.mulRight K (Δ ^ T)) ⊔
      (homogeneousSubmodule (Fin 2) K (L - (n + 1))).map (LinearMap.mulRight K (X 0 ^ (n + 1)))
  suffices hS : F ∈ S by
    obtain ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, hAB⟩ := Submodule.mem_sup.1 hS
    exact ⟨A, B, hAB.symm, hA, hB⟩
  have h_abs_eq_hyp_6 : (Δ ^ T).IsHomogeneous (T * δ) := by simpa [mul_comm] using hΔ.pow T
  obtain ⟨G, hG, h_ne_zero_hyp_1506, hD⟩ := mvpoly_poly_coeff_eq_zero_lem_14 h_abs_eq_hyp_6
  rw [← coeff_eq_of_mvpoly_poly_lem_394 h_abs_eq_hyp_6, map_pow] at hD
  have hc : eval ![0, 1] Δ ^ T ≠ 0 := pow_ne_zero _ matrix_linear_le_lem_662
  have key (j : ℕ) : ∀ i k, n + 1 ≤ i + j → i + k = L → ∀ H : MvPolynomial (Fin 2) K,
      H.IsHomogeneous k → X 0 ^ i * H ∈ S := by
    induction j with
    | zero =>
      intro i k hi hk H hH
      refine Submodule.mem_sup_right ⟨X 0 ^ (i - (n + 1)) * H, ?_, ?_⟩
      · have := (isHomogeneous_X_pow (0 : Fin 2) (i - (n + 1))).mul hH
        rwa [show i - (n + 1) + k = L - (n + 1) by omega] at this
      · rw [LinearMap.mulRight_apply, mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]
    | succ j ih =>
      intro i k hi hk H hH
      by_cases core_arithmetic_prop_lem_2620 : n + 1 ≤ i
      · exact ih i k (by omega) hk H hH
      obtain ⟨H', h_lt_hyp_1960, prop_fld_520, h_step_hyp_7318⟩ := mvpoly_poly_coeff_eq_zero_lem_14 hH
      have h_prod_mem_hyp_4 : X 0 ^ (i + 1) * H' ∈ S := by
        rcases k with _ | k
        · simp [prop_fld_520 rfl]
        · exact ih (i + 1) k (by omega) (by omega) H' (by simpa using h_lt_hyp_1960)
      obtain ⟨m, rfl⟩ : ∃ m, k = m + T * δ := ⟨k - T * δ, by omega⟩
      have h_eq_hyp_6100 : X 0 ^ i * X 1 ^ m * Δ ^ T ∈ S := by
        refine Submodule.mem_sup_left ⟨X 0 ^ i * X 1 ^ m, ?_, rfl⟩
        have := (isHomogeneous_X_pow (0 : Fin 2) i).mul (isHomogeneous_X_pow (R := K) 1 m)
        rwa [show i + m = L - T * δ by omega] at this
      have h_mem_hyp_2252 : X 0 ^ (i + 1) * (X 1 ^ m * G) ∈ S := by
        by_cases h_step_hyp_42658 : T * δ = 0
        · simp [h_ne_zero_hyp_1506 h_step_hyp_42658]
        · have := (isHomogeneous_X_pow (1 : Fin 2) m).mul hG
          exact ih (i + 1) _ (by omega) (by omega) _ this
      have h_step_hyp_18768 : X 0 ^ i * X 1 ^ (m + T * δ) = (eval ![0, 1] Δ ^ T)⁻¹ •
          (X 0 ^ i * X 1 ^ m * Δ ^ T - X 0 ^ (i + 1) * (X 1 ^ m * G)) := by
        rw [eq_inv_smul_iff₀ hc, smul_eq_C_mul, hD]
        ring
      have hsplit : X 0 ^ i * H = H.coeff (Finsupp.single 1 (m + T * δ)) •
          (X 0 ^ i * X 1 ^ (m + T * δ)) + X 0 ^ (i + 1) * H' := by
        conv_lhs => rw [h_step_hyp_7318]
        rw [smul_eq_C_mul]
        ring
      rw [hsplit, h_step_hyp_18768]
      exact S.add_mem (S.smul_mem _ (S.smul_mem _ (S.sub_mem h_eq_hyp_6100 h_mem_hyp_2252))) h_prod_mem_hyp_4
  simpa using key (n + 1) 0 L (by omega) (by omega) F hF

end ExplicitBounds
