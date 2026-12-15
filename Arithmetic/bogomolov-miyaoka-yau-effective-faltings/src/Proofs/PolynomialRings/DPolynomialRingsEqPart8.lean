import Proofs.WittSubspace.DCoreArithmeticNs626

noncomputable section
namespace Arithmetic2.D
open MvPolynomial

variable {K : Type} [Field K]

theorem polynomial_rings_eq_zero_lem_390 (d : Fin 2 →₀ ℕ) : Finsupp.weight 1 d = d 0 + d 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem polynomial_rings_eq_lem_5478 {d : Fin 2 →₀ ℕ} {k : ℕ} (h0 : d 0 = 0) (hk : d 0 + d 1 = k) :
    d = Finsupp.single 1 k := by
  ext i
  fin_cases i <;> simp_all

theorem polynomial_rings_prop_of_mvpoly_poly_lem_912 {φ : MvPolynomial (Fin 2) K} {m : ℕ} (hφ : φ.IsHomogeneous m) (c : K) :
    (C c * φ).IsHomogeneous m := by
  have h := (isHomogeneous_C (Fin 2) c).mul hφ
  rwa [zero_add] at h

theorem coeff_eq_of_mvpoly_poly_lem_394 {P : MvPolynomial (Fin 2) K} {k : ℕ} (hP : P.IsHomogeneous k) :
    eval ![0, 1] P = P.coeff (Finsupp.single 1 k) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 1 k)]
  · simp [Finsupp.single_apply]
  · intro b hb coeff_ne_zero_of_val_lem
    have hw := hP (mem_support_iff.1 hb)
    rw [polynomial_rings_eq_zero_lem_390] at hw
    have h0 : b 0 ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (polynomial_rings_eq_lem_5478 h0 hw)
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    rw [mem_support_iff, not_not] at h
    simp [h]

theorem polynomial_rings_exists_of_mvpoly_poly_lem_66 {R : MvPolynomial (Fin 2) K} (h : ∀ d ∈ R.support, 1 ≤ d 0) :
    ∃ Q, R = X 0 * Q := by
  refine ⟨∑ d ∈ R.support, monomial (d - Finsupp.single 0 1) (R.coeff d), ?_⟩
  rw [Finset.mul_sum]
  refine R.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
  rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (h d hd))]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_328 {Q : MvPolynomial (Fin 2) K} {k : ℕ}
    (h : (X 0 * Q).IsHomogeneous k) : Q.IsHomogeneous (k - 1) := by
  intro d hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by rwa [coeff_X_mul]
  have hw := h hc
  rw [polynomial_rings_eq_zero_lem_390] at hw ⊢
  simp at hw
  all_goals omega

theorem coeff_ne_zero_of_mvpoly_poly_lem_12 {Q : MvPolynomial (Fin 2) K} (h : (X 0 * Q).IsHomogeneous 0) : Q = 0 := by
  ext d
  by_contra hd
  have hd' : Q.coeff d ≠ 0 := by simpa using hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by rwa [coeff_X_mul]
  have hw := h hc
  rw [polynomial_rings_eq_zero_lem_390] at hw
  simp at hw

theorem mvpoly_poly_coeff_eq_zero_lem_14 {P : MvPolynomial (Fin 2) K} {k : ℕ} (hP : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial (Fin 2) K, Q.IsHomogeneous (k - 1) ∧ (k = 0 → Q = 0) ∧
      P = C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k + X 0 * Q := by
  have hm : (C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k : MvPolynomial (Fin 2) K).IsHomogeneous k :=
    polynomial_rings_prop_of_mvpoly_poly_lem_912 (isHomogeneous_X_pow _ _) _
  have hR := hP.sub hm
  have hsupp : ∀ d ∈ (P - C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k).support, 1 ≤ d 0 := by
    intro d hd
    by_contra h0
    have hw := hR (mem_support_iff.1 hd)
    rw [polynomial_rings_eq_zero_lem_390] at hw
    have hd' := polynomial_rings_eq_lem_5478 (by omega) hw
    subst hd'
    exact (mem_support_iff.1 hd) (by simp [coeff_X_pow])
  obtain ⟨Q, hQ⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_66 hsupp
  rw [hQ] at hR
  refine ⟨Q, polynomial_rings_prop_of_mvpoly_poly_lem_328 hR, fun hk => ?_, ?_⟩
  · subst hk
    exact coeff_ne_zero_of_mvpoly_poly_lem_12 hR
  · rw [← hQ]
    ring

theorem mvpoly_poly_eq_lem_558 : MvpolyPolyStruct76 := by
  intro K _ Δ δ T n L hΔ matrix_linear_le_lem_662 hL F hF
  have hz : ∀ m, (0 : MvPolynomial (Fin 2) K).IsHomogeneous m := fun m d hd => absurd (by simp) hd
  let M : MvPolynomial (Fin 2) K → Prop := fun G => ∃ A B : MvPolynomial (Fin 2) K,
    G = A * Δ ^ T + B * X 0 ^ (n + 1) ∧ A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))
  have prop_fld_1538 : M 0 := ⟨0, 0, by ring, hz _, hz _⟩
  have h_step_hyp_8548 : ∀ G G', M G → M G' → M (G + G') := by
    rintro G G' ⟨A, B, rfl, hA, hB⟩ ⟨A', B', rfl, hA', hB'⟩
    exact ⟨A + A', B + B', by ring, hA.add hA', hB.add hB'⟩
  have h_step_hyp_29552 : ∀ G G', M G → M G' → M (G - G') := by
    rintro G G' ⟨A, B, rfl, hA, hB⟩ ⟨A', B', rfl, hA', hB'⟩
    exact ⟨A - A', B - B', by ring, hA.sub hA', hB.sub hB'⟩
  have h_le_hyp_88 : ∀ (c : K) G, M G → M (C c * G) := by
    rintro c G ⟨A, B, rfl, hA, hB⟩
    exact ⟨C c * A, C c * B, by ring, polynomial_rings_prop_of_mvpoly_poly_lem_912 hA c, polynomial_rings_prop_of_mvpoly_poly_lem_912 hB c⟩
  have h_abs_eq_hyp_6 : (Δ ^ T).IsHomogeneous (T * δ) := by
    rw [mul_comm]
    exact hΔ.pow T
  obtain ⟨G, hG, h_ne_zero_hyp_1506, h_exists_hyp_268⟩ := mvpoly_poly_coeff_eq_zero_lem_14 h_abs_eq_hyp_6
  rw [← coeff_eq_of_mvpoly_poly_lem_394 h_abs_eq_hyp_6, map_pow] at h_exists_hyp_268
  have hc : eval ![0, 1] Δ ^ T ≠ 0 := pow_ne_zero _ matrix_linear_le_lem_662
  have hcc : C (eval ![0, 1] Δ ^ T)⁻¹ * C (eval ![0, 1] Δ ^ T) = (1 : MvPolynomial (Fin 2) K) := by
    rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  have key : ∀ r i, L - i = r → i ≤ L → ∀ H : MvPolynomial (Fin 2) K, H.IsHomogeneous (L - i) →
      M (X 0 ^ i * H) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro i hr hi H hH
    by_cases core_arithmetic_prop_lem_2620 : n + 1 ≤ i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + (n + 1) := ⟨i - (n + 1), by omega⟩
      have hB := (isHomogeneous_X_pow (R := K) (0 : Fin 2) j).mul hH
      have e : j + (L - (j + (n + 1))) = L - (n + 1) := by omega
      rw [e] at hB
      exact ⟨0, X 0 ^ j * H, by ring, hz _, hB⟩
    · obtain ⟨H', h_lt_hyp_1960, prop_fld_520, h_step_hyp_7318⟩ := mvpoly_poly_coeff_eq_zero_lem_14 hH
      obtain ⟨m, hm⟩ : ∃ m, L - i = m + T * δ := ⟨L - i - T * δ, by omega⟩
      have h2 : M (X 0 ^ (i + 1) * H') := by
        by_cases h_eq_hyp_4546 : L - i = 0
        · rw [prop_fld_520 h_eq_hyp_4546, mul_zero]
          exact prop_fld_1538
        · have e : L - i - 1 = L - (i + 1) := by omega
          rw [e] at h_lt_hyp_1960
          exact ih (L - (i + 1)) (by omega) (i + 1) rfl (by omega) H' h_lt_hyp_1960
      have h1 : M (X 0 ^ i * X 1 ^ (L - i)) := by
        have hA := polynomial_rings_prop_of_mvpoly_poly_lem_912 ((isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
          (isHomogeneous_X_pow (R := K) (1 : Fin 2) m)) (eval ![0, 1] Δ ^ T)⁻¹
        have e : i + m = L - T * δ := by omega
        rw [e] at hA
        have h_eq_hyp_6100 : M (C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ i * X 1 ^ m) * Δ ^ T) :=
          ⟨_, 0, by ring, hA, hz _⟩
        have h_mem_hyp_2252 : M (C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ (i + 1) * (X 1 ^ m * G))) := by
          refine h_le_hyp_88 _ _ ?_
          by_cases h_step_hyp_42658 : T * δ = 0
          · rw [h_ne_zero_hyp_1506 h_step_hyp_42658, mul_zero, mul_zero]
            exact prop_fld_1538
          · have h_eq_hyp_1560 := (isHomogeneous_X_pow (R := K) (1 : Fin 2) m).mul hG
            have e' : m + (T * δ - 1) = L - (i + 1) := by omega
            rw [e'] at h_eq_hyp_1560
            exact ih (L - (i + 1)) (by omega) (i + 1) rfl (by omega) _ h_eq_hyp_1560
        have heq : X 0 ^ i * X 1 ^ (L - i) = C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ i * X 1 ^ m) * Δ ^ T -
            C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ (i + 1) * (X 1 ^ m * G)) := by
          rw [hm]
          linear_combination (-(C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ i * X 1 ^ m))) * h_exists_hyp_268 +
            (-(X 0 ^ i * X 1 ^ m * X 1 ^ (T * δ))) * hcc
        rw [heq]
        exact h_step_hyp_29552 _ _ h_eq_hyp_6100 h_mem_hyp_2252
      have e : X 0 ^ i * H = C (H.coeff (Finsupp.single 1 (L - i))) * (X 0 ^ i * X 1 ^ (L - i)) +
          X 0 ^ (i + 1) * H' := by
        conv_lhs => rw [h_step_hyp_7318]
        ring
      rw [e]
      exact h_step_hyp_8548 _ _ (h_le_hyp_88 _ _ h1) h2
  have hF' : F.IsHomogeneous (L - 0) := by rwa [Nat.sub_zero]
  obtain ⟨A, B, hAB, hA, hB⟩ := key (L - 0) 0 rfl (Nat.zero_le L) F hF'
  rw [pow_zero, one_mul] at hAB
  exact ⟨A, B, hAB, hA, hB⟩

end Arithmetic2.D
