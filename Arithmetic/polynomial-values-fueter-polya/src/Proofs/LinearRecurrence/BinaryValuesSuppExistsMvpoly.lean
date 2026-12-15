module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open Polynomial

namespace LinearRecurrenceNs102

theorem supp_exists_of_mvpoly_poly_lem_12 {f : BinaryPolynomial} {lam μ : ℚ} {j : ℕ} (hj : j ∈ (core_arithmetic_eq_lem_258 f lam μ).support) :
    ∃ m₁ : ℕ, (j : ℚ) * lam + m₁ = μ := by
  classical
  rw [Polynomial.mem_support_iff, core_arithmetic_eq_lem_258, Polynomial.finsetSum_coeff] at hj
  obtain ⟨m, hm, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Polynomial.coeff_monomial] at coeff_ne_zero_of_val_lem
  rw [Finset.mem_filter] at hm
  have h0 : m 0 = j := by
    by_contra h
    exact coeff_ne_zero_of_val_lem (by simp [h])
  exact ⟨m 1, by rw [← hm.2, wt, h0]⟩

theorem matrix_linear_exists_lem_690 {lam : ℚ} (h : 0 < lam) :
    ∃ P : ℕ, lam * lam.den = P ∧ Nat.Coprime lam.den P ∧ lam.num = P := by
  obtain ⟨P, hP⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr h).le
  refine ⟨P, ?_, ?_, hP⟩
  · rw [Rat.mul_den_eq_num, hP]
    rfl
  · have := lam.reduced
    rw [hP] at this
    simpa using this.symm

theorem linear_recurrence_dvd_of_coprime_supp_lem {f : BinaryPolynomial} {lam μ : ℚ} {P : ℕ} (hP : lam * lam.den = P)
    (hcop : Nat.Coprime lam.den P) {i s : ℕ} (hi : i ∈ (core_arithmetic_eq_lem_258 f lam μ).support)
    (hj : i + s ∈ (core_arithmetic_eq_lem_258 f lam μ).support) : lam.den ∣ s := by
  obtain ⟨a, ha⟩ := supp_exists_of_mvpoly_poly_lem_12 hi
  obtain ⟨b, hb⟩ := supp_exists_of_mvpoly_poly_lem_12 hj
  have hq : ((s * P + b * lam.den : ℕ) : ℚ) = ((a * lam.den : ℕ) : ℚ) := by
    push_cast at hb ⊢
    linear_combination (lam.den : ℚ) * (hb - ha) - (s : ℚ) * hP
  have hq' : s * P + b * lam.den = a * lam.den := by exact_mod_cast hq
  have hdvd : lam.den ∣ s * P + b * lam.den := ⟨a, by rw [hq', mul_comm]⟩
  exact hcop.dvd_of_dvd_mul_right ((Nat.dvd_add_left (dvd_mul_left _ _)).mp hdvd)

theorem linear_recurrence_eq_of_coeff_lem {E : ℚ[X]} {q t : ℕ} (hq : 0 < q) (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ d < t, E.coeff d = 0)
    (mvpoly_poly_submodule_exists_lem_6 : ∀ j, E.coeff (j + t) ≠ 0 → q ∣ j) : ∃ G : ℚ[X], E = X ^ t * expand ℚ q G := by
  obtain ⟨E₁, h_step_hyp_23638⟩ : X ^ t ∣ E := Polynomial.X_pow_dvd_iff.mpr polynomial_rings_le_of_mvpoly_poly_lem_152
  refine ⟨contract q E₁, ?_⟩
  rw [h_step_hyp_23638]
  congr 1
  ext n
  rw [coeff_expand hq, coeff_contract hq.ne']
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · by_contra coeff_ne_zero_of_val_lem
    apply h
    apply mvpoly_poly_submodule_exists_lem_6
    rw [h_step_hyp_23638, coeff_X_pow_mul]
    exact coeff_ne_zero_of_val_lem

theorem linear_recurrence_le_lem_4 {a : ℝ} (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) :
    (X ^ q - C (a ^ q) : ℝ[X]).rootMultiplicity a ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (X_pow_sub_C_ne_zero hq _)] at h
  have h2 := h.2
  simp only [IsRoot, derivative_sub, derivative_C, sub_zero, derivative_X_pow] at h2
  simp [ha, hq.ne'] at h2

theorem abs_le_lem_1228 {F : ℝ[X]} (hF : F ≠ 0) {a : ℝ} (h1 : F.rootMultiplicity a ≤ 1) :
    ∀ m : ℕ, (F ^ m).rootMultiplicity a ≤ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hF) hF)]
    have := abs_le_lem_1228 hF h1 m
    omega

theorem combinatorics_graph_le_lem_776 {H : ℝ[X]} (hH : H ≠ 0) {a : ℝ} (ha : a ≠ 0) {q : ℕ}
    (hq : 0 < q) : (expand ℝ q H).rootMultiplicity a ≤ H.rootMultiplicity (a ^ q) := by
  have hH₁ := eval_divByMonic_pow_rootMultiplicity_ne_zero (a ^ q) hH
  have hfac := pow_mul_divByMonic_rootMultiplicity_eq H (a ^ q)
  have matrix_linear_eq_lem_5150 : expand ℝ q H = (X ^ q - C (a ^ q)) ^ H.rootMultiplicity (a ^ q) *
      expand ℝ q (H /ₘ (X - C (a ^ q)) ^ H.rootMultiplicity (a ^ q)) := by
    conv_lhs => rw [← hfac]
    rw [map_mul, map_pow, map_sub, expand_X, expand_C]
  have coeff_ne_zero_of_val_lem : expand ℝ q H ≠ 0 := (expand_ne_zero hq).mpr hH
  rw [matrix_linear_eq_lem_5150] at coeff_ne_zero_of_val_lem ⊢
  rw [rootMultiplicity_mul coeff_ne_zero_of_val_lem, rootMultiplicity_eq_zero (p := expand ℝ q _), add_zero]
  · exact abs_le_lem_1228 (X_pow_sub_C_ne_zero hq _) (linear_recurrence_le_lem_4 ha hq) _
  · simpa [IsRoot] using hH₁

theorem linear_recurrence_ne_zero_of_abs_lem {b : ℝ} (hb : IsIntegral ℚ b) :
    ∀ (k : ℕ) (G : ℚ[X]), G ≠ 0 → k ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity b →
      minpoly ℚ b ^ k ∣ G
  | 0, _, _, _ => by simp
  | k + 1, G, hG, hk => by
    have h_measurable_hyp_90 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hG
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval b G = 0 := by
      have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity b := by omega
      rw [rootMultiplicity_pos h_measurable_hyp_90] at h0
      rwa [aeval_def, eval₂_eq_eval_map]
    obtain ⟨G₁, rfl⟩ := minpoly.dvd ℚ b witt_subspace_prop_of_mvpoly_poly_lem_138
    have hG₁ : G₁ ≠ 0 := right_ne_zero_of_mul hG
    have hsep : (minpoly ℚ b).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hb)
    have h1 := rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap ℚ ℝ)) b
    rw [Polynomial.map_mul, rootMultiplicity_mul (by rwa [← Polynomial.map_mul])] at hk
    rw [pow_succ']
    exact mul_dvd_mul_left _ (linear_recurrence_ne_zero_of_abs_lem hb k G₁ hG₁ (by omega))

theorem linear_recurrence_eq_zero_of_coprime_lem {lam μ : ℚ} {P q t D k d M₁ M₂ : ℕ} (h_le_hyp_11608 : 0 < lam) (h_le_hyp_9244 : lam ≤ 1)
    (hP : lam * q = P) (hq : 0 < q) (hcop : Nat.Coprime q P) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (has_deriv_eq_lem_62 : P = 1 → 2 ≤ d)
    (abs_exists_lem_270 : k * d ≤ D) (h₁ : (t : ℚ) * lam + M₁ = μ) (h₂ : ((t + D * q : ℕ) : ℚ) * lam + M₂ = μ) :
    lam + k * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ k = 2) ∨
      (lam = 1 ∧ μ = 2 * k + 1 ∧ (d = 2 ∨ d = 3)) ∨ (lam = 1 ∧ μ = 2 * k ∧ 2 ≤ k ∧ d = 2) ∨
      (μ = 2 ∧ k = 1 ∧ t = 0) := by
  have hM : ((M₁ : ℕ) : ℚ) = ((D * P + M₂ : ℕ) : ℚ) := by
    push_cast at h₂ ⊢
    linear_combination (h₁ - h₂) + (D : ℚ) * hP
  have h_le_hyp_8008 : M₁ = D * P + M₂ := by exact_mod_cast hM
  have h_eq_hyp_4996 : P * k * d ≤ M₁ := by
    have : k * d * P ≤ D * P := Nat.mul_le_mul_right _ abs_exists_lem_270
    rw [h_le_hyp_8008]
    calc P * k * d = k * d * P := by ring
      _ ≤ D * P + M₂ := by omega
  have h_step_hyp_4534 : (0 : ℚ) < q := by exact_mod_cast hq
  have hP1 : 1 ≤ P := by
    have : (0 : ℚ) < P := by rw [← hP]; positivity
    have : 0 < P := by exact_mod_cast this
    omega
  have h_eq_hyp_1520 : P ≤ q := by
    have : (P : ℚ) ≤ q := by rw [← hP]; nlinarith
    exact_mod_cast this
  have matrix_linear_le_lem_796 : lam = 1 → P = 1 ∧ q = 1 := by
    intro h
    rw [h, one_mul] at hP
    have h_ideal_hyp_104 : q = P := by exact_mod_cast hP
    rw [h_ideal_hyp_104] at hcop ⊢
    have h1 : P = 1 := by simpa [Nat.Coprime] using hcop
    exact ⟨h1, h1⟩
  have h_le_hyp_14418 : 2 ≤ P * d := by
    rcases Nat.lt_or_ge P 2 with h | h
    · have h_step_hyp_59452 : P = 1 := by omega
      have := has_deriv_eq_lem_62 h_step_hyp_59452
      rw [h_step_hyp_59452]
      omega
    · nlinarith
  have h_log_le_hyp_818 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have hμ : μ = M₁ := by rw [← h₁]; push_cast; ring
    rcases (show 2 * k + 2 ≤ M₁ ∨ M₁ = 2 * k + 1 ∨ M₁ ≤ 2 * k by omega) with h | h | h
    · left
      have : ((2 * k + 2 : ℕ) : ℚ) ≤ M₁ := by exact_mod_cast h
      push_cast at this
      rw [hμ]
      nlinarith
    · rcases h_le_hyp_9244.lt_or_eq with hlt | heq
      · left
        have : ((M₁ : ℕ) : ℚ) = ((2 * k + 1 : ℕ) : ℚ) := by rw [h]
        push_cast at this
        rw [hμ, this]
        nlinarith
      · obtain ⟨hP', -⟩ := matrix_linear_le_lem_796 heq
        have hd' := has_deriv_eq_lem_62 hP'
        rw [hP', one_mul] at h_eq_hyp_4996
        have h_poly_hyp_102 : d ≤ 3 := by
          by_contra h4
          have : k * 4 ≤ k * d := Nat.mul_le_mul_left _ (by omega)
          omega
        right; right; left
        refine ⟨heq, ?_, by omega⟩
        rw [hμ, h]
        push_cast
        ring
    · have h_le_hyp_12094 : P * d ≤ 2 := by
        have : P * d * k ≤ 2 * k := by
          calc P * d * k = P * k * d := by ring
            _ ≤ 2 * k := h_eq_hyp_4996.trans h
        exact Nat.le_of_mul_le_mul_right this hk
      have h_step_hyp_53856 : P * d = 2 := by omega
      have hM2 : M₁ = 2 * k := by
        have : P * k * d = 2 * k := by
          calc P * k * d = P * d * k := by ring
            _ = 2 * k := by rw [h_step_hyp_53856]
        omega
      have h_le_hyp_15306 : μ = 2 * k := by rw [hμ, hM2]; push_cast; ring
      rcases Nat.lt_or_ge k 2 with core_arithmetic_eq_lem_1694 | core_arithmetic_eq_lem_1694
      · have schemes_curves_mem_lem_272 : k = 1 := by omega
        right; right; right; right
        refine ⟨?_, schemes_curves_mem_lem_272, rfl⟩
        rw [h_le_hyp_15306, schemes_curves_mem_lem_272]
        norm_num
      · have h_le_hyp_7064 : (2 : ℚ) ≤ k := by exact_mod_cast core_arithmetic_eq_lem_1694
        have hcases : (P = 1 ∧ d = 2) ∨   (P = 2 ∧ d = 1) := by
          rcases Nat.lt_or_ge P 2 with    h | h
          · left
            have hP' : P = 1 := by omega
            rw [hP'] at h_step_hyp_53856
            omega
          · right
            have core_arithmetic_eq_lem_3242 : d ≤ 1 := by nlinarith
            have core_arithmetic_exists_lem_828 : d ≠ 0 := by rintro rfl; simp at h_step_hyp_53856
            have h_diff_on_diff_hyp_6 : d = 1 := by omega
            rw [h_diff_on_diff_hyp_6] at h_step_hyp_53856
            omega
        rcases hcases with ⟨hP', hd'⟩ |   ⟨hP', hd'⟩
        · rcases h_le_hyp_9244.lt_or_eq with hlt | heq
          · left
            have norm_le_lem_540 : 2 ≤ q := by
              by_contra h2
              have polynomial_rings_eq_lem_774 : q = 1 := by omega
              rw [polynomial_rings_eq_lem_774, hP'] at hP
              push_cast at hP
              linarith
            have h_le_hyp_14588 : (2 : ℚ) ≤ q := by exact_mod_cast norm_le_lem_540
            rw [hP'] at hP
            push_cast at hP
            have matrix_linear_eq_lem_5150 : (lam + k * (1 + lam)) * q = 1 + k * q + k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ h_step_hyp_4534.le
            rw [matrix_linear_eq_lem_5150, h_le_hyp_15306]
            nlinarith
          · right; right; right; left
            exact ⟨heq, h_le_hyp_15306, core_arithmetic_eq_lem_1694, hd'⟩
        · have hq3 : 3 ≤ q := by
            have norm_le_lem_540 : q ≠ 2 := by
              rintro rfl
              rw [hP'] at hcop
              norm_num at hcop
            omega
          rw [hP'] at hP
          push_cast at hP
          by_cases hc : q = 3 ∧ k = 2
          · obtain ⟨h_step_hyp_39558, h_le_hyp_6212⟩ := hc
            right; left
            refine ⟨?_, ?_, h_le_hyp_6212⟩
            · rw [h_step_hyp_39558] at hP
              push_cast at hP
              linarith
            · rw [h_le_hyp_15306, h_le_hyp_6212]
              norm_num
          · left
            have h_le_hyp_10258 : 2 * k + 3 ≤ k * q := by
              rcases (show q = 3 ∨ 4 ≤    q by omega) with h3 | h4
              · have : k ≠ 2 := fun hk'   => hc ⟨h3, hk'⟩
                rw [h3]
                omega
              · nlinarith
            have h_le_hyp_8382 : ((2 * k + 3 : ℕ) : ℚ) ≤ ((k * q : ℕ) : ℚ) := by exact_mod_cast h_le_hyp_10258
            push_cast at h_le_hyp_8382
            have matrix_linear_eq_lem_5150 : (lam + k * (1 + lam)) * q = 2 + k * q + 2 * k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ h_step_hyp_4534.le
            rw [matrix_linear_eq_lem_5150, h_le_hyp_15306]
            nlinarith
  · have h_step_hyp_22374 : (1 : ℚ) ≤ t := by exact_mod_cast ht
    have hμ : lam + M₁ ≤ μ := by rw   [← h₁]; nlinarith
    rcases h_le_hyp_9244.lt_or_eq with hlt  | heq
    · left
      have h_le_hyp_2840 : 2 * k ≤ M₁ := by
        have : 2 * k ≤ P * k * d :=   by
          calc 2 * k ≤ P * d * k :=   Nat.mul_le_mul_right _ h_le_hyp_14418
            _ = P * k * d := by ring
        omega
      have : ((2 * k : ℕ) : ℚ) ≤ M₁   := by exact_mod_cast h_le_hyp_2840
      push_cast at this
      nlinarith
    · obtain ⟨hP', -⟩ := matrix_linear_le_lem_796 heq
      have hd' := has_deriv_eq_lem_62 hP'
      rw [hP', one_mul] at h_eq_hyp_4996
      rw [heq] at hμ
      rcases (show d = 2 ∨ 3 ≤ d by   omega) with h_deriv_le_hyp_2 | h_poly_hyp_102
      · rw [h_deriv_le_hyp_2] at h_eq_hyp_4996
        have : ((k * 2 : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast h_eq_hyp_4996
        push_cast at this
        rcases (show 1 + (2 * k :     ℚ) < μ ∨ μ = 1 + 2 * k by
            rcases lt_or_eq_of_le     (show 1 + (2 * k : ℚ) ≤ μ by linarith) with h | h
            · exact Or.inl h
            · exact Or.inr h.symm)    with h | h
        · left
          rw [heq]
          linarith
        · right; right; left
          exact ⟨heq, by rw [h]; ring, Or.inl h_deriv_le_hyp_2⟩
      · left
        have h_le_hyp_874 : 3 * k ≤ M₁ := by
          have : k * 3 ≤ k * d :=     Nat.mul_le_mul_left _ h_poly_hyp_102
          omega
        have : ((3 * k : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast h_le_hyp_874
        push_cast at this
        rw [heq]
        linarith

end LinearRecurrenceNs102

open LinearRecurrenceNs102 in
theorem abelianHeightsDef_528 : IsNatDegExistsPred16 := by
  intro f lam μ a _ h_le_hyp_11608 h_le_hyp_9244 ha0 hk hnot
  have h_ne_zero_hyp_876 : (core_arithmetic_eq_lem_258 f lam μ).map (algebraMap ℚ ℝ) ≠ 0 := by
    intro h
    simp [sumDef_10, h] at hk
  have hE : core_arithmetic_eq_lem_258 f lam μ ≠ 0 := fun h => h_ne_zero_hyp_876 (by simp [h])
  obtain ⟨P, hP, hcop, hnum⟩ := matrix_linear_exists_lem_690 h_le_hyp_11608
  have hq : 0 < lam.den := lam.den_pos
  obtain ⟨G, hG⟩ := linear_recurrence_eq_of_coeff_lem (E := core_arithmetic_eq_lem_258 f lam μ) (t := (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree)
    hq (fun _ hd => coeff_eq_zero_of_lt_natTrailingDegree hd)
    (fun j hj => linear_recurrence_dvd_of_coprime_supp_lem hP hcop (natTrailingDegree_mem_support_of_nonzero hE)
      (by rw [add_comm]; exact Polynomial.mem_support_iff.mpr hj))
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    simp only [map_zero, mul_zero] at hG
    exact hE hG
  have h_step_hyp_7508 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr h_ne_zero_hyp_1506
  have h_step_hyp_642 : sumDef_10 f lam μ a ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by
    have mvpoly_poly_tot_deg_le_lem_206 : (X ^ (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree * expand ℝ lam.den (G.map (algebraMap ℚ ℝ)) :
        ℝ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr h_step_hyp_7508)
    have h_step_hyp_6248 : sumDef_10 f lam μ a = ((core_arithmetic_eq_lem_258 f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a := rfl
    rw [h_step_hyp_6248]
    conv_lhs => rw [hG]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_expand,
      rootMultiplicity_mul mvpoly_poly_tot_deg_le_lem_206, rootMultiplicity_eq_zero (p := X ^ _) (by simp [IsRoot, ha0.ne']),
      zero_add]
    exact combinatorics_graph_le_lem_776 h_step_hyp_7508 ha0.ne' hq
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval (a ^ lam.den) G = 0 := by
    have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by omega
    rw [rootMultiplicity_pos h_step_hyp_7508] at h0
    rwa [aeval_def, eval₂_eq_eval_map]
  have hint : IsIntegral ℚ (a ^ lam.den) := IsAlgebraic.isIntegral ⟨G, h_ne_zero_hyp_1506, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  have core_arithmetic_eq_lem_3242 : 1 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := minpoly.natDegree_pos hint
  have abs_exists_lem_270 : sumDef_10 f lam μ a * (minpoly ℚ (a ^ lam.den)).natDegree ≤ G.natDegree := by
    have hdvd := linear_recurrence_ne_zero_of_abs_lem hint _ G h_ne_zero_hyp_1506 h_step_hyp_642
    have := natDegree_le_of_dvd hdvd h_ne_zero_hyp_1506
    rwa [natDegree_pow] at this
  have has_deriv_eq_lem_62 : P = 1 → 2 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := by
    intro hP1
    by_contra hlt
    have hd : (minpoly ℚ (a ^ lam.den)).natDegree = 1 := by omega
    obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp hd
    exact hnot ⟨by rw [hnum, hP1]; rfl, r, hr.symm⟩
  have hn : (core_arithmetic_eq_lem_258 f lam μ).natDegree =
      (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree + G.natDegree * lam.den := by
    conv_lhs => rw [hG]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr h_ne_zero_hyp_1506), natDegree_X_pow,
      natDegree_expand]
  obtain ⟨M₁, hM₁⟩ := supp_exists_of_mvpoly_poly_lem_12 (natTrailingDegree_mem_support_of_nonzero hE)
  obtain ⟨M₂, hM₂⟩ := supp_exists_of_mvpoly_poly_lem_12 (natDegree_mem_support_of_nonzero hE)
  rw [hn] at hM₂
  rcases linear_recurrence_eq_zero_of_coprime_lem h_le_hyp_11608 h_le_hyp_9244 hP hq hcop hk core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 abs_exists_lem_270 hM₁ hM₂ with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨h1, h2, h3⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h3
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end Arithmetic2.Deduction.BinaryValues
