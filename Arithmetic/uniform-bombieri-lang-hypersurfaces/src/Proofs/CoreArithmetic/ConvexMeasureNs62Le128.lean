module
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticEqPart5

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem val_le_lem_128 (v : Valuation K ℝ≥0) (k : ℕ) : v (k : K) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact v.map_add_le ih (le_of_eq v.map_one)

private theorem CoreArithmeticNs3348.core_arithmetic_ne_zero_lem_292 (h : CoreArithmeticNs3348 N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {a : A} (ha : a ∉ N)
    (hX : 1 < v (X a)) : Y a ≠ 0 := by
  intro hY
  have hc := h.polynomial_rings_mem_of_has_deriv_deriv_lem a ha
  rw [hY] at hc
  have h4 : 4 * X a ^ 3 = g₂ * X a + g₃ := by linear_combination -hc
  have core_arithmetic_eq_lem_15176 : v (4 * X a ^ 3) = v (X a) ^ 3 := by
    rw [map_mul, map_pow, show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul, one_mul]
  have hle : v (g₂ * X a + g₃) ≤ v (X a) := by
    apply v.map_add_le
    · rw [map_mul]
      calc v g₂ * v (X a) ≤ 1 * v (X a) := by gcongr
        _ = v (X a) := one_mul _
    · exact hg₃.trans hX.le
  have hlt : v (X a) < v (X a) ^ 3 := by
    calc v (X a) = v (X a) ^ 1 := (pow_one _).symm
      _ < v (X a) ^ 3 := pow_lt_pow_right₀ hX (by norm_num)
  rw [h4] at core_arithmetic_eq_lem_15176
  rw [core_arithmetic_eq_lem_15176] at hle
  exact absurd hle (not_le.mpr hlt)

theorem CoreArithmeticNs3348.val_le_of_prime_spectrum_fin_place_lem (h : CoreArithmeticNs3348 N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {m : ℕ} (hm : v (m : K) = 1) {a : A}
    (ha : a ∉ N) (matrix_linear_mem_lem_2736 : m • a ∈ N) : v (X a) ≤ 1 := by
  by_contra hX'
  have hX : 1 < v (X a) := not_le.mp hX'
  have hY := h.core_arithmetic_ne_zero_lem_292 v h2 hg₂ hg₃ ha hX
  have h_step_hyp_5936 : X a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hX
    exact absurd hX (not_lt.mpr zero_le_one)
  have hsa : 0 < v (X a / Y a) := v.pos_iff.mpr (div_ne_zero h_step_hyp_5936 hY)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have matrix_linear_iff_lem_194 : m • (a : A ⧸ N) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact matrix_linear_mem_lem_2736
  set d := addOrderOf (a : A ⧸ N)
  have hdm : d ∣ m := addOrderOf_dvd_of_nsmul_eq_zero matrix_linear_iff_lem_194
  have core_arithmetic_exists_lem_828 : 0 < d := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm0)
  have hout : ∀ k, 0 < k → k < d → k • a ∉ N := by
    intro k hk abs_exists_lem_270 h_le_hyp_13218
    apply nsmul_ne_zero_of_lt_addOrderOf hk.ne' abs_exists_lem_270
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h_le_hyp_13218
  have h_le_hyp_7720 : d • a ∈ N := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  have core_arithmetic_eq_lem_3242 : 1 < d := by
    by_contra h1
    have core_arithmetic_eq_lem_3242 : d = 1 := by omega
    rw [core_arithmetic_eq_lem_3242, one_nsmul] at h_le_hyp_7720
    exact ha h_le_hyp_7720
  have h_eq_hyp_6104 : 1 ≤ v (d : K) := by
    obtain ⟨c, hc⟩ := hdm
    rw [hc, Nat.cast_mul, map_mul] at hm
    calc (1 : ℝ≥0) = v d * v c := hm.symm
      _ ≤ v d * 1 := by gcongr; exact val_le_lem_128 v c
      _ = v d := mul_one _
  have key : ∀ k, 1 ≤ k → k < d → 1 < v (X (k • a)) ∧
      v (X (k • a) / Y (k • a) - k * (X a / Y a)) < v (X a / Y a) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [one_nsmul, Nat.cast_one, one_mul, sub_self, map_zero]
      exact ⟨hX, hsa⟩
    | succ k hk ih =>
      intro abs_exists_lem_270
      obtain ⟨h_step_hyp_43318, h_step_hyp_35838⟩ := ih (by omega)
      have h_le_hyp_13218 := hout k (by omega) (by omega)
      have h_eq_hyp_5096 := hout (k + 1) (by omega) abs_exists_lem_270
      rw [succ_nsmul] at h_eq_hyp_5096 ⊢
      obtain ⟨hX1, hs1⟩ := h.core_arithmetic_lt_lem_466 v h2 hg₂ hg₃ h_le_hyp_13218 ha h_eq_hyp_5096 h_step_hyp_43318 hX
      have hle : v (X (k • a) / Y (k • a)) ≤ v (X a / Y a) := by
        have he : X (k • a) / Y (k • a) =
            (X (k • a) / Y (k • a) - k * (X a / Y a)) + k * (X a / Y a) := by ring
        rw [he]
        apply v.map_add_le h_step_hyp_35838.le
        rw [map_mul]
        calc v (k : K) * v (X a / Y a) ≤ 1 * v (X a / Y a) := by
              gcongr; exact val_le_lem_128 v k
          _ = v (X a / Y a) := one_mul _
      rw [max_eq_right hle] at hs1
      refine ⟨hX1, ?_⟩
      have he : X (k • a + a) / Y (k • a + a) - ((k + 1 : ℕ) : K) * (X a / Y a) =
          (X (k • a + a) / Y (k • a + a) - X (k • a) / Y (k • a) - X a / Y a) +
            (X (k • a) / Y (k • a) - k * (X a / Y a)) := by
        push_cast
        ring
      rw [he]
      exact v.map_add_lt hs1 h_step_hyp_35838
  obtain ⟨-, hlast⟩ := key (d - 1) (by omega) (by omega)
  have hper := h.periodic ((d - 1) • a) (-a) (by
    rw [sub_neg_eq_add, ← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact h_le_hyp_7720)
  obtain ⟨h_le_hyp_13642, h_step_hyp_32994⟩ := h.neg a ha
  rw [hper.1, hper.2, h_le_hyp_13642, h_step_hyp_32994, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hlast
  have he : X a / -Y a - ((d : K) - 1) * (X a / Y a) = -((d : K) * (X a / Y a)) := by
    rw [div_neg]
    ring
  rw [he, v.map_neg, map_mul] at hlast
  have IsSumExistsPred28 : v (X a / Y a) ≤ v (d : K) * v (X a / Y a) := le_mul_of_one_le_left zero_le h_eq_hyp_6104
  exact absurd hlast (not_lt.mpr IsSumExistsPred28)

end Corollaries.ConvexMeasureNs62
