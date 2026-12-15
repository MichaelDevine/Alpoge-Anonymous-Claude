import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CInjExistsPred34
import Proofs.AbelianHeights.AbelianHeightsNs160CoeffTotDeg
import Proofs.AbelianHeights.AbelianHeightsNs342ConvexMeasureLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AbelianHeightsNs446.C.AbelianHeightsNs342

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {towerBound : Type} [Field towerBound] [DecidableEq towerBound]
variable {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]

theorem abs_le_lem_816 (v : Valuation towerBound Γ₀) (n : ℕ) : v (n : towerBound) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact v.map_add_le ih (le_of_eq v.map_one)

theorem abelian_heights_le_lem_826 (v : Valuation towerBound Γ₀) (e w r : towerBound) (η : Γ₀) (hη : η < 1) (he : v e ≤ η)
    (hw : v w ≤ η) (hr : v r ≤ 1) : v (convex_measure_le_of_log_lem_6 e w r - 2 * (1 + r)) ≤ η := by
  have h_step_hyp_47744 : v (e * r) ≤ η := by
    rw [v.map_mul]
    calc v e * v r ≤ η * 1 := mul_le_mul' he hr
      _ = η := mul_one η
  have matrix_linear_eq_lem_4016 : v (e * r) < 1 := lt_of_le_of_lt h_step_hyp_47744 hη
  have h1 : v (1 - e * r) = 1 := v.map_one_sub_of_lt matrix_linear_eq_lem_4016
  have coeff_ne_zero_of_val_lem : 1 - e * r ≠ 0 := by
    intro h; rw [h, v.map_zero] at h1; exact zero_ne_one h1
  have eq : convex_measure_le_of_log_lem_6 e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold convex_measure_le_of_log_lem_6; field_simp; ring
  rw [eq, map_div₀, map_pow, h1, one_pow, div_one]
  have h1r : v (1 + r) ≤ 1 := v.map_add_le (le_of_eq v.map_one) hr
  have h2 : v (2 : towerBound) ≤ 1 := by exact_mod_cast abs_le_lem_816 v 2
  have h3 : v (3 : towerBound) ≤ 1 := by exact_mod_cast abs_le_lem_816 v 3
  have h4 : v (4 : towerBound) ≤ 1 := by exact_mod_cast abs_le_lem_816 v 4
  have hq : v (3 * (e * r) - (e * r) ^ 2) ≤ η := by
    apply v.map_sub_le
    · rw [v.map_mul]
      calc v 3 * v (e * r) ≤ 1 * η := mul_le_mul' h3 h_step_hyp_47744
        _ = η := one_mul η
    · rw [map_pow, sq]
      calc v (e * r) * v (e * r) ≤ 1 * η := mul_le_mul' matrix_linear_eq_lem_4016.le h_step_hyp_47744
        _ = η := one_mul η
  apply v.map_add_le
  · rw [v.map_mul, v.map_mul]
    calc v 2 * v (1 + r) * v (3 * (e * r) - (e * r) ^ 2) ≤ 1 * 1 * η :=
          mul_le_mul' (mul_le_mul' h2 h1r) hq
      _ = η := by rw [one_mul, one_mul]
  · rw [v.map_mul, v.map_mul]
    calc v 4 * v w * v r ≤ 1 * η * 1 := mul_le_mul' (mul_le_mul' h4 hw) hr
      _ = η := by rw [one_mul, mul_one]

theorem abelian_heights_ne_zero_lem_232 [CharZero towerBound] (v : Valuation towerBound Γ₀) (l : towerBound) (hl : l ≠ 0) (val_fld_1682 : l ≠ 1)
    (T : (CoreArithmeticNs2748 l).toAffine.Point) (hT : T ≠ 0) (h_step_hyp_16180 : wittSubspaceDef_1026 T ≠ 0) (η : Γ₀) (hη : η < 1)
    (he : v (l * (wittSubspaceDef_1026 T)⁻¹ ^ 2) ≤ η) (hw : v (polynomial_rings_le_lem_2 l * (wittSubspaceDef_1026 T)⁻¹) ≤ η) (i : ℕ) :
    (v (rho T i - (i : towerBound) ^ 2) ≤ η ∧ (i • T ≠ 0 → wittSubspaceDef_1026 (i • T) ≠ 0)) ∧
      (v (rho T (i + 1) - ((i + 1 : ℕ) : towerBound) ^ 2) ≤ η ∧
        ((i + 1) • T ≠ 0 → wittSubspaceDef_1026 ((i + 1) • T) ≠ 0)) := by
  have h2 : v (2 : towerBound) ≤ 1 := by exact_mod_cast abs_le_lem_816 v 2
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using h_step_hyp_16180⟩⟩
    · rw [matrix_linear_iff_lem_1244]; simp
    · rw [zero_add, abelian_heights_eq_zero_lem_150 T h_step_hyp_16180]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨schemes_curves_mem_lem_272, h_step_hyp_43172⟩⟩ := ih
    refine ⟨⟨schemes_curves_mem_lem_272, h_step_hyp_43172⟩, ?_⟩
    have hr1 : v (rho T (k + 1)) ≤ 1 := by
      have : rho T (k + 1) = (rho T (k + 1) - ((k + 1 : ℕ) : towerBound) ^ 2) + ((k + 1 : ℕ) : towerBound) ^ 2 := by
        ring
      rw [this]
      exact v.map_add_le (schemes_curves_mem_lem_272.trans hη.le) (by rw [map_pow]; exact pow_le_one' (abs_le_lem_816 v _) 2)
    have coeff_ne_zero_of_val_lem : wittSubspaceDef_1026 ((k + 1) • T) * wittSubspaceDef_1026 T ≠ l := by
      intro h
      by_cases hx : wittSubspaceDef_1026 ((k + 1) • T) = 0
      · rw [hx, zero_mul] at h; exact hl h.symm
      · have h1 : l * (wittSubspaceDef_1026 T)⁻¹ ^ 2 * rho T (k + 1) = 1 := by
          unfold rho
          have e : l * (wittSubspaceDef_1026 T)⁻¹ ^ 2 * (wittSubspaceDef_1026 T * (wittSubspaceDef_1026 ((k + 1) • T))⁻¹) =
              l / (wittSubspaceDef_1026 ((k + 1) • T) * wittSubspaceDef_1026 T) := by
            field_simp
            try ring
          rw [e, div_eq_one_iff_eq (mul_ne_zero hx h_step_hyp_16180)]
          exact h.symm
        have hlt : v (l * (wittSubspaceDef_1026 T)⁻¹ ^ 2 * rho T (k + 1)) < 1 := by
          rw [v.map_mul]
          calc _ ≤ η * 1 := mul_le_mul' he hr1
            _ < 1 := by rwa [mul_one]
        rw [h1, v.map_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := abelian_heights_ne_zero_lem_160 l hl val_fld_1682 ((k + 1) • T) T hT h_step_hyp_16180 h_step_hyp_43172 coeff_ne_zero_of_val_lem
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have h_step_hyp_14926 : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have h_step_hyp_4952 : rho T (k + 1 + 1) + rho T k =
        convex_measure_le_of_log_lem_6 (l * (wittSubspaceDef_1026 T)⁻¹ ^ 2) (polynomial_rings_le_lem_2 l * (wittSubspaceDef_1026 T)⁻¹) (rho T (k + 1)) := by
      unfold rho; rw [e2, h_step_hyp_14926]; exact hrec
    refine ⟨?_, by rw [e2]; exact nz⟩
    have hE := abelian_heights_le_lem_826 v _ _ _ η hη he hw hr1
    have key : rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : towerBound) ^ 2 =
        (convex_measure_le_of_log_lem_6 (l * (wittSubspaceDef_1026 T)⁻¹ ^ 2) (polynomial_rings_le_lem_2 l * (wittSubspaceDef_1026 T)⁻¹) (rho T (k + 1)) - 2 * (1 + rho T (k + 1))) +
          (2 * (rho T (k + 1) - ((k + 1 : ℕ) : towerBound) ^ 2) - (rho T k - (k : towerBound) ^ 2)) := by
      rw [← h_step_hyp_4952]; push_cast; ring
    rw [key]
    apply v.map_add_le hE
    apply v.map_sub_le _ hk
    rw [v.map_mul]
    calc v 2 * _ ≤ 1 * η := mul_le_mul' h2 schemes_curves_mem_lem_272
      _ = η := one_mul η

end

end AbelianHeightsNs446.C.AbelianHeightsNs342

namespace AbelianHeightsNs446.C

open WeierstrassCurve.Affine

theorem abelian_heights_ne_zero_lem_62 : IsAbelianHeightsNeZeroPred54 := by
  intro towerBound _ _ _ Γ₀ _ v l hl val_fld_1682 T n hn h_le_hyp_8126 hT
  by_cases h_step_hyp_16180 : wittSubspaceDef_1026 T = 0
  · rw [h_step_hyp_16180, v.map_zero, zero_mul]; exact zero_le'
  have hvx : v (wittSubspaceDef_1026 T) ≠ 0 := (Valuation.ne_zero_iff v).mpr h_step_hyp_16180
  have hinv : v (wittSubspaceDef_1026 T)⁻¹ = (v (wittSubspaceDef_1026 T))⁻¹ := map_inv₀ v _
  have hm1 : (1 : Γ₀) ≤ max 1 (v l) := le_max_left _ _
  by_cases hη : max 1 (v l) * v (wittSubspaceDef_1026 T)⁻¹ < 1
  · have hu : v (wittSubspaceDef_1026 T)⁻¹ ≤ max 1 (v l) * v (wittSubspaceDef_1026 T)⁻¹ := le_mul_of_one_le_left' hm1
    have hu1 : v (wittSubspaceDef_1026 T)⁻¹ ≤ 1 := hu.trans hη.le
    have he : v (l * (wittSubspaceDef_1026 T)⁻¹ ^ 2) ≤ max 1 (v l) * v (wittSubspaceDef_1026 T)⁻¹ := by
      rw [v.map_mul, map_pow, sq, ← mul_assoc]
      calc v l * v (wittSubspaceDef_1026 T)⁻¹ * v (wittSubspaceDef_1026 T)⁻¹ ≤ max 1 (v l) * v (wittSubspaceDef_1026 T)⁻¹ * 1 :=
            mul_le_mul' (mul_le_mul' (le_max_right _ _) le_rfl) hu1
        _ = _ := mul_one _
    have hw : v (polynomial_rings_le_lem_2 l * (wittSubspaceDef_1026 T)⁻¹) ≤ max 1 (v l) * v (wittSubspaceDef_1026 T)⁻¹ := by
      rw [v.map_mul]
      apply mul_le_mul' _ le_rfl
      rw [polynomial_rings_le_lem_2, v.map_neg]
      exact v.map_add _ _ |>.trans (by rw [v.map_one])
    obtain ⟨⟨h, -⟩, -⟩ := AbelianHeightsNs342.abelian_heights_ne_zero_lem_232 v l hl val_fld_1682 T hT h_step_hyp_16180 _ hη he hw n
    rw [AbelianHeightsNs342.abelian_heights_eq_zero_lem_198 T n h_le_hyp_8126, zero_sub, v.map_neg, map_pow] at h
    calc v (wittSubspaceDef_1026 T) * v (n : towerBound) ^ 2 ≤ v (wittSubspaceDef_1026 T) * (max 1 (v l) * v (wittSubspaceDef_1026 T)⁻¹) := mul_le_mul' le_rfl h
      _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
  · push Not at hη
    have hx : v (wittSubspaceDef_1026 T) ≤ max 1 (v l) := by
      calc v (wittSubspaceDef_1026 T) = v (wittSubspaceDef_1026 T) * 1 := (mul_one _).symm
        _ ≤ v (wittSubspaceDef_1026 T) * (max 1 (v l) * v (wittSubspaceDef_1026 T)⁻¹) := mul_le_mul' le_rfl hη
        _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
    calc v (wittSubspaceDef_1026 T) * v (n : towerBound) ^ 2 ≤ max 1 (v l) * 1 :=
          mul_le_mul' hx (pow_le_one' (AbelianHeightsNs342.abs_le_lem_816 v n) 2)
      _ = max 1 (v l) := mul_one _

end AbelianHeightsNs446.C
