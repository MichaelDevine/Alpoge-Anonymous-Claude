import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldValuation
import Proofs.Weierstrass.WeierstrassPolyEvalEq
import Proofs.Weierstrass.WeierstrassPolyCoeff

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_8266.C.AuxNs4196

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [DecidableEq aux_sym_1797]
variable {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]

theorem aux_lem_11734 (v : Valuation aux_sym_1797 Γ₀) (n : ℕ) : v (n : aux_sym_1797) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact v.map_add_le ih (le_of_eq v.map_one)

theorem aux_lem_23429 (v : Valuation aux_sym_1797 Γ₀) (e w r : aux_sym_1797) (η : Γ₀) (hη : η < 1) (he : v e ≤ η)
    (hw : v w ≤ η) (hr : v r ≤ 1) : v (aux_sym_3201 e w r - 2 * (1 + r)) ≤ η := by
  have h_step_42248 : v (e * r) ≤ η := by
    rw [v.map_mul]
    calc v e * v r ≤ η * 1 := mul_le_mul' he hr
      _ = η := mul_one η
  have aux_sym_3326 : v (e * r) < 1 := lt_of_le_of_lt h_step_42248 hη
  have h1 : v (1 - e * r) = 1 := v.map_one_sub_of_lt aux_sym_3326
  have aux_sym_8036 : 1 - e * r ≠ 0 := by
    intro h; rw [h, v.map_zero] at h1; exact zero_ne_one h1
  have eq : aux_sym_3201 e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold aux_sym_3201; field_simp; ring
  rw [eq, map_div₀, map_pow, h1, one_pow, div_one]
  have h1r : v (1 + r) ≤ 1 := v.map_add_le (le_of_eq v.map_one) hr
  have h2 : v (2 : aux_sym_1797) ≤ 1 := by exact_mod_cast aux_lem_11734 v 2
  have h3 : v (3 : aux_sym_1797) ≤ 1 := by exact_mod_cast aux_lem_11734 v 3
  have h4 : v (4 : aux_sym_1797) ≤ 1 := by exact_mod_cast aux_lem_11734 v 4
  have hq : v (3 * (e * r) - (e * r) ^ 2) ≤ η := by
    apply v.map_sub_le
    · rw [v.map_mul]
      calc v 3 * v (e * r) ≤ 1 * η := mul_le_mul' h3 h_step_42248
        _ = η := one_mul η
    · rw [map_pow, sq]
      calc v (e * r) * v (e * r) ≤ 1 * η := mul_le_mul' aux_sym_3326.le h_step_42248
        _ = η := one_mul η
  apply v.map_add_le
  · rw [v.map_mul, v.map_mul]
    calc v 2 * v (1 + r) * v (3 * (e * r) - (e * r) ^ 2) ≤ 1 * 1 * η :=
          mul_le_mul' (mul_le_mul' h2 h1r) hq
      _ = η := by rw [one_mul, one_mul]
  · rw [v.map_mul, v.map_mul]
    calc v 4 * v w * v r ≤ 1 * η * 1 := mul_le_mul' (mul_le_mul' h4 hw) hr
      _ = η := by rw [one_mul, mul_one]

theorem ne_zero_of_valuation_lem_27 [CharZero aux_sym_1797] (v : Valuation aux_sym_1797 Γ₀) (l : aux_sym_1797) (hl : l ≠ 0) (aux_sym_2961 : l ≠ 1)
    (T : (aux_sym_7379 l).toAffine.Point) (hT : T ≠ 0) (h_step_14262 : aux_sym_10735 T ≠ 0) (η : Γ₀) (hη : η < 1)
    (he : v (l * (aux_sym_10735 T)⁻¹ ^ 2) ≤ η) (hw : v (aux_decl_67 l * (aux_sym_10735 T)⁻¹) ≤ η) (i : ℕ) :
    (v (aux_sym_7793 T i - (i : aux_sym_1797) ^ 2) ≤ η ∧ (i • T ≠ 0 → aux_sym_10735 (i • T) ≠ 0)) ∧
      (v (aux_sym_7793 T (i + 1) - ((i + 1 : ℕ) : aux_sym_1797) ^ 2) ≤ η ∧
        ((i + 1) • T ≠ 0 → aux_sym_10735 ((i + 1) • T) ≠ 0)) := by
  have h2 : v (2 : aux_sym_1797) ≤ 1 := by exact_mod_cast aux_lem_11734 v 2
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using h_step_14262⟩⟩
    · rw [aux_lem_32596]; simp
    · rw [zero_add, aux_eq_lem_9635 T h_step_14262]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨aux_sym_6640, h_step_38114⟩⟩ := ih
    refine ⟨⟨aux_sym_6640, h_step_38114⟩, ?_⟩
    have hr1 : v (aux_sym_7793 T (k + 1)) ≤ 1 := by
      have : aux_sym_7793 T (k + 1) = (aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : aux_sym_1797) ^ 2) + ((k + 1 : ℕ) : aux_sym_1797) ^ 2 := by
        ring
      rw [this]
      exact v.map_add_le (aux_sym_6640.trans hη.le) (by rw [map_pow]; exact pow_le_one' (aux_lem_11734 v _) 2)
    have aux_sym_8036 : aux_sym_10735 ((k + 1) • T) * aux_sym_10735 T ≠ l := by
      intro h
      by_cases hx : aux_sym_10735 ((k + 1) • T) = 0
      · rw [hx, zero_mul] at h; exact hl h.symm
      · have h1 : l * (aux_sym_10735 T)⁻¹ ^ 2 * aux_sym_7793 T (k + 1) = 1 := by
          unfold aux_sym_7793
          have e : l * (aux_sym_10735 T)⁻¹ ^ 2 * (aux_sym_10735 T * (aux_sym_10735 ((k + 1) • T))⁻¹) =
              l / (aux_sym_10735 ((k + 1) • T) * aux_sym_10735 T) := by
            field_simp
            try ring
          rw [e, div_eq_one_iff_eq (mul_ne_zero hx h_step_14262)]
          exact h.symm
        have hlt : v (l * (aux_sym_10735 T)⁻¹ ^ 2 * aux_sym_7793 T (k + 1)) < 1 := by
          rw [v.map_mul]
          calc _ ≤ η * 1 := mul_le_mul' he hr1
            _ < 1 := by rwa [mul_one]
        rw [h1, v.map_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := aux_ne_zero_lem_492 l hl aux_sym_2961 ((k + 1) • T) T hT h_step_14262 h_step_38114 aux_sym_8036
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have h_step_13168 : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have h_step_4366 : aux_sym_7793 T (k + 1 + 1) + aux_sym_7793 T k =
        aux_sym_3201 (l * (aux_sym_10735 T)⁻¹ ^ 2) (aux_decl_67 l * (aux_sym_10735 T)⁻¹) (aux_sym_7793 T (k + 1)) := by
      unfold aux_sym_7793; rw [e2, h_step_13168]; exact hrec
    refine ⟨?_, by rw [e2]; exact nz⟩
    have hE := aux_lem_23429 v _ _ _ η hη he hw hr1
    have key : aux_sym_7793 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : aux_sym_1797) ^ 2 =
        (aux_sym_3201 (l * (aux_sym_10735 T)⁻¹ ^ 2) (aux_decl_67 l * (aux_sym_10735 T)⁻¹) (aux_sym_7793 T (k + 1)) - 2 * (1 + aux_sym_7793 T (k + 1))) +
          (2 * (aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : aux_sym_1797) ^ 2) - (aux_sym_7793 T k - (k : aux_sym_1797) ^ 2)) := by
      rw [← h_step_4366]; push_cast; ring
    rw [key]
    apply v.map_add_le hE
    apply v.map_sub_le _ hk
    rw [v.map_mul]
    calc v 2 * _ ≤ 1 * η := mul_le_mul' h2 aux_sym_6640
      _ = η := one_mul η

end

end aux_sym_8266.C.AuxNs4196

namespace aux_sym_8266.C

open WeierstrassCurve.Affine

theorem aux_lem_7645 : valuationDef_19 := by
  intro aux_sym_1797 _ _ _ Γ₀ _ v l hl aux_sym_2961 T n hn h_step_29166 hT
  by_cases h_step_14262 : aux_sym_10735 T = 0
  · rw [h_step_14262, v.map_zero, zero_mul]; exact zero_le'
  have hvx : v (aux_sym_10735 T) ≠ 0 := (Valuation.ne_zero_iff v).mpr h_step_14262
  have hinv : v (aux_sym_10735 T)⁻¹ = (v (aux_sym_10735 T))⁻¹ := map_inv₀ v _
  have hm1 : (1 : Γ₀) ≤ max 1 (v l) := le_max_left _ _
  by_cases hη : max 1 (v l) * v (aux_sym_10735 T)⁻¹ < 1
  · have hu : v (aux_sym_10735 T)⁻¹ ≤ max 1 (v l) * v (aux_sym_10735 T)⁻¹ := le_mul_of_one_le_left' hm1
    have hu1 : v (aux_sym_10735 T)⁻¹ ≤ 1 := hu.trans hη.le
    have he : v (l * (aux_sym_10735 T)⁻¹ ^ 2) ≤ max 1 (v l) * v (aux_sym_10735 T)⁻¹ := by
      rw [v.map_mul, map_pow, sq, ← mul_assoc]
      calc v l * v (aux_sym_10735 T)⁻¹ * v (aux_sym_10735 T)⁻¹ ≤ max 1 (v l) * v (aux_sym_10735 T)⁻¹ * 1 :=
            mul_le_mul' (mul_le_mul' (le_max_right _ _) le_rfl) hu1
        _ = _ := mul_one _
    have hw : v (aux_decl_67 l * (aux_sym_10735 T)⁻¹) ≤ max 1 (v l) * v (aux_sym_10735 T)⁻¹ := by
      rw [v.map_mul]
      apply mul_le_mul' _ le_rfl
      rw [aux_decl_67, v.map_neg]
      exact v.map_add _ _ |>.trans (by rw [v.map_one])
    obtain ⟨⟨h, -⟩, -⟩ := AuxNs4196.ne_zero_of_valuation_lem_27 v l hl aux_sym_2961 T hT h_step_14262 _ hη he hw n
    rw [AuxNs4196.aux_eq_zero_lem_1763 T n h_step_29166, zero_sub, v.map_neg, map_pow] at h
    calc v (aux_sym_10735 T) * v (n : aux_sym_1797) ^ 2 ≤ v (aux_sym_10735 T) * (max 1 (v l) * v (aux_sym_10735 T)⁻¹) := mul_le_mul' le_rfl h
      _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
  · push Not at hη
    have hx : v (aux_sym_10735 T) ≤ max 1 (v l) := by
      calc v (aux_sym_10735 T) = v (aux_sym_10735 T) * 1 := (mul_one _).symm
        _ ≤ v (aux_sym_10735 T) * (max 1 (v l) * v (aux_sym_10735 T)⁻¹) := mul_le_mul' le_rfl hη
        _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
    calc v (aux_sym_10735 T) * v (n : aux_sym_1797) ^ 2 ≤ max 1 (v l) * 1 :=
          mul_le_mul' hx (pow_le_one' (AuxNs4196.aux_lem_11734 v n) 2)
      _ = max 1 (v l) := mul_one _

end aux_sym_8266.C
