import Proofs.CoreArithmetic.CoreArithmeticDefsNsDefsTensorLiouvilleEq
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticTypeclass2

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780.CoreArithmeticCoreNs
open Arithmetic2.CoreArithmeticNs2070

variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

def abelianHeightsDef_396 (f f' : F) (r : Γ) : Prop := w (δ f - f') ≤ r

variable {w δ}

theorem mvpoly_poly_submodule_eq_zero_lem_2 (ap : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have a := ap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at a
  exact (Valuation.zero_iff w).1 (le_antisymm a zero_le')

theorem core_arithmetic_le_lem_3506 (f : F) (r : Γ) : abelianHeightsDef_396 w δ f (δ f) r := by
  simp only [abelianHeightsDef_396, sub_self, Valuation.map_zero]; exact zero_le'

theorem core_arithmetic_le_lem_2044 {f f' : F} {r r' : Γ} (h : abelianHeightsDef_396 w δ f f' r) (hr : r ≤ r') : abelianHeightsDef_396 w δ f f' r' := h.trans hr

theorem combinatorics_graph_eq_lem_2844 (ap : ConvexMeasureNs14 2 w δ) {f g f' g' : F} {r : Γ} (h1 : abelianHeightsDef_396 w δ f f' r) (h2 : abelianHeightsDef_396 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : abelianHeightsDef_396 w δ (f + g) (f' + g') r := by
  have a := ap.add f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f + g) - (f' + g') = (δ (f + g) - δ f - δ g) + (δ f - f') + (δ g - g') := by ring
  unfold abelianHeightsDef_396; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans ?_) h1)) h2)
  rcases le_total (w f) (w g) with h | h
  · rw [max_eq_right h]; exact hg
  · rw [max_eq_left h]; exact hf

theorem matrix_linear_ne_zero_lem_544 (ap : ConvexMeasureNs14 2 w δ) {f g f' g' : F} {r1 r2 r : Γ} (h1 : abelianHeightsDef_396 w δ f f' r1) (h2 : abelianHeightsDef_396 w δ g g' r2)
    (h : w 2 * (w f * w g) ≤ r) (hf : w f * r2 ≤ r) (hg : w g * r1 ≤ r) :
    abelianHeightsDef_396 w δ (f * g) (f * g' + g * f') r := by
  have a := ap.mul f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f * g) - (f * g' + g * f') =
      (δ (f * g) - f * δ g - g * δ f) + f * (δ g - g') + g * (δ f - f') := by ring
  unfold abelianHeightsDef_396; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans h) ?_)) ?_)
  · rw [w.map_mul]; exact (mul_le_mul_right h2 _).trans hf
  · rw [w.map_mul]; exact (mul_le_mul_right h1 _).trans hg

theorem core_arithmetic_prop_lem_3446 (ap : ConvexMeasureNs14 2 w δ) {f f' : F} {r : Γ} (h1 : abelianHeightsDef_396 w δ f f' r) (hf : w 2 * w f ≤ r) :
    abelianHeightsDef_396 w δ (-f) (-f') r := by
  have a := ap.add f (-f)
  rw [Nat.cast_ofNat, add_neg_cancel, mvpoly_poly_submodule_eq_zero_lem_2 ap, Valuation.map_neg, max_self] at a
  have e : δ (-f) - -f' = -(0 - δ f - δ (-f)) - (δ f - f') := by ring
  unfold abelianHeightsDef_396; rw [e]
  refine (w.map_sub _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]; exact a.trans hf

theorem mvpoly_poly_eq_lem_384 (ap : ConvexMeasureNs14 2 w δ) {f g f' g' : F} {r : Γ} (h1 : abelianHeightsDef_396 w δ f f' r) (h2 : abelianHeightsDef_396 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : abelianHeightsDef_396 w δ (f - g) (f' - g') r := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact combinatorics_graph_eq_lem_2844 ap h1 (core_arithmetic_prop_lem_3446 ap h2 hg) hf (by rwa [Valuation.map_neg])

theorem matrix_eq_lem_1230 {f g f' g' : F} {r : Γ} (h : abelianHeightsDef_396 w δ f f' r) (e : f = g) (e' : f' = g') : abelianHeightsDef_396 w δ g g' r := by
  subst e e'; exact h

section polynomial_rings_prop_of_finrank_lem
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem core_arithmetic_le_lem_6566 : μ ^ 2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_right' hμ
theorem core_arithmetic_le_lem_2660 : μ ^ 2 ≤ 1 := (core_arithmetic_le_lem_6566 hε hμ).trans hμ
theorem ValStruct62 : w 2 ≤ μ := hε.trans (core_arithmetic_le_lem_6566 hε hμ)

theorem core_arithmetic_le_lem_1002 (ap : ConvexMeasureNs14 2 w δ) {x b : F} (hx : w x ≤ 1) (hb : w b ≤ 1) (hxb : w (x - b) ≤ μ) :
    w (x ^ 4 - b ^ 4) ≤ μ ^ 2 ∧
      abelianHeightsDef_396 w δ (x ^ 4 - b ^ 4) (4 * x ^ 3 * δ x - 4 * b ^ 3 * δ b) (w 2 * μ ^ 2) := by
  have f1 := ValStruct62 hε hμ
  have f2 := core_arithmetic_le_lem_6566 hε hμ
  have e1 : ∀ y : F, w y ≤ 1 → w 2 * w y ≤ w 2 := fun y hy => mul_le_of_le_one_right' hy
  have h_step_hyp_3628 : w (x + b) ≤ μ := by
    rw [show x + b = (x - b) + 2 * b by ring]
    refine (w.map_add _ _).trans (max_le hxb ?_)
    rw [w.map_mul]; exact (mul_le_of_le_one_right' hb).trans f1
  have h_step_hyp_34732 : w (x * x + b * b) ≤ μ ^ 2 := by
    rw [show x * x + b * b = (x - b) * (x - b) + 2 * (x * b) by ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [w.map_mul, sq]; exact mul_le_mul' hxb hxb
    · rw [w.map_mul, w.map_mul]; exact (mul_le_of_le_one_right' (mul_le_one' hx hb)).trans hε
  have bQ : w ((x + b) * (x * x + b * b)) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' h_step_hyp_3628 h_step_hyp_34732).trans (mul_le_of_le_one_left' hμ)
  have IsConvexMeasureLtPred50 : w ((x - b) * ((x + b) * (x * x + b * b))) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' hxb bQ).trans (mul_le_of_le_one_left' hμ)
  have ex : x ^ 4 - b ^ 4 = (x - b) * ((x + b) * (x * x + b * b)) := by ring
  refine ⟨ex ▸ IsConvexMeasureLtPred50, ?_⟩
  have d1 : abelianHeightsDef_396 w δ (x - b) (δ x - δ b) (w 2) :=
    mvpoly_poly_eq_lem_384 ap (core_arithmetic_le_lem_3506 _ _) (core_arithmetic_le_lem_3506 _ _) (e1 _ hx) (e1 _ hb)
  have d2 : abelianHeightsDef_396 w δ (x + b) (δ x + δ b) (w 2) :=
    combinatorics_graph_eq_lem_2844 ap (core_arithmetic_le_lem_3506 _ _) (core_arithmetic_le_lem_3506 _ _) (e1 _ hx) (e1 _ hb)
  have core_arithmetic_eq_lem_17366 : ∀ y : F, w y ≤ 1 → abelianHeightsDef_396 w δ (y * y) (y * δ y + y * δ y) (w 2) := fun y hy =>
    matrix_linear_ne_zero_lem_544 ap (core_arithmetic_le_lem_3506 _ 0) (core_arithmetic_le_lem_3506 _ 0) (mul_le_of_le_one_right' (mul_le_one' hy hy))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have core_arithmetic_le_lem_3474 : abelianHeightsDef_396 w δ (x * x + b * b) ((x * δ x + x * δ x) + (b * δ b + b * δ b)) (w 2) :=
    combinatorics_graph_eq_lem_2844 ap (core_arithmetic_eq_lem_17366 x hx) (core_arithmetic_eq_lem_17366 b hb) (e1 _ (by rw [w.map_mul]; exact mul_le_one' hx hx))
      (e1 _ (by rw [w.map_mul]; exact mul_le_one' hb hb))
  have combinatorics_graph_eq_lem_3330 := matrix_linear_ne_zero_lem_544 ap d2 core_arithmetic_le_lem_3474 (r := w 2 * μ)
    (mul_le_mul_right ((mul_le_mul' h_step_hyp_3628 (h_step_hyp_34732.trans (core_arithmetic_le_lem_2660 hε hμ))).trans (mul_one μ).le) _)
    (by rw [mul_comm]; exact mul_le_mul_right h_step_hyp_3628 _)
    (by rw [mul_comm]; exact mul_le_mul_right (h_step_hyp_34732.trans f2) _)
  have matrix_eq_zero_lem_198 := matrix_linear_ne_zero_lem_544 ap d1 combinatorics_graph_eq_lem_3330 (r := w 2 * μ ^ 2)
    (mul_le_mul_right (by rw [← w.map_mul]; exact IsConvexMeasureLtPred50) _)
    ((mul_le_mul_left hxb _).trans (by rw [sq, mul_left_comm]))
    (by rw [mul_comm]; exact mul_le_mul_right bQ _)
  exact matrix_eq_lem_1230 matrix_eq_zero_lem_198 ex.symm (by ring)
end polynomial_rings_prop_of_finrank_lem

theorem schemes_curves_eq_zero_lem_148 (ap : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have a := ap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, Valuation.map_one] at a
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at a

section core
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem core_arithmetic_le_lem_6714 (ap : ConvexMeasureNs14 2 w δ) (h_le_hyp_11598 : (2 : F) ≠ 0) {b P P' coeffDef_30 h_step_hyp_17260 : F} (hb : w b ≤ 1)
    (IsConvexMeasureLtPred50 : w P ≤ μ ^ 2) (h_le_hyp_9602 : w P' ≤ μ ^ 2) (hP : abelianHeightsDef_396 w δ P coeffDef_30 (w 2 * μ ^ 2))
    (hP' : abelianHeightsDef_396 w δ P' h_step_hyp_17260 (w 2 * μ ^ 2)) (key : (P - P') * (P - P') + 2 * ((P - P' - 1) * P' + P * b ^ 4) = 0) :
    w ((P - P') * (coeffDef_30 - h_step_hyp_17260) + ((P - P' - 1) * h_step_hyp_17260 + P' * ((coeffDef_30 - h_step_hyp_17260) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * coeffDef_30)) +
      ((P - P' - 1) * P' + P * b ^ 4)) ≤ w 2 * μ ^ 2 := by
  have one := core_arithmetic_le_lem_2660 hε hμ
  have e1 : ∀ {y : F}, w y ≤ μ ^ 2 → w 2 * w y ≤ w 2 * μ ^ 2 := fun h => mul_le_mul_right h _
  have h_le_hyp_13346 : w 2 * μ ^ 2 ≤ w 2 := mul_le_of_le_one_right' one
  have IsConvexMeasureEqPred148 : abelianHeightsDef_396 w δ (P - P') (coeffDef_30 - h_step_hyp_17260) (w 2 * μ ^ 2) := mvpoly_poly_eq_lem_384 ap hP hP' (e1 IsConvexMeasureLtPred50) (e1 h_le_hyp_9602)
  have card_ne_zero_lem_14 : w (P - P') ≤ μ ^ 2 := (w.map_sub _ _).trans (max_le IsConvexMeasureLtPred50 h_le_hyp_9602)
  have h_step_hyp_61966 : abelianHeightsDef_396 w δ (P - P' - 1) ((coeffDef_30 - h_step_hyp_17260) - δ 1) (w 2) :=
    mvpoly_poly_eq_lem_384 ap (core_arithmetic_le_lem_2044 IsConvexMeasureEqPred148 h_le_hyp_13346) (core_arithmetic_le_lem_3506 1 _) (mul_le_of_le_one_right' (card_ne_zero_lem_14.trans one))
      (by rw [Valuation.map_one, mul_one])
  have h_le_hyp_2716 : w (P - P' - 1) ≤ 1 := (w.map_sub _ _).trans (max_le (card_ne_zero_lem_14.trans one) w.map_one.le)
  have dA : abelianHeightsDef_396 w δ ((P - P' - 1) * P') ((P - P' - 1) * h_step_hyp_17260 + P' * ((coeffDef_30 - h_step_hyp_17260) - δ 1)) (w 2 * μ ^ 2) :=
    matrix_linear_ne_zero_lem_544 ap h_step_hyp_61966 hP' (mul_le_mul_right ((mul_le_of_le_one_left' h_le_hyp_2716).trans h_le_hyp_9602) _)
      (mul_le_of_le_one_left' h_le_hyp_2716) (by rw [mul_comm]; exact e1 h_le_hyp_9602)
  have core_arithmetic_eq_lem_17366 : abelianHeightsDef_396 w δ (b * b) (b * δ b + b * δ b) (w 2) :=
    matrix_linear_ne_zero_lem_544 ap (core_arithmetic_le_lem_3506 _ 0) (core_arithmetic_le_lem_3506 _ 0) (mul_le_of_le_one_right' (mul_le_one' hb hb))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have matrix_det_ne_zero_of_lin_indep_lem_4 : w (b * b) ≤ 1 := by rw [w.map_mul]; exact mul_le_one' hb hb
  have witt_subspace_eq_lem_3180 := matrix_linear_ne_zero_lem_544 ap core_arithmetic_eq_lem_17366 core_arithmetic_eq_lem_17366 (mul_le_of_le_one_right' (mul_le_one' matrix_det_ne_zero_of_lin_indep_lem_4 matrix_det_ne_zero_of_lin_indep_lem_4))
    (mul_le_of_le_one_left' matrix_det_ne_zero_of_lin_indep_lem_4) (mul_le_of_le_one_left' matrix_det_ne_zero_of_lin_indep_lem_4)
  have core_arithmetic_le_lem_3474 : abelianHeightsDef_396 w δ (b ^ 4) (4 * b ^ 3 * δ b) (w 2) := matrix_eq_lem_1230 witt_subspace_eq_lem_3180 (by ring) (by ring)
  have h_step_hyp_54030 : w (b ^ 4) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hb 4
  have h_le_hyp_2858 : abelianHeightsDef_396 w δ (P * b ^ 4) (P * (4 * b ^ 3 * δ b) + b ^ 4 * coeffDef_30) (w 2 * μ ^ 2) :=
    matrix_linear_ne_zero_lem_544 ap hP core_arithmetic_le_lem_3474 (mul_le_mul_right ((mul_le_of_le_one_right' h_step_hyp_54030).trans IsConvexMeasureLtPred50) _)
      (by rw [mul_comm]; exact e1 IsConvexMeasureLtPred50) (mul_le_of_le_one_left' h_step_hyp_54030)
  have mvpoly_poly_card_le_lem_30 : w ((P - P' - 1) * P') ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_left' h_le_hyp_2716).trans h_le_hyp_9602
  have core_arithmetic_le_lem_3520 : w (P * b ^ 4) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_right' h_step_hyp_54030).trans IsConvexMeasureLtPred50
  have derivSumDef_2 := combinatorics_graph_eq_lem_2844 ap dA h_le_hyp_2858 (e1 mvpoly_poly_card_le_lem_30) (e1 core_arithmetic_le_lem_3520)
  have bG : w ((P - P' - 1) * P' + P * b ^ 4) ≤ μ ^ 2 := (w.map_add _ _).trans (max_le mvpoly_poly_card_le_lem_30 core_arithmetic_le_lem_3520)
  have h_eq_hyp_362 : (P - P') * (P - P') = -(2 * ((P - P' - 1) * P' + P * b ^ 4)) := by linear_combination key
  have h_step_hyp_48662 : w ((P - P') * (P - P')) = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := by
    rw [h_eq_hyp_362, Valuation.map_neg, w.map_mul]
  have h_step_hyp_9350 : abelianHeightsDef_396 w δ ((P - P') * (P - P')) ((P - P') * δ (P - P') + (P - P') * δ (P - P'))
      (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) :=
    matrix_linear_ne_zero_lem_544 ap (core_arithmetic_le_lem_3506 _ 0) (core_arithmetic_le_lem_3506 _ 0) (by rw [← w.map_mul, h_step_hyp_48662])
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have d2 : abelianHeightsDef_396 w δ 2 2 (w 2 * w 2) := by have := ap.prime; rw [Nat.cast_ofNat] at this; exact this
  have h_eq_hyp_8252 := matrix_linear_ne_zero_lem_544 ap d2 (core_arithmetic_le_lem_3506 ((P - P' - 1) * P' + P * b ^ 4) 0)
    (r := w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) le_rfl
    (by rw [mul_zero]; exact zero_le') (le_of_eq (by rw [mul_comm, mul_assoc]))
  have IsZmodEqPred32 := combinatorics_graph_eq_lem_2844 ap h_step_hyp_9350 h_eq_hyp_8252 (le_of_eq (by rw [h_step_hyp_48662])) (le_of_eq (by rw [w.map_mul]))
  unfold abelianHeightsDef_396 at IsZmodEqPred32
  rw [key, mvpoly_poly_submodule_eq_zero_lem_2 ap, zero_sub, Valuation.map_neg] at IsZmodEqPred32
  have hc : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_le_hyp_11598
  have hY : w ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) ≤
      w 2 * μ ^ 2 := by
    have e : (P - P') * δ (P - P') + (P - P') * δ (P - P') +
        (2 * δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4) * 2) =
        2 * ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) := by ring
    rw [e, w.map_mul] at IsZmodEqPred32
    calc _ = (w 2)⁻¹ * (w 2 * _) := (inv_mul_cancel_left₀ hc _).symm
      _ ≤ (w 2)⁻¹ * (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) := mul_le_mul_right IsZmodEqPred32 _
      _ = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := inv_mul_cancel_left₀ hc _
      _ ≤ w 2 * μ ^ 2 := e1 bG
  have e : (P - P') * (coeffDef_30 - h_step_hyp_17260) + ((P - P' - 1) * h_step_hyp_17260 + P' * ((coeffDef_30 - h_step_hyp_17260) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * coeffDef_30)) +
      ((P - P' - 1) * P' + P * b ^ 4) =
      ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) -
      (P - P') * (δ (P - P') - (coeffDef_30 - h_step_hyp_17260)) -
      (δ ((P - P' - 1) * P' + P * b ^ 4) - ((P - P' - 1) * h_step_hyp_17260 + P' * ((coeffDef_30 - h_step_hyp_17260) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * coeffDef_30))) := by
    ring
  rw [e]
  refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le hY ?_)) derivSumDef_2)
  rw [w.map_mul]; exact (mul_le_of_le_one_left' (card_ne_zero_lem_14.trans one)).trans IsConvexMeasureEqPred148
end core

theorem core_arithmetic_lt_lem_134 (q : ℝ) (n m : ℕ) (h : q * n = m) : Arithmetic2.ArtinGaloisNs780.convex_measure_le_lem_54 q ^ n = (1 / 2) ^ m := by
  rw [Arithmetic2.ArtinGaloisNs780.convex_measure_le_lem_54, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem core_arithmetic_ne_zero_lem_606 (q : ℝ) : 0 < Arithmetic2.ArtinGaloisNs780.convex_measure_le_lem_54 q := Real.rpow_pos_of_pos two_pos _

section star
open Arithmetic2.ArtinGaloisNs780 Arithmetic2.ArtinGaloisNs780.CoreArithmeticDefsNs
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem core_arithmetic_le_lem_5982 (ap : ConvexMeasureNs14 2 w δ) (h_le_hyp_11598 : (2 : F) ≠ 0) {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1) {a : Fin 4 → F}
    (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (one : a 3 = 1) (ne : ∀ i, a i ≠ 0) (le : ∀ i, w (a i) ≤ 1)
    (h1 : w (sum_eq_lem_636 a) ≤ μ) (h_eq_hyp_8490 : w (schemesCurvesDef_700 a) ≤ μ) : w (complexAnalyticDef_42 a ^ 2 / 2 - complexAnalyticDef_2 δ a) ≤ w 2 * μ ^ 2 := by
  have witt_subspace_eq_lem_2668 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by rw [one] at eq; simpa using eq
  obtain ⟨IsConvexMeasureLtPred50, coeffDef_30⟩ := core_arithmetic_le_lem_1002 hε hμ ap (le 0) (le 1) h_eq_hyp_8490
  obtain ⟨h_le_hyp_9602, h_step_hyp_17260⟩ := core_arithmetic_le_lem_1002 hε hμ ap (le 2) w.map_one.le h1
  have core := core_arithmetic_le_lem_6714 hε hμ ap h_le_hyp_11598 (le 1) IsConvexMeasureLtPred50 h_le_hyp_9602 coeffDef_30 h_step_hyp_17260 (by linear_combination witt_subspace_eq_lem_2668)
  have hh' : complexAnalyticDef_2 δ a = 4 * (a 0 ^ 7 * δ (a 0) + 1 ^ 7 * δ 1 - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
    have n0 := ne 0; have n1 := ne 1; have polynomial_rings_not_lem_24 := ne 2
    simp only [CoreArithmeticDefsNs.complexAnalyticDef_2, CoreArithmeticDefsNs.tensor_liouville_eq_lem, one]
    field_simp
  have h_eq_hyp_5550 : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h_le_hyp_11598
  set P := a 0 ^ 4 - a 1 ^ 4
  set P' := a 2 ^ 4 - 1 ^ 4
  have e : complexAnalyticDef_42 a ^ 2 / 2 - complexAnalyticDef_2 δ a = -(((P - P') * ((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) -
      (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) + ((P - P' - 1) * (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1) +
      P' * (((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) - (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) - δ 1) +
      (P * (4 * a 1 ^ 3 * δ (a 1)) + a 1 ^ 4 * (4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)))) +
      ((P - P' - 1) * P' + P * a 1 ^ 4)) - 3 * δ 1 * P') := by
    rw [hh', complexAnalyticDef_42]
    simp only [P, P']
    linear_combination (2 : F)⁻¹ * witt_subspace_eq_lem_2668 - ((a 0 ^ 4 - a 1 ^ 4 - (a 2 ^ 4 - 1 ^ 4) - 1) * (a 2 ^ 4 - 1 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4) * h_eq_hyp_5550
  rw [e, Valuation.map_neg]
  refine (w.map_sub _ _).trans (max_le core ?_)
  have complexAnalyticDef_128 : w (3 : F) ≤ 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]
    exact (w.map_add _ _).trans (max_le w.map_one.le ((hε.trans (core_arithmetic_le_lem_2660 hε hμ))))
  rw [w.map_mul, w.map_mul]
  calc w 3 * w (δ 1) * w P' ≤ 1 * w 2 * μ ^ 2 := mul_le_mul' (mul_le_mul' complexAnalyticDef_128 (schemes_curves_eq_zero_lem_148 ap)) h_le_hyp_9602
    _ = w 2 * μ ^ 2 := by rw [one_mul]

theorem core_arithmetic_le_of_norm_lem_6 {D : Derivation K F F} {a : Fin 4 → F} {la : K} (S : CoreArithmeticNs212 2 K F D) (hw : S.polynomial_rings_lt_lem_158 ∈ PolynomialRingsNs106 K (a 1))
    (hs : ConvexMeasureNs30 D a la) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (hμ : convex_measure_le_lem_54 (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (sum_eq_lem_636 a) μ) (h_eq_hyp_8490 : Le K (a 1) (schemesCurvesDef_700 a) μ)
    (c : K) (hc : μ ≤ ‖c‖) :
    S.polynomial_rings_lt_lem_158 (complexAnalyticDef_42 a ^ 2 / 2 - complexAnalyticDef_2 S.δ0 a) ≤ S.polynomial_rings_lt_lem_158 (ι (2 * c ^ 2)) := by
  have nm := hw.1
  have core_arithmetic_le_lem_2850 : ι 2 = (2 : F) := map_ofNat ι 2
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    rw [← core_arithmetic_le_lem_2850]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have le : ∀ i, S.polynomial_rings_lt_lem_158 (a i) ≤ 1 := fun i => by
    have := (hs.le i i).1 _ hw 1 (by rw [norm_one])
    rwa [map_one, Valuation.map_one] at this
  have core_arithmetic_le_lem_2090 : (1 / 2 : ℝ) ≤ μ ^ 4 := by
    have := pow_le_pow_left₀ (core_arithmetic_ne_zero_lem_606 _).le hμ 4
    rwa [core_arithmetic_lt_lem_134 _ 4 1 (by norm_num), pow_one] at this
  have m0 : 0 ≤ μ := (core_arithmetic_ne_zero_lem_606 _).le.trans hμ
  rcases le_or_gt ‖c‖ 1 with c1 | c1
  ·
    have h_step_hyp_56068 : S.polynomial_rings_lt_lem_158 (ι c) ≤ 1 := by
      have := (nm c 1).2 (by rw [norm_one]; exact c1); rwa [map_one, Valuation.map_one] at this
    have h_le_hyp_12444 : S.polynomial_rings_lt_lem_158 2 ≤ S.polynomial_rings_lt_lem_158 (ι c) ^ 2 := by
      rw [← core_arithmetic_le_lem_2850, ← Valuation.map_pow, ← map_pow]
      refine (nm 2 (c ^ 2)).2 ?_
      rw [h2, norm_pow]
      have : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) c1 (by norm_num)
      have : μ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ m0 hc 4
      linarith
    have := core_arithmetic_le_lem_5982 S.matrix_linear_eq_lem_1908 h_le_hyp_11598 h_le_hyp_12444 h_step_hyp_56068 hs.IsSubmoduleMatrixMatrixIffPred.eq hs.one hs.IsSubmoduleMatrixMatrixIffPred.ne le (h1 _ hw c hc) (h_eq_hyp_8490 _ hw c hc)
    rwa [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow, core_arithmetic_le_lem_2850]
  ·
    have h_le_hyp_11038 : S.polynomial_rings_lt_lem_158 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← core_arithmetic_le_lem_2850]
      have := (nm 2 1).2 (by rw [h2, norm_one]; norm_num)
      rwa [map_one, Valuation.map_one] at this
    have s1 : S.polynomial_rings_lt_lem_158 (sum_eq_lem_636 a) ≤ 1 := (S.polynomial_rings_lt_lem_158.map_sub _ _).trans (max_le (le 2) S.polynomial_rings_lt_lem_158.map_one.le)
    have s1' : S.polynomial_rings_lt_lem_158 (schemesCurvesDef_700 a) ≤ 1 := (S.polynomial_rings_lt_lem_158.map_sub _ _).trans (max_le (le 0) (le 1))
    have := core_arithmetic_le_lem_5982 S.matrix_linear_eq_lem_1908 h_le_hyp_11598 h_le_hyp_11038 le_rfl hs.IsSubmoduleMatrixMatrixIffPred.eq hs.one hs.IsSubmoduleMatrixMatrixIffPred.ne le s1 s1'
    refine this.trans ?_
    rw [one_pow, mul_one, map_mul, Valuation.map_mul, core_arithmetic_le_lem_2850]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow, Valuation.map_pow]
    refine one_le_pow_of_one_le' ?_ 2
    have := (nm 1 c).2 (by rw [norm_one]; exact c1.le)
    rwa [map_one, Valuation.map_one] at this
end star

section coreArithmeticDef_2274
open Arithmetic2.ArtinGaloisNs780 Arithmetic2.ArtinGaloisNs780.CoreArithmeticDefsNs
variable {K : Type} [NormedField K] [Algebra K F]

theorem core_arithmetic_eq_lem_17896 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3 = 4 * a 3 * (-D (a 0) * δ (a 1) * a 2 + D (a 0) * δ (a 2) * a 1 + D (a 1) * δ (a 0) * a 2 -
      D (a 1) * δ (a 2) * a 0 - D (a 2) * δ (a 0) * a 1 + D (a 2) * δ (a 1) * a 0) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2
  show a 0 * a 1 * a 2 * a 3 * (4 * CoreArithmeticDefsNs.matrix_linear_exists_lem_284 D δ a 0 2 1 2) = _
  simp only [CoreArithmeticDefsNs.matrix_linear_exists_lem_284, CoreArithmeticDefsNs.tensor_liouville_eq_lem, CoreArithmeticDefsNs.matrixDef_2]
  field_simp
  ring

theorem core_arithmetic_eq_lem_23498 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1 = -4 * a 1 * (-D (a 0) * δ (a 2) * a 3 + D (a 0) * δ (a 3) * a 2 + D (a 2) * δ (a 0) * a 3 -
      D (a 2) * δ (a 3) * a 0 - D (a 3) * δ (a 0) * a 2 + D (a 3) * δ (a 2) * a 0) := by
  have h0 := n 0; have h2 := n 2; have h3 := n 3
  show a 0 * a 1 * a 2 * a 3 * (4 * CoreArithmeticDefsNs.matrix_linear_exists_lem_284 D δ a 2 3 0 3) = _
  simp only [CoreArithmeticDefsNs.matrix_linear_exists_lem_284, CoreArithmeticDefsNs.tensor_liouville_eq_lem, CoreArithmeticDefsNs.matrixDef_2]
  field_simp
  ring

theorem matrix_linear_eq_lem_14054 (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    CoreArithmeticDefsNs.complexAnalyticDef_2 δ a = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  simp only [CoreArithmeticDefsNs.complexAnalyticDef_2, CoreArithmeticDefsNs.tensor_liouville_eq_lem]
  field_simp

theorem core_arithmetic_eq_lem_16620 {D : Derivation K F F} {a : Fin 4 → F} (hs : ArtinGaloisNs1284.CoreArithmeticOneNs D a) (δ : F → F) :
    CoreArithmeticDefsNs.complexAnalyticDef_2 δ a * mvpoly_poly_coeff_ne_zero_lem D a 2 0 = a 1 ^ 7 * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3 / a 3 - a 3 ^ 7 * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1 / a 1 := by
  have n := hs.ne
  have h1 := n 1; have h3 := n 3
  by_cases c2 : (2 : F) = 0
  · have combinatoricsGraphDef_634 : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [core_arithmetic_eq_lem_17896 D δ n, core_arithmetic_eq_lem_23498 D δ    n, matrix_linear_eq_lem_14054 δ n, combinatoricsGraphDef_634]; simp
  have tot_deg_eq_of_mvpoly_poly_lem_16 := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at tot_deg_eq_of_mvpoly_poly_lem_16
  have matrix_linear_prop_lem_1058 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  have S : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ matrix_linear_prop_lem_1058; linear_combination tot_deg_eq_of_mvpoly_poly_lem_16
  rw [div_sub_div _ _ h3 h1, eq_div_iff (mul_ne_zero h3 h1), core_arithmetic_eq_lem_17896 D δ n, core_arithmetic_eq_lem_23498 D δ n, matrix_linear_eq_lem_14054 δ n, mvpoly_poly_coeff_ne_zero_lem]
  linear_combination (4 * a 1 * a 3 * (D (a 0) * δ (a 2) - D (a 2) * δ (a 0))) * hs.eq +
    (4 * a 1 * a 3 * (δ (a 0) * a 2 - δ (a 2) * a 0)) * S
end coreArithmeticDef_2274

section prodDef_108
open Arithmetic2.ArtinGaloisNs780 Arithmetic2.ArtinGaloisNs780.CoreArithmeticDefsNs
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem core_arithmetic_eq_lem_19532 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) (i : Fin 4) :
    CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a i = 4 * a i * ![
      δ (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + δ (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 3 1 + δ (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 1 2,
      δ (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + δ (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 3 0 + δ (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 0 2,
      δ (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 3 1 + δ (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 0 3 + δ (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 1 0,
      δ (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 1 + δ (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 0 2 + δ (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 1 0] i := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  fin_cases i
  · show a 0 * a 1 * a 2 * a 3 * (4 * CoreArithmeticDefsNs.matrix_linear_exists_lem_284 D δ a 2 3 1 3) = _
    simp only [CoreArithmeticDefsNs.matrix_linear_exists_lem_284, CoreArithmeticDefsNs.tensor_liouville_eq_lem, CoreArithmeticDefsNs.matrixDef_2, mvpoly_poly_coeff_ne_zero_lem]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * CoreArithmeticDefsNs.matrix_linear_exists_lem_284 D δ a 2 3 0 3) = _
    simp only [CoreArithmeticDefsNs.matrix_linear_exists_lem_284, CoreArithmeticDefsNs.tensor_liouville_eq_lem, CoreArithmeticDefsNs.matrixDef_2, mvpoly_poly_coeff_ne_zero_lem]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * CoreArithmeticDefsNs.matrix_linear_exists_lem_284 D δ a 0 1 1 3) = _
    simp only [CoreArithmeticDefsNs.matrix_linear_exists_lem_284, CoreArithmeticDefsNs.tensor_liouville_eq_lem, CoreArithmeticDefsNs.matrixDef_2, mvpoly_poly_coeff_ne_zero_lem]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * CoreArithmeticDefsNs.matrix_linear_exists_lem_284 D δ a 0 2 1 2) = _
    simp only [CoreArithmeticDefsNs.matrix_linear_exists_lem_284, CoreArithmeticDefsNs.tensor_liouville_eq_lem, CoreArithmeticDefsNs.matrixDef_2, mvpoly_poly_coeff_ne_zero_lem]; field_simp; simp; ring

theorem core_arithmetic_le_lem_2030 {x e1 e2 matrix_linear_eq_lem_9940 p1 p2 core_arithmetic_ne_zero_lem_70 : F} {r s : Γ} (hx : w x ≤ 1) (h1 : w e1 ≤ r) (h2 : w e2 ≤ r) (h3 : w matrix_linear_eq_lem_9940 ≤ r)
    (witt_subspace_eq_lem_336 : w p1 ≤ s) (core_arithmetic_exists_lem_182 : w p2 ≤ s) (matrix_linear_ne_zero_lem_334 : w core_arithmetic_ne_zero_lem_70 ≤ s) :
    w (4 * x * (e1 * p1 + e2 * p2 + matrix_linear_eq_lem_9940 * core_arithmetic_ne_zero_lem_70)) ≤ w 4 * (r * s) := by
  have t : ∀ {e p : F}, w e ≤ r → w p ≤ s → w (e * p) ≤ r * s := fun he hp => by
    rw [w.map_mul]; exact mul_le_mul' he hp
  rw [w.map_mul, w.map_mul]
  refine mul_le_mul' (mul_le_of_le_one_right' hx) ?_
  exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (t h1 witt_subspace_eq_lem_336) (t h2 core_arithmetic_exists_lem_182))) (t h3 matrix_linear_ne_zero_lem_334))

theorem sum_eq_of_has_deriv_lem {D : Derivation K F F} {a : Fin 4 → F} (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (c2 : (2 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have tot_deg_eq_of_mvpoly_poly_lem_16 := congrArg D eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at tot_deg_eq_of_mvpoly_poly_lem_16
  have matrix_linear_prop_lem_1058 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  apply mul_left_cancel₀ matrix_linear_prop_lem_1058; linear_combination tot_deg_eq_of_mvpoly_poly_lem_16

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem core_arithmetic_le_lem_2368 (S : CoreArithmeticNs212 2 K F D) (hw : S.polynomial_rings_lt_lem_158 ∈ PolynomialRingsNs106 K (a 1)) (hs : ConvexMeasureNs30 D a la) (i : Fin 4) :
    S.polynomial_rings_lt_lem_158 (a i) ≤ 1 := by
  have := (hs.le i i).1 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem core_arithmetic_ne_zero_lem_494 (hs : ConvexMeasureNs30 D a la) (i j : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D a i j = ι la * polynomialRingsDef_1072 D a la j i := by
  have : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  rw [polynomialRingsDef_1072]; field_simp

theorem core_arithmetic_le_lem_2312 (S : CoreArithmeticNs212 2 K F D) (hw : S.polynomial_rings_lt_lem_158 ∈ PolynomialRingsNs106 K (a 1)) (hs : ConvexMeasureNs30 D a la) (i j : Fin 4) :
    S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ S.polynomial_rings_lt_lem_158 (ι la) := by
  rw [core_arithmetic_ne_zero_lem_494 hs, S.polynomial_rings_lt_lem_158.map_mul]
  refine mul_le_of_le_one_right' ?_
  have := (hs.le j i).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem core_arithmetic_le_lem_3946 (S : CoreArithmeticNs212 2 K F D) (hw : S.polynomial_rings_lt_lem_158 ∈ PolynomialRingsNs106 K (a 1)) (hs : ConvexMeasureNs30 D a la) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (CoreArithmeticDefsNs.complexAnalyticDef_2 (S.δ d) a - CoreArithmeticDefsNs.complexAnalyticDef_2 S.δ0 a) ≤ S.polynomial_rings_lt_lem_158 (ι 8) := by
  have n := hs.IsSubmoduleMatrixMatrixIffPred.ne
  rw [matrix_linear_eq_lem_14054 _ n, matrix_linear_eq_lem_14054 _ n, map_ofNat]
  by_cases c2 : (2 : F) = 0
  · have combinatoricsGraphDef_634 : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [combinatoricsGraphDef_634]; simp
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have ArtinGaloisNs818 := sum_eq_of_has_deriv_lem (D := D) hs.IsSubmoduleMatrixMatrixIffPred.eq c2
  set E : Fin 4 → F := fun k => S.δ d (a k) - S.δ0 (a k) - φ * D (a k)
  have e : 4 * (a 0 ^ 7 * S.δ d (a 0) + a 3 ^ 7 * S.δ d (a 3) - a 1 ^ 7 * S.δ d (a 1) - a 2 ^ 7 * S.δ d (a 2)) -
      4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) - a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) =
      4 * (a 0 ^ 7 * E 0 + a 3 ^ 7 * E 3 - a 1 ^ 7 * E 1 - a 2 ^ 7 * E 2) := by
    simp only [E]; linear_combination (4 * φ) * ArtinGaloisNs818
  rw [e]
  have le := core_arithmetic_le_lem_2368 S hw hs
  have t : ∀ k, S.polynomial_rings_lt_lem_158 (a k ^ 7 * E k) ≤ S.polynomial_rings_lt_lem_158 2 := fun k => by
    rw [S.polynomial_rings_lt_lem_158.map_mul, Valuation.map_pow]
    calc S.polynomial_rings_lt_lem_158 (a k) ^ 7 * S.polynomial_rings_lt_lem_158 (E k) ≤ 1 * S.polynomial_rings_lt_lem_158 2 :=
          mul_le_mul' (pow_le_one' (le k) 7) ((hφ _).trans (mul_le_of_le_one_right' (le k)))
      _ = S.polynomial_rings_lt_lem_158 2 := one_mul _
  rw [show (8 : F) = 4 * 2 by norm_num, S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_mul]
  refine mul_le_mul_right ?_ _
  exact (S.polynomial_rings_lt_lem_158.map_sub _ _).trans (max_le ((S.polynomial_rings_lt_lem_158.map_sub _ _).trans (max_le ((S.polynomial_rings_lt_lem_158.map_add _ _).trans
    (max_le (t 0) (t 3))) (t 1))) (t 2))

theorem core_arithmetic_le_lem_1880 (S : CoreArithmeticNs212 2 K F D) (hw : S.polynomial_rings_lt_lem_158 ∈ PolynomialRingsNs106 K (a 1)) (hs : ConvexMeasureNs30 D a la) (d : S.Dir) (i : Fin 4) :
    S.polynomial_rings_lt_lem_158 (CoreArithmeticDefsNs.polynomial_rings_eq_lem D (S.δ d) a i - CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a i) ≤ S.polynomial_rings_lt_lem_158 (ι (8 * la)) := by
  have n := hs.IsSubmoduleMatrixMatrixIffPred.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have le := core_arithmetic_le_lem_2368 S hw hs
  have hE : ∀ k, S.polynomial_rings_lt_lem_158 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.polynomial_rings_lt_lem_158 2 := fun k =>
    (hφ _).trans (mul_le_of_le_one_right' (le k))
  have P := core_arithmetic_le_lem_2312 S hw hs
  rw [core_arithmetic_eq_lem_19532 D _ n, core_arithmetic_eq_lem_19532 D _ n, map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, S.polynomial_rings_lt_lem_158.map_mul,
    S.polynomial_rings_lt_lem_158.map_mul]
  fin_cases i
  · have e : 4 * a 0 * (S.δ d (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + S.δ d (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 3 1 + S.δ d (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 1 2) -
        4 * a 0 * (S.δ0 (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + S.δ0 (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 3 1 + S.δ0 (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 1 2) =
        4 * a 0 * ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * mvpoly_poly_coeff_ne_zero_lem D a 3 1 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * mvpoly_poly_coeff_ne_zero_lem D a 1 2) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [e]
    exact (core_arithmetic_le_lem_2030 (le 0) (hE 1) (hE 2) (hE 3) (P 2 3) (P 3 1) (P 1 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 1 * (S.δ d (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + S.δ d (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 3 0 + S.δ d (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 0 2) -
        4 * a 1 * (S.δ0 (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + S.δ0 (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 3 0 + S.δ0 (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 0 2) =
        4 * a 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * mvpoly_poly_coeff_ne_zero_lem D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * mvpoly_poly_coeff_ne_zero_lem D a 0 2) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; rw [e]
    exact (core_arithmetic_le_lem_2030 (le 1) (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 2 * (S.δ d (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 3 1 + S.δ d (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 0 3 + S.δ d (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 1 0) -
        4 * a 2 * (S.δ0 (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 3 1 + S.δ0 (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 0 3 + S.δ0 (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 1 0) =
        4 * a 2 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * mvpoly_poly_coeff_ne_zero_lem D a 3 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * mvpoly_poly_coeff_ne_zero_lem D a 0 3 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * mvpoly_poly_coeff_ne_zero_lem D a 1 0) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (core_arithmetic_le_lem_2030 (le 2) (hE 0) (hE 1) (hE 3) (P 3 1) (P 0 3) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 3 * (S.δ d (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 1 + S.δ d (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 0 2 + S.δ d (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 1 0) -
        4 * a 3 * (S.δ0 (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 1 + S.δ0 (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 0 2 + S.δ0 (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 1 0) =
        4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * mvpoly_poly_coeff_ne_zero_lem D a 2 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * mvpoly_poly_coeff_ne_zero_lem D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * mvpoly_poly_coeff_ne_zero_lem D a 1 0) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (core_arithmetic_le_lem_2030 (le 3) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
end prodDef_108

section ring
open Arithmetic2.ArtinGaloisNs780 Arithmetic2.ArtinGaloisNs780.CoreArithmeticDefsNs Arithmetic2.ArtinGaloisNs304
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem core_arithmetic_mem_lem_292 (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R)
    (ha : ∀ i, a i ∈ R ∧ (a i)⁻¹ ∈ R) (i : Fin 4) : CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a i ∈ R ∧ CoreArithmeticDefsNs.complexAnalyticDef_2 δ a ∈ R := by
  have hep : ∀ i, CoreArithmeticDefsNs.tensor_liouville_eq_lem δ a i ∈ R := fun i => by
    rw [CoreArithmeticDefsNs.tensor_liouville_eq_lem, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).2 (ha i).2
  have hdl : ∀ i, CoreArithmeticDefsNs.matrixDef_2 D a i ∈ R := fun i => by
    rw [CoreArithmeticDefsNs.matrixDef_2, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).1 (ha i).2
  have hb : ∀ i j k l, CoreArithmeticDefsNs.matrix_linear_exists_lem_284 D δ a i j k l ∈ R := fun i j k l =>
    R.sub_mem (R.mul_mem (R.sub_mem (hep i) (hep j)) (R.sub_mem (hdl k) (hdl l)))
      (R.mul_mem (R.sub_mem (hep k) (hep l)) (R.sub_mem (hdl i) (hdl j)))
  have h4 : (4 : F) ∈ R := by have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this
  have hX : a 0 * a 1 * a 2 * a 3 ∈ R :=
    R.mul_mem (R.mul_mem (R.mul_mem (ha 0).1 (ha 1).1) (ha 2).1) (ha 3).1
  refine ⟨R.mul_mem hX (R.mul_mem h4 ?_), ?_⟩
  · fin_cases i
    · exact hb 2 3 1 3
    · exact hb 2 3 0 3
    · exact hb 0 1 1 3
    · exact hb 0 2 1 2
  · have t : ∀ k, a k ^ 8 * CoreArithmeticDefsNs.tensor_liouville_eq_lem δ a k ∈ R := fun k => R.mul_mem (R.pow_mem (ha k).1 8) (hep k)
    exact R.mul_mem h4 (R.sub_mem (R.sub_mem (R.add_mem (t 0) (t 3)) (t 1)) (t 2))

theorem core_arithmetic_mem_lem_514 (h : ConvexMeasureNs30 D a la) (i : Fin 4) : a i ∈ CoreArithmeticNs912 K (a 1) 1 := fun u hu => by
  have := h.IsConvexMeasureIffPred18 u hu 3 1 (by decide)
  rw [h.one, Valuation.map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)

theorem core_arithmetic_exists_lem_404 (h : ConvexMeasureNs30 D a la) (i j : Fin 4) : polynomialRingsDef_1072 D a la i j ∈ CoreArithmeticNs912 K (a 1) 2 := CoreArithmeticNs912.core_arithmetic_eq_lem_300 (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.IsSubmoduleMatrixMatrixIffPred.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using core_arithmetic_mem_lem_514 h i u hu
  have e : mvpoly_poly_coeff_ne_zero_lem D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [mvpoly_poly_coeff_ne_zero_lem, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la

theorem core_arithmetic_le_lem_4992 (hs : ConvexMeasureNs30 D a la) (δ : F → F) (u : Valuation F Γ) (hu : Place K u) (hδ : ∀ g, u (δ g) ≤ u g) :
    u (CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 ∧
      u (CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1 / a 1) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
  have n := hs.IsSubmoduleMatrixMatrixIffPred.ne
  have matrixLinearDef_96 : ∀ k, u (a k) ≤ max 1 (u (a 1)) := fun k => by simpa using core_arithmetic_mem_lem_514 hs k u hu
  have core_arithmetic_le_lem_1128 : ∀ k, u (δ (a k)) ≤ max 1 (u (a 1)) := fun k => (hδ _).trans (matrixLinearDef_96 k)
  have up : ∀ i j, u (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ u (ι la) * max 1 (u (a 1)) ^ 2 := fun i j => by
    rw [core_arithmetic_ne_zero_lem_494 hs, u.map_mul]; exact mul_le_mul_right (core_arithmetic_exists_lem_404 hs j i u hu) _
  have u4 : u 4 ≤ 1 := by
    have := CoreArithmeticNs912.c (K := K) (t := a 1) (4 : K) u hu; rwa [map_ofNat, pow_zero] at this
  have fin : u 4 * (max 1 (u (a 1)) * (u (ι la) * max 1 (u (a 1)) ^ 2)) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
    refine (mul_le_of_le_one_left' u4).trans (le_of_eq ?_)
    rw [mul_left_comm, ← pow_succ']
  constructor
  · have abelian_heights_eq_lem_2914 : CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3 = 4 * a 3 * (δ (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 1 + δ (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 0 2 + δ (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 1 0) :=
      core_arithmetic_eq_lem_19532 D δ n 3
    rw [abelian_heights_eq_lem_2914]
    refine (core_arithmetic_le_lem_2030 (by rw [hs.one, u.map_one]) (core_arithmetic_le_lem_1128 0) (core_arithmetic_le_lem_1128 1) (core_arithmetic_le_lem_1128 2) (up 2 1) (up 0 2) (up 1 0)).trans fin
  · have m1 : CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1 = 4 * a 1 * (δ (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + δ (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 3 0 + δ (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 0 2) :=
      core_arithmetic_eq_lem_19532 D δ n 1
    have e : CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1 / a 1 = 4 * 1 * (δ (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + δ (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 3 0 + δ (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 0 2) := by
      rw [m1, eq_comm, eq_div_iff (n 1)]; ring
    rw [e]
    exact (core_arithmetic_le_lem_2030 u.map_one.le (core_arithmetic_le_lem_1128 0) (core_arithmetic_le_lem_1128 2) (core_arithmetic_le_lem_1128 3) (up 2 3) (up 3 0) (up 0 2)).trans fin
end ring

section lastc
open Arithmetic2.ArtinGaloisNs780 Arithmetic2.ArtinGaloisNs780.CoreArithmeticDefsNs
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem norm_exists_lem_62 {w : Valuation F Γ} (nm : FinPlaceDetStruct K w) {c c' : K} (h : ‖c‖ < ‖c'‖) : w (ι c) < w (ι c') :=
  (lt_iff_lt_of_le_iff_le (nm c' c)).2 h

theorem core_arithmetic_le_lem_1650 [IsAlgClosed K] (S : CoreArithmeticNs212 2 K F D) (hw : S.polynomial_rings_lt_lem_158 ∈ PolynomialRingsNs106 K (a 1)) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (m0 : 0 ≤ μ) {g : F} (hg : Le K (a 1) g μ) : ∃ c : K, S.polynomial_rings_lt_lem_158 g ≤ S.polynomial_rings_lt_lem_158 (ι c) ∧ ‖c‖ ≤ μ := by
  obtain ⟨c, hc⟩ := S.scale g
  refine ⟨c, hc.le, ?_⟩
  by_contra b
  rw [not_le] at b
  have c0 : 0 < ‖c‖ := m0.trans_lt b
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := combinatorics_graph_eq_lem_6382 h2 ((div_lt_one c0).2 b)
  have := hg _ hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ c0).1 u1)
  rw [hc] at this
  have := (hw.1 _ _).1 this
  rw [norm_mul] at this
  nlinarith [norm_nonneg u]

theorem IsCoreArithmeticExistsPred22 (c1 c2 : K) : ∃ c : K, ‖c1‖ ≤ ‖c‖ ∧ ‖c2‖ ≤ ‖c‖ ∧ (c = c1 ∨ c = c2) := by
  rcases le_total ‖c1‖ ‖c2‖ with h | h
  · exact ⟨c2, h, le_rfl, Or.inr rfl⟩
  · exact ⟨c1, le_rfl, h, Or.inl rfl⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_14 [IsAlgClosed K] (S : CoreArithmeticNs212 2 K F D) (hw : S.polynomial_rings_lt_lem_158 ∈ PolynomialRingsNs106 K (a 1)) (hs : ConvexMeasureNs30 D a la)
    (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : convex_measure_le_lem_54 (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (sum_eq_lem_636 a) μ)
    (h_eq_hyp_8490 : Le K (a 1) (schemesCurvesDef_700 a) μ) {κ π : K} (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) (sumDef_200 core_arithmetic_le_lem_1694 : F) :
    S.polynomial_rings_lt_lem_158 ((ι κ * complexAnalyticDef_42 a ^ 2 * polynomialRingsDef_1072 D a la 0 2 / 2 - a 1 ^ 7 * sumDef_200 - core_arithmetic_le_lem_1694) / ι π -
      a 1 ^ 7 * ((ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 3 / ι la - sumDef_200) / ι π) -
      (-(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 1) / (a 1 * ι la) - core_arithmetic_le_lem_1694) / ι π) < 1 := by
  have nm := hw.1
  have n := hs.IsSubmoduleMatrixMatrixIffPred.ne
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have m0 : 0 ≤ μ := (core_arithmetic_ne_zero_lem_606 _).le.trans hμ
  have coreArithmeticDef_2274 := core_arithmetic_eq_lem_16620 hs.IsSubmoduleMatrixMatrixIffPred S.δ0
  have h_step_hyp_38602 : CoreArithmeticDefsNs.complexAnalyticDef_2 S.δ0 a * polynomialRingsDef_1072 D a la 0 2 =
      a 1 ^ 7 * CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 3 / ι la - CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 1 / (a 1 * ι la) := by
    calc CoreArithmeticDefsNs.complexAnalyticDef_2 S.δ0 a * polynomialRingsDef_1072 D a la 0 2 = CoreArithmeticDefsNs.complexAnalyticDef_2 S.δ0 a * mvpoly_poly_coeff_ne_zero_lem D a 2 0 / ι la := by rw [polynomialRingsDef_1072, mul_div_assoc]
      _ = (a 1 ^ 7 * CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 3 / a 3 - a 3 ^ 7 * CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 1 / a 1)           / ι la := by rw [coreArithmeticDef_2274]
      _ = _ := by rw [hs.one]; ring
  have e : (ι κ * complexAnalyticDef_42 a ^ 2 * polynomialRingsDef_1072 D a la 0 2 / 2 - a 1 ^ 7 * sumDef_200 - core_arithmetic_le_lem_1694) / ι π -
      a 1 ^ 7 * ((ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 3 / ι la - sumDef_200) / ι π) -
      (-(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 1) / (a 1 * ι la) - core_arithmetic_le_lem_1694) / ι π =
      ι κ * polynomialRingsDef_1072 D a la 0 2 * (complexAnalyticDef_42 a ^ 2 / 2 - CoreArithmeticDefsNs.complexAnalyticDef_2 S.δ0 a) / ι π := by
    linear_combination (ι κ / ι π) * h_step_hyp_38602
  rw [e]
  obtain ⟨c1, s1, n1⟩ := core_arithmetic_le_lem_1650 S hw h2 m0 h1
  obtain ⟨c2, s2, polynomial_rings_not_lem_24⟩ := core_arithmetic_le_lem_1650 S hw h2 m0 h_eq_hyp_8490
  obtain ⟨matrix_linear_eq_lem_12938, hc3⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 4)
  have convexMeasureDef_106 : ‖matrix_linear_eq_lem_12938‖ ^ 4 = 1 / 2 := by rw [← norm_pow, hc3, h2]
  obtain ⟨combinatoricsGraphDef_634, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_2942⟩ := IsCoreArithmeticExistsPred22 c1 c2
  obtain ⟨c, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, o⟩ := IsCoreArithmeticExistsPred22 combinatoricsGraphDef_634 matrix_linear_eq_lem_12938
  have val_fld_852 : ‖c‖ ≤ μ := by
    rcases o with rfl | rfl
    · rcases core_arithmetic_le_lem_2942 with rfl | rfl <;> assumption
    · have : convex_measure_le_lem_54 (1 / 4) = ‖c‖ := by
        refine (pow_left_inj₀ (core_arithmetic_ne_zero_lem_606 _).le (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
        rw [core_arithmetic_lt_lem_134 _ 4 1 (by norm_num), convexMeasureDef_106, pow_one]
      exact this ▸ hμ
  have h_eq_hyp_2988 : ‖c‖ ≤ 1 := val_fld_852.trans hμ1
  have abelianHeightsDef_260 : S.polynomial_rings_lt_lem_158 (ι c) ≤ 1 := by
    have := (nm c 1).2 (by rw [norm_one]; exact h_eq_hyp_2988); rwa [map_one, Valuation.map_one] at this
  have core_arithmetic_le_lem_2850 : ι 2 = (2 : F) := map_ofNat ι 2
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    rw [← core_arithmetic_le_lem_2850]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have h_le_hyp_12444 : S.polynomial_rings_lt_lem_158 2 ≤ S.polynomial_rings_lt_lem_158 (ι c) ^ 2 := by
    rw [← core_arithmetic_le_lem_2850, ← Valuation.map_pow, ← map_pow]
    refine (nm 2 (c ^ 2)).2 ?_
    rw [h2, norm_pow, ← convexMeasureDef_106]
    have a1 : ‖matrix_linear_eq_lem_12938‖ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) core_arithmetic_le_lem_2090 4
    have a2 : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) h_eq_hyp_2988 (by norm_num)
    linarith
  have polynomialRingsDef_692 : S.polynomial_rings_lt_lem_158 (sum_eq_lem_636 a) ≤ S.polynomial_rings_lt_lem_158 (ι c) := s1.trans ((nm _ _).2 (l1.trans core_arithmetic_le_lem_1308))
  have artin_galois_le_lem_2234 : S.polynomial_rings_lt_lem_158 (schemesCurvesDef_700 a) ≤ S.polynomial_rings_lt_lem_158 (ι c) := s2.trans ((nm _ _).2 (sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308))
  have H := core_arithmetic_le_lem_5982 S.matrix_linear_eq_lem_1908 h_le_hyp_11598 h_le_hyp_12444 abelianHeightsDef_260 hs.IsSubmoduleMatrixMatrixIffPred.eq hs.one n (core_arithmetic_le_lem_2368 S hw hs) polynomialRingsDef_692 artin_galois_le_lem_2234
  have witt_subspace_eq_lem_336 : S.polynomial_rings_lt_lem_158 (polynomialRingsDef_1072 D a la 0 2) ≤ 1 := by
    have := (hs.le 0 2).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have lt : S.polynomial_rings_lt_lem_158 (ι (κ * (2 * c ^ 2))) < S.polynomial_rings_lt_lem_158 (ι π) := by
    refine norm_exists_lem_62 nm (lt_of_le_of_lt ?_ hκ)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, ← mul_assoc, mul_comm ‖κ‖]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) val_fld_852 2)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((S.polynomial_rings_lt_lem_158.ne_zero_iff).2 hpi))]
  refine lt_of_le_of_lt ?_ lt
  rw [S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_mul, map_mul, S.polynomial_rings_lt_lem_158.map_mul, map_mul, map_pow, S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_pow, core_arithmetic_le_lem_2850]
  exact mul_le_mul' (mul_le_of_le_one_right' witt_subspace_eq_lem_336) H
end lastc

section h_step_hyp_22040
open Arithmetic2.ArtinGaloisNs780 Arithmetic2.ArtinGaloisNs780.CoreArithmeticDefsNs
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem core_arithmetic_le_lem_6078 (S : CoreArithmeticNs212 2 K F D) (hs : ConvexMeasureNs30 D a la) (W : Γ) (hW : 1 ≤ W) (ha : ∀ i, S.polynomial_rings_lt_lem_158 (a i) ≤ W)
    (hp : ∀ i j, S.polynomial_rings_lt_lem_158 (polynomialRingsDef_1072 D a la i j) ≤ W ^ 2) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (CoreArithmeticDefsNs.polynomial_rings_eq_lem D (S.δ d) a 3 - CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 3) ≤ S.polynomial_rings_lt_lem_158 (ι (8 * la)) * W ^ 3 ∧
      S.polynomial_rings_lt_lem_158 (CoreArithmeticDefsNs.polynomial_rings_eq_lem D (S.δ d) a 1 / a 1 - CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 1 / a 1) ≤ S.polynomial_rings_lt_lem_158 (ι (8 * la)) * W ^ 3 := by
  have n := hs.IsSubmoduleMatrixMatrixIffPred.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hE : ∀ k, S.polynomial_rings_lt_lem_158 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.polynomial_rings_lt_lem_158 2 * W := fun k =>
    (hφ _).trans (mul_le_mul_right (ha k) _)
  have P : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ S.polynomial_rings_lt_lem_158 (ι la) * W ^ 2 := fun i j => by
    rw [core_arithmetic_ne_zero_lem_494 hs, S.polynomial_rings_lt_lem_158.map_mul]; exact mul_le_mul_right (hp j i) _
  have fin : S.polynomial_rings_lt_lem_158 4 * (S.polynomial_rings_lt_lem_158 2 * W * (S.polynomial_rings_lt_lem_158 (ι la) * W ^ 2)) = S.polynomial_rings_lt_lem_158 (ι (8 * la)) * W ^ 3 := by
    rw [map_mul ι, map_ofNat ι 8, show (8 : F) = 4 * 2 by norm_num, S.polynomial_rings_lt_lem_158.map_mul, S.polynomial_rings_lt_lem_158.map_mul, pow_succ' W 2]
    ac_rfl
  constructor
  · have h_step_hyp_12570 : CoreArithmeticDefsNs.polynomial_rings_eq_lem D (S.δ d) a 3 = 4 * a 3 * (S.δ d (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 1 + S.δ d (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 0 2 +
        S.δ d (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 1 0) := core_arithmetic_eq_lem_19532 D _ n 3
    have h_step_hyp_20540 : CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 3 = 4 * a 3 * (S.δ0 (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 1 + S.δ0 (a 1) * mvpoly_poly_coeff_ne_zero_lem D a 0 2 +
        S.δ0 (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 1 0) := core_arithmetic_eq_lem_19532 D _ n 3
    have e : CoreArithmeticDefsNs.polynomial_rings_eq_lem D (S.δ d) a 3 - CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 3 = 4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * mvpoly_poly_coeff_ne_zero_lem D a 2 1 +
        (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * mvpoly_poly_coeff_ne_zero_lem D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * mvpoly_poly_coeff_ne_zero_lem D a 1 0) := by
      rw [h_step_hyp_12570, h_step_hyp_20540]; simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    rw [e, ← fin]
    exact core_arithmetic_le_lem_2030 (by rw [hs.one, Valuation.map_one]) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)
  · have val_fld_2680 : CoreArithmeticDefsNs.polynomial_rings_eq_lem D (S.δ d) a 1 = 4 * a 1 * (S.δ d (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + S.δ d (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 3 0 +
        S.δ d (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 0 2) := core_arithmetic_eq_lem_19532 D _ n 1
    have val_fld_5118 : CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 1 = 4 * a 1 * (S.δ0 (a 0) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 + S.δ0 (a 2) * mvpoly_poly_coeff_ne_zero_lem D a 3 0 +
        S.δ0 (a 3) * mvpoly_poly_coeff_ne_zero_lem D a 0 2) := core_arithmetic_eq_lem_19532 D _ n 1
    have e : CoreArithmeticDefsNs.polynomial_rings_eq_lem D (S.δ d) a 1 / a 1 - CoreArithmeticDefsNs.polynomial_rings_eq_lem D S.δ0 a 1 / a 1 = 4 * 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 +
        (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * mvpoly_poly_coeff_ne_zero_lem D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * mvpoly_poly_coeff_ne_zero_lem D a 0 2) := by
      rw [val_fld_2680, val_fld_5118, ← sub_div, div_eq_iff (n 1)]; simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    rw [e, ← fin]
    exact core_arithmetic_le_lem_2030 S.polynomial_rings_lt_lem_158.map_one.le (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)
end h_step_hyp_22040

end Arithmetic2.ArtinGaloisNs780.CoreArithmeticCoreNs
