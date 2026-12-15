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

theorem norm_le_lem_910 (j : ℕ) : ‖((j : ℂ)) ^ 2‖ = (j : ℝ) ^ 2 := by
  rw [norm_pow, Complex.norm_natCast]

theorem norm_le_lem_84 (e w r : ℂ) (t R : ℝ) (hR : 2 ≤ R) (ht : 0 ≤ t) (hr : ‖r‖ ≤ R)
    (he : ‖e‖ ≤ t ^ 2) (hw : ‖w‖ ≤ 2 * t) (h_norm_le_hyp_128 : 15 * (t * R) ≤ 2) :
    ‖convex_measure_le_of_log_lem_6 e w r - 2 * (1 + r)‖ ≤ 15 * R * t := by
  have h_step_hyp_14068 : 0 ≤ R := by linarith
  have h_le_hyp_7280 : 0 ≤ t * R := mul_nonneg ht h_step_hyp_14068
  have hq : ‖e * r‖ ≤ t ^ 2 * R := by
    rw [norm_mul]; exact mul_le_mul he hr (norm_nonneg _) (by positivity)
  have core_arithmetic_eq_lem_1284 : t ≤ 1 / 15 := by nlinarith
  have norm_le_lem_540 : t ^ 2 * R ≤ 2 / 225 := by nlinarith
  have hq' : ‖e * r‖ ≤ 2 / 225 := hq.trans norm_le_lem_540
  have h_step_hyp_51816 : (9 / 10 : ℝ) ≤ ‖1 - e * r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (e * r)
    rw [norm_one] at this; linarith
  have coeff_ne_zero_of_val_lem : 1 - e * r ≠ 0 := by
    intro h; rw [h, norm_zero] at h_step_hyp_51816; norm_num at h_step_hyp_51816
  have eq : convex_measure_le_of_log_lem_6 e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold convex_measure_le_of_log_lem_6; field_simp; ring
  have h_step_hyp_62604 : ‖3 * (e * r) - (e * r) ^ 2‖ ≤ 4 * (t ^ 2 * R) := by
    calc ‖3 * (e * r) - (e * r) ^ 2‖ ≤ ‖3 * (e * r)‖ + ‖(e * r) ^ 2‖ := norm_sub_le _ _
      _ = 3 * ‖e * r‖ + ‖e * r‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
      _ ≤ 4 * (t ^ 2 * R) := by nlinarith [norm_nonneg (e * r)]
  have h1r : ‖1 + r‖ ≤ 1 + R := by
    calc ‖1 + r‖ ≤ ‖(1 : ℂ)‖ + ‖r‖ := norm_add_le _ _
      _ ≤ 1 + R := by rw [norm_one]; linarith
  have hN1 : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ ≤ 2 * (1 + R) * (4 * (t ^ 2 * R)) := by
    rw [norm_mul, norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left h1r (by norm_num)) h_step_hyp_62604 (norm_nonneg _)
      (by positivity)
  have hN2 : ‖4 * w * r‖ ≤ 4 * (2 * t) * R := by
    rw [norm_mul, norm_mul]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hr (norm_nonneg _)
      (by positivity)
  have h_step_hyp_47216 : 2 * (1 + R) * (4 * (t ^ 2 * R)) ≤ 8 / 5 * (t * R) := by
    have h1 : t * (1 + R) ≤ 1 / 5 := by nlinarith
    nlinarith
  have hN : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r‖ ≤ 48 / 5 * (t * R) := by
    calc _ ≤ ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ + ‖4 * w * r‖ := norm_add_le _ _
      _ ≤ 48 / 5 * (t * R) := by linarith
  rw [eq, norm_div, norm_pow]
  have hd : (81 / 100 : ℝ) ≤ ‖1 - e * r‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem norm_ne_zero_lem_64 (l : ℂ) (hl : l ≠ 0) (val_fld_1682 : l ≠ 1) (T : (CoreArithmeticNs2748 l).toAffine.Point) (hT : T ≠ 0)
    (h_step_hyp_16180 : wittSubspaceDef_1026 T ≠ 0) (n : ℕ) (η : ℝ) (h_lt_hyp_1032 : 0 ≤ η) (hK : 30 * (n : ℝ) ^ 2 * η ≤ 2)
    (he : ‖l * (wittSubspaceDef_1026 T)⁻¹ ^ 2‖ ≤ η ^ 2) (hw : ‖polynomial_rings_le_lem_2 l * (wittSubspaceDef_1026 T)⁻¹‖ ≤ 2 * η) (i : ℕ)
    (hi : i + 1 ≤ n) :
    (2 * ‖rho T i - (i : ℂ) ^ 2‖ ≤ (i : ℝ) * ((i : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        (i • T ≠ 0 → wittSubspaceDef_1026 (i • T) ≠ 0)) ∧
      (2 * ‖rho T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2‖ ≤
          ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        ((i + 1) • T ≠ 0 → wittSubspaceDef_1026 ((i + 1) • T) ≠ 0)) ∧
      ‖(rho T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2) - (rho T i - (i : ℂ) ^ 2)‖ ≤
        (i : ℝ) * (30 * (n : ℝ) ^ 2 * η) := by
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using h_step_hyp_16180⟩, ?_⟩
    · rw [matrix_linear_iff_lem_1244]; simp
    · rw [zero_add, abelian_heights_eq_zero_lem_150 T h_step_hyp_16180]; simp
    · rw [zero_add, abelian_heights_eq_zero_lem_150 T h_step_hyp_16180, matrix_linear_iff_lem_1244]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨schemes_curves_mem_lem_272, h_step_hyp_43172⟩, hd⟩ := ih (by omega)
    have hn1 : ((k + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have c1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have c2 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [c2] at hn1
    rw [c1] at schemes_curves_mem_lem_272
    have hK0 : 0 ≤ 30 * (n : ℝ) ^ 2 * η := by positivity
    have hR : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hrn : ‖rho T (k + 1)‖ ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 : ‖rho T (k + 1)‖ ≤
          ‖rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ + ‖((k + 1 : ℕ) : ℂ) ^ 2‖ := by
        calc ‖rho T (k + 1)‖ = ‖(rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) + ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
              rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [norm_le_lem_910, c1] at h1
      nlinarith [norm_nonneg (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)]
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
        have hlt : ‖l * (wittSubspaceDef_1026 T)⁻¹ ^ 2 * rho T (k + 1)‖ < 1 := by
          rw [norm_mul]
          calc _ ≤ η ^ 2 * (2 * (n : ℝ) ^ 2) := mul_le_mul he hrn (norm_nonneg _) (by positivity)
            _ < 1 := by nlinarith
        rw [h1, norm_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := abelian_heights_ne_zero_lem_160 l hl val_fld_1682 ((k + 1) • T) T hT h_step_hyp_16180 h_step_hyp_43172 coeff_ne_zero_of_val_lem
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have h_step_hyp_14926 : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have h_step_hyp_4952 : rho T (k + 1 + 1) + rho T k =
        convex_measure_le_of_log_lem_6 (l * (wittSubspaceDef_1026 T)⁻¹ ^ 2) (polynomial_rings_le_lem_2 l * (wittSubspaceDef_1026 T)⁻¹) (rho T (k + 1)) := by
      unfold rho; rw [e2, h_step_hyp_14926]; exact hrec
    have hE := norm_le_lem_84 (l * (wittSubspaceDef_1026 T)⁻¹ ^ 2) (polynomial_rings_le_lem_2 l * (wittSubspaceDef_1026 T)⁻¹) (rho T (k + 1)) η (2 * (n : ℝ) ^ 2)
      hR h_lt_hyp_1032 hrn he hw (by nlinarith)
    have key : (rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) =
        ((rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) - (rho T k - (k : ℂ) ^ 2)) +
          (convex_measure_le_of_log_lem_6 (l * (wittSubspaceDef_1026 T)⁻¹ ^ 2) (polynomial_rings_le_lem_2 l * (wittSubspaceDef_1026 T)⁻¹) (rho T (k + 1)) - 2 * (1 + rho T (k + 1))) := by
      rw [← h_step_hyp_4952]; push_cast; ring
    have hdiff : ‖(rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
        (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ ≤ ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by
      rw [key]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ (k : ℝ) * (30 * (n : ℝ) ^ 2 * η) + 15 * (2 * (n : ℝ) ^ 2) * η := add_le_add hd hE
        _ = ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by ring
    have h_eq_hyp_6180 : ‖rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2‖ ≤
        ‖(rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ +
          ‖rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
      calc _ = ‖((rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
            (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)) + (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ := by
              rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    refine ⟨⟨?_, h_step_hyp_43172⟩, ⟨?_, by rw [e2]; exact nz⟩, ?_⟩
    · rw [c1]; exact schemes_curves_mem_lem_272
    · rw [c2]; nlinarith
    · rw [c1]; exact hdiff

end

end AbelianHeightsNs446.C.AbelianHeightsNs342

namespace AbelianHeightsNs446.C

open WeierstrassCurve.Affine

theorem norm_eq_zero_lem_30 : IsNormNeZeroPred22 := by
  intro l hl val_fld_1682 T n hn h_le_hyp_8126 hT
  by_cases h_step_hyp_16180 : wittSubspaceDef_1026 T = 0
  · rw [h_step_hyp_16180, norm_zero]; positivity
  by_contra hcon
  have h_eventually_hyp_128 : 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ < ‖wittSubspaceDef_1026 T‖ := lt_of_not_ge hcon
  have hm1 : (1 : ℝ) ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  have hx0 : 0 < ‖wittSubspaceDef_1026 T‖ := norm_pos_iff.mpr h_step_hyp_16180
  have hu : ‖(wittSubspaceDef_1026 T)⁻¹‖ = ‖wittSubspaceDef_1026 T‖⁻¹ := norm_inv _
  have hu0 : 0 ≤ ‖(wittSubspaceDef_1026 T)⁻¹‖ := norm_nonneg _
  have h_lt_hyp_1032 : 0 ≤ max 1 ‖l‖ * ‖(wittSubspaceDef_1026 T)⁻¹‖ := by positivity
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(wittSubspaceDef_1026 T)⁻¹‖) ≤ 2 := by
    have e : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(wittSubspaceDef_1026 T)⁻¹‖) = (30 * (n : ℝ) ^ 2 * max 1 ‖l‖) / ‖wittSubspaceDef_1026 T‖ := by
      rw [hu]; field_simp
    rw [e, div_le_iff₀ hx0]
    nlinarith
  have he : ‖l * (wittSubspaceDef_1026 T)⁻¹ ^ 2‖ ≤ (max 1 ‖l‖ * ‖(wittSubspaceDef_1026 T)⁻¹‖) ^ 2 := by
    rw [norm_mul, norm_pow, mul_pow]
    have h1 : ‖l‖ ≤ max 1 ‖l‖ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hw : ‖polynomial_rings_le_lem_2 l * (wittSubspaceDef_1026 T)⁻¹‖ ≤ 2 * (max 1 ‖l‖ * ‖(wittSubspaceDef_1026 T)⁻¹‖) := by
    rw [norm_mul, polynomial_rings_le_lem_2, norm_neg]
    have h1 : ‖1 + l‖ ≤ 2 * max 1 ‖l‖ := by
      calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
        _ ≤ 2 * max 1 ‖l‖ := by rw [norm_one]; linarith
    calc ‖1 + l‖ * ‖(wittSubspaceDef_1026 T)⁻¹‖ ≤ 2 * max 1 ‖l‖ * ‖(wittSubspaceDef_1026 T)⁻¹‖ := mul_le_mul_of_nonneg_right h1 hu0
      _ = _ := by ring
  obtain ⟨-, ⟨h, -⟩, -⟩ := AbelianHeightsNs342.norm_ne_zero_lem_64 l hl val_fld_1682 T hT h_step_hyp_16180 n _ h_lt_hyp_1032 hK he hw (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn, AbelianHeightsNs342.abelian_heights_eq_zero_lem_198 T n h_le_hyp_8126, zero_sub, norm_neg,
    AbelianHeightsNs342.norm_le_lem_910] at h
  have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hK hnn
  nlinarith

end AbelianHeightsNs446.C
