module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiMatrixLinearExists
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiExpLe656
import Proofs.CoreArithmetic.CoreArithmeticNs384CoreArithmeticEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open CoreArithmeticNs384
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : TensorLiouvilleTellNs A) (n : ℕ) {δ h R : ℝ}

theorem core_arithmetic_le_lem_5738 (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (tensorLiouvilleDef_144 c n δ h).sum_mem_of_ideal_lem_10 ≤ δ + h + c.sum_mem_of_ideal_lem_10 := by
  have h0 := c.norm_le_lem_1004
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (euclid_sqrt_norm_eq_lem hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.norm_le_lem_1134 p.2, euclid_sqrt_norm_eq_lem hδ]

theorem core_arithmetic_ne_zero_lem_528 (hc : ∃ ω, c.T ω ≠ 0) {u : TensorLiouvilleTellNs A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (mvpoly_poly_eq_lem_28 s (tensorLiouvilleDef_144 c n δ h) u).T ≠ 0 := convex_measure_ne_zero_lem_108 n 0 0 hc hu

private theorem log_card_exists_lem (hR : c.sum_mem_of_ideal_lem_10 ≤ R) : Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.norm_le_lem_1004.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))

theorem log_card_le_lem_32 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (tensorLiouvilleDef_144 c n δ h).wittSubspaceDef_534 F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((mvpoly_poly_eq_lem_28 (δ + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F + (δ + h) * Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu : ∃ ω, ((TensorLiouvilleTellNs.polynomialRingsDef_20 A).shift !₂[0, δ]).T ω ≠ 0 := core_arithmetic_exists_lem_1190
  have hd : dist (!₂[0, δ + h] : EuclideanPlaneR2) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← tensor_liouville_lt_lem_36, add_sub_cancel_left, euclid_sqrt_norm_eq_lem hh]
  have h_eq_hyp_6054 : coreArithmeticDef_102 (δ + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) ((TensorLiouvilleTellNs.polynomialRingsDef_20 A).shift !₂[0, δ]) =
      (coreArithmeticDef_102 h (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).shift !₂[0, δ] := by
    refine tensor_liouville_eq_lem_584 (coreArithmeticDef_102 h (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0 : EuclideanPlaneR2) + !₂[0, δ + h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, tensor_liouville_lt_lem_36, add_comm h]
    · rfl
  have h₀ := log_card_eq_lem_18 F 0 (tensorLiouvilleDef_144 c n δ h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)
  have h₁ := log_le_lem_1232 F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h₂ := convex_measure_le_lem_716 F n (δ + h) hc hu
  have coeff_ne_zero_of_val_lem : (coreArithmeticDef_102 0 (tensorLiouvilleDef_144 c n δ h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).T ≠ 0 := convex_measure_ne_zero_lem_108 n 0 0 hc core_arithmetic_exists_lem_1190
  rw [← convex_measure_eq_lem_2936, CoreArithmeticNs3752.combinatorics_graph_eq_lem_92 F _ coeff_ne_zero_of_val_lem, hd] at h₁
  rw [h_eq_hyp_6054, CoreArithmeticNs3752.combinatorics_graph_eq_lem_92 F _ (tensor_liouville_ne_zero_lem h core_arithmetic_exists_lem_1190), log_card_eq_lem_50 F hh] at h₂
  rw [log_card_eq_lem_18, TensorLiouvilleTellNs.wittSubspaceDef_534]
  linarith

open Classical in
theorem log_card_le_lem_132 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.sum_mem_of_ideal_lem_10 ≤ R) :
    (poly_exists_lem_16 (δ + h) (fun _ : Unit => TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : Fin (n + 1) => TensorLiouvilleTellNs.polynomialRingsDef_20 A)
        (fun i : Fin (n + 1) => TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => if p = i then TensorLiouvilleTellNs.polynomialRingsDef_20 A else c) fun _ _ => 1).IsMatrixDetNeZeroPred8 F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (mvpoly_poly_eq_lem_28 δ (tensorLiouvilleDef_144 c n δ h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).IsMatrixDetNeZeroPred8 F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have _ := hh
  have h₁ := log_card_le_lem_98 F n (δ + h) hc hR
  have h₂ := log_le_lem_1232 F n (δ + h) !₂[0, δ] hc core_arithmetic_exists_lem_1190 0
  rw [dist_zero_right, euclid_sqrt_norm_eq_lem hδ] at h₂
  rw [log_card_eq_lem_18, abs_eq_lem_770]
  refine h₁.trans ?_
  linarith [log_card_exists_lem c n hR]

theorem log_card_le_lem_186 (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.sum_mem_of_ideal_lem_10 ≤ R) :
    (mvpoly_poly_eq_lem_28 δ (tensorLiouvilleDef_144 c n δ h) (c.tensorLiouvilleDef_6 (h / (δ + h)))).IsMatrixDetNeZeroPred8 F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) * ((n + 1) * ((mvpoly_poly_eq_lem_28 (δ + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F + (δ + h) * Real.log (Fintype.card A)) +
        7 * R * Real.log (n + 1)) +
      δ / (δ + h) * (n * ((mvpoly_poly_eq_lem_28 (δ + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F + (δ + h) * Real.log (Fintype.card A)) +
        ((mvpoly_poly_eq_lem_28 (δ + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (c.tensorLiouvilleDef_6 0)).IsMatrixDetNeZeroPred8 F + (δ + h) * Real.log (Fintype.card A))) := by
  have hl : 0 < δ + h := add_pos_of_pos_of_nonneg hδ hh
  have hs : 0 ≤ h / (δ + h) := div_nonneg hh hl.le
  have ht : 0 ≤ δ / (δ + h) := div_nonneg hδ.le hl.le
  have h₁ := convex_measure_le_lem_3942 F n (δ + h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (log_le_lem_724 F n (δ + h) hc hR).trans (add_le_add_right (log_card_exists_lem c n hR) _)
  have hB := (convex_measure_le_lem_716 F n (δ + h) (u := c.tensorLiouvilleDef_6 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [log_card_eq_lem_18, log_card_eq_lem_18, log_card_eq_lem_18, abs_eq_lem_770]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))

end PlacedTensorLiouville.LiouvilleMeasureExtraction
