module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiMatrixLinearExistsPart2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticMatrix
import Proofs.CoreArithmetic.CoreArithmeticNs384CoreArithmeticEqPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open CoreArithmeticNs384
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : TensorLiouvilleTellNs A) (n : ℕ)
  {δ h R : ℝ}

theorem core_arithmetic_le_lem_5738 (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (tensorLiouvilleDef_144 c n δ h).sum_mem_of_ideal_lem_10 ≤ δ + h + c.sum_mem_of_ideal_lem_10 := by
  have : 0 ≤ c.sum_mem_of_ideal_lem_10 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun v => ?_) (by linarith)
  rcases v with (_ | _) | ⟨p, v⟩
  iterate 2 (simp [tensorLiouvilleDef_144, euclid_sqrt_norm_eq_lem hh]; linarith)
  · have : ‖c.d v‖ ≤ c.sum_mem_of_ideal_lem_10 := le_ciSup (f := fun v => ‖c.d v‖) (Finite.bddAbove_range _) v
    have := norm_sub_le (c.d v) !₂[0, δ]
    simp [tensorLiouvilleDef_144, euclid_sqrt_norm_eq_lem hδ] at *; linarith

theorem core_arithmetic_ne_zero_lem_528 (hc : ∃ ω, c.T ω ≠ 0) {u : TensorLiouvilleTellNs A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (mvpoly_poly_eq_lem_28 s (tensorLiouvilleDef_144 c n δ h) u).T ≠ 0 :=
  convex_measure_ne_zero_lem_108 n 0 0 hc hu

private theorem log_card_exists_lem (hR : c.sum_mem_of_ideal_lem_10 ≤ R) :
    Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) := by
  have := (Real.iSup_nonneg fun _ => norm_nonneg _).trans hR
  have := Real.log_nonneg (x := n + 1) (by simp)
  gcongr
  linarith [Real.pi_le_four]

theorem log_card_le_lem_32 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (tensorLiouvilleDef_144 c n δ h).wittSubspaceDef_534 F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((mvpoly_poly_eq_lem_28 (δ + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F + (δ + h) * Real.log (Fintype.card A)) := by
  have hu : ∃ ω, ((TensorLiouvilleTellNs.polynomialRingsDef_20 A).shift !₂[0, δ]).T ω ≠ 0 := core_arithmetic_exists_lem_1190
  have h1 := CoreArithmeticNs3752.combinatorics_graph_eq_lem_92 F (coreArithmeticDef_102 0 (tensorLiouvilleDef_144 c n δ h) _) (convex_measure_ne_zero_lem_108 n 0 0 hc core_arithmetic_exists_lem_1190) !₂[0, δ]
  have h2 := log_le_lem_1232 F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h3 := convex_measure_le_lem_716 F n (δ + h) hc hu
  rw [convex_measure_eq_lem_2936] at h1
  rw [dist_eq_norm, show (!₂[0, δ + h] : EuclideanPlaneR2) - !₂[0, δ] = !₂[0, h] by
    ext i; fin_cases i <;> simp, euclid_sqrt_norm_eq_lem hh] at h2
  rw [show coreArithmeticDef_102 (δ + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) ((TensorLiouvilleTellNs.polynomialRingsDef_20 A).shift !₂[0, δ]) =
      (coreArithmeticDef_102 h (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).shift !₂[0, δ] from tensor_liouville_eq_lem_584 (coreArithmeticDef_102 h _ _) (by
        funext v; rcases v with v | v <;> ext i <;> fin_cases i <;>
          simp [coreArithmeticDef_102, core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.polynomialRingsDef_20, TensorLiouvilleTellNs.shift, Sum.elim, add_comm]) rfl rfl,
    CoreArithmeticNs3752.combinatorics_graph_eq_lem_92 F _ (tensor_liouville_ne_zero_lem h core_arithmetic_exists_lem_1190), log_card_eq_lem_50 F hh, ← log_card_eq_lem_18] at h3
  unfold TensorLiouvilleTellNs.wittSubspaceDef_534
  linarith [log_card_eq_lem_18 F 0 (tensorLiouvilleDef_144 c n δ h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)]

open Classical in
theorem log_card_le_lem_132 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.sum_mem_of_ideal_lem_10 ≤ R) :
    (poly_exists_lem_16 (δ + h) (fun _ : Unit => TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : Fin (n + 1) => TensorLiouvilleTellNs.polynomialRingsDef_20 A)
        (fun i : Fin (n + 1) => TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => if p = i then TensorLiouvilleTellNs.polynomialRingsDef_20 A else c)
        fun _ _ => 1).IsMatrixDetNeZeroPred8 F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (mvpoly_poly_eq_lem_28 δ (tensorLiouvilleDef_144 c n δ h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).IsMatrixDetNeZeroPred8 F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have h2 := log_le_lem_1232 F n (δ + h) !₂[0, δ] hc core_arithmetic_exists_lem_1190 0
  rw [dist_zero_right, euclid_sqrt_norm_eq_lem hδ] at h2
  rw [log_card_eq_lem_18, abs_eq_lem_770]
  linarith [log_card_le_lem_98 F n (δ + h) hc hR, log_card_exists_lem c n hR]

theorem log_card_le_lem_186 (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.sum_mem_of_ideal_lem_10 ≤ R) :
    (mvpoly_poly_eq_lem_28 δ (tensorLiouvilleDef_144 c n δ h) (c.tensorLiouvilleDef_6 (h / (δ + h)))).IsMatrixDetNeZeroPred8 F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) *
          ((n + 1) * ((mvpoly_poly_eq_lem_28 (δ + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F + (δ + h) * Real.log (Fintype.card A)) +
            7 * R * Real.log (n + 1)) +
      δ / (δ + h) *
          (n * ((mvpoly_poly_eq_lem_28 (δ + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) c).IsMatrixDetNeZeroPred8 F + (δ + h) * Real.log (Fintype.card A)) +
            ((mvpoly_poly_eq_lem_28 (δ + h) (TensorLiouvilleTellNs.polynomialRingsDef_20 A) (c.tensorLiouvilleDef_6 0)).IsMatrixDetNeZeroPred8 F +
              (δ + h) * Real.log (Fintype.card A))) := by
  have hl : δ + h ≠ 0 := by linarith
  have hs : 0 ≤ h / (δ + h) := by positivity
  have ht : 0 ≤ δ / (δ + h) := by positivity
  have h2 := convex_measure_le_lem_3942 F n (δ + h) hc hs ht (by field_simp <;> ring)
  rw [show δ / (δ + h) * (δ + h) = δ by field_simp] at h2
  simp only [log_card_eq_lem_18, abs_eq_lem_770]
  linarith [mul_le_mul_of_nonneg_left (log_card_exists_lem c n hR) hs,
    mul_le_mul_of_nonneg_left (log_le_lem_724 F n (δ + h) hc hR) hs,
    mul_le_mul_of_nonneg_left (convex_measure_le_lem_716 F n (δ + h) hc (u := c.tensorLiouvilleDef_6 0) hc) ht]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
