module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticExists
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.CoreArithmetic.CurveReductionMono
public import Proofs.CoreArithmetic.CurveReductionMonoPart2
import all Proofs.CoreArithmetic.CurveReductionMonoPart2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement
open Arithmetic2.V.EffectiveForm

namespace Arithmetic2.CurveReduction

private theorem abelian_heights_le_lem_322 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g d : ℕ) :
    jump^[4] G (g + d) * G^[30] (g + d) * ((wittSubspaceDef_332 g).factorial + 1) ≤ jump^[6] G (g + d) := by
  have hH := hG.abs_le_lem_2052 5
  have h1 : jump^[4] G (g + d) ≤ (jump^[5] G)^[1] (g + d) := by
    rw [Function.iterate_one]
    exact hG.core_arithmetic_le_lem_5392 (k := 4) (le_refl _) (by norm_num)
  have h2 : G^[30] (g + d) ≤ (jump^[5] G)^[1] (g + d) := by
    have h0 : G^[30] (g + d) ≤ jump G (g + d) := hG.core_arithmetic_le_lem_386 (n := 30) (by norm_num) (le_refl _)
    rw [Function.iterate_one]
    exact hG.core_arithmetic_le_lem_5392 (k := 1) (h0.trans_eq (by rw [Function.iterate_one])) (by norm_num)
  have h3 := hH.combinatorics_graph_le_lem_26 (hH.core_arithmetic_le_lem_62 (core_arithmetic_le_lem_6068 hH (hH.core_arithmetic_le_lem_78 0 (Nat.le_add_right g d))))
  exact hG.core_arithmetic_le_lem_1664 (by norm_num) (hH.tensor_liouville_le_lem_8 (hH.up (hH.tensor_liouville_le_lem_8 h1 h2) (by norm_num)) h3)

theorem core_arithmetic_prop_lem_3960 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h : CoreArithmeticNs1590 G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    FinrankStruct112 g d (jump^[6] G (g + d) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', h_step_hyp_31768, h_eventually_hyp_156, hsize⟩ := prime_spectrum_ideal_log_le_lem (wittSubspaceDef_332 g) S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    matrix_linear_prop_of_prime_spectrum_finrank_lem hg F hd K L hgen S' fun l hl => hS l fun h => hl (h_step_hyp_31768 h)
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h.core_arithmetic_exists_lem_66 (X := SchemesCurvesNs262.mk F K L hd hgen x hx S' r) (i := 0) hG hg
    (Nat.le_add_right g d) (Nat.le_add_left d g) h_eventually_hyp_156 ⟨J, e, he⟩
  have matrix_linear_eq_lem_7668 : HasPlaneModel F K (8 * g - 8)
      ((jump^[4] G (g + d) : ℕ) * max 1 ((G^[30] (g + d) : ℕ) * conductorSize F S')) :=
    matrix_linear_eq_zero_lem_1192.toCoreArithmeticNs10.core_arithmetic_prop_lem_762 hG hg (Nat.le_add_right g d) (Nat.le_add_left d g)
  refine matrix_linear_eq_lem_7668.mono ?_
  have h1 := abelian_heights_le_of_prime_spectrum_lem_32 S'
  have h2 := abelian_heights_le_of_prime_spectrum_lem_32 S
  have hC : (1 : ℝ) ≤ (G^[30] (g + d) : ℕ) := by exact_mod_cast hG.matrix_linear_le_lem_14 (i := 29)
  have diff_on_diff_exists_lem_8 : 1 + Real.log (wittSubspaceDef_332 g).factorial ≤ (((wittSubspaceDef_332 g).factorial + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) (wittSubspaceDef_332 g).factorial)]
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hC h1)]
  calc ((jump^[4] G (g + d) : ℕ) : ℝ) * ((G^[30] (g + d) : ℕ) * conductorSize F S')
      ≤ (jump^[4] G (g + d) : ℕ) * ((G^[30] (g + d) : ℕ) *
          ((((wittSubspaceDef_332 g).factorial + 1 : ℕ) : ℝ) * conductorSize F S)) := by
        gcongr
        exact hsize.trans (mul_le_mul_of_nonneg_right diff_on_diff_exists_lem_8 (by linarith))
    _ = ((jump^[4] G (g + d) * G^[30] (g + d) * ((wittSubspaceDef_332 g).factorial + 1) : ℕ) : ℝ) * conductorSize F S := by
        push_cast
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (abelian_heights_le_lem_322 hG g d)) (by linarith)

end Arithmetic2.CurveReduction
