import Proofs.CombinatoricsGraph.UMatrixEq926
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
local instance (priority := 500) PureShimuraBounds.CoreArithmeticNs3752.val_fld_2350 {Sₜ h_step_hyp_20562} {h_step_hyp_7032 : Type} {h_step_hyp_61862 : h_step_hyp_7032 → ℝ} {n : h_step_hyp_7032 → ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => delta% PureShimura.CoreArithmeticNs3740.U.e2 (n h_step_hyp_11930)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => PureShimura.CoreArithmeticNs3740.U.e2 (n h_step_hyp_11930)) h_step_hyp_20562 := h_step_hyp_44006
local instance (priority := 500) PureShimuraBounds.CoreArithmeticNs3752.val_fld_4930 {Sₜ h_step_hyp_20562} {h_step_hyp_7032 : Type} {h_step_hyp_61862 : h_step_hyp_7032 → ℝ} {n : h_step_hyp_7032 → ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => delta% PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 (n h_step_hyp_11930)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 (n h_step_hyp_11930)) h_step_hyp_20562 := h_step_hyp_44006
local instance PureShimuraBounds.CoreArithmeticNs3752.val_fld_6726 {Sₜ h_step_hyp_20562} {n : ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (delta% PureShimura.CoreArithmeticNs3740.U.e2 n)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (PureShimura.CoreArithmeticNs3740.U.e2 n)) h_step_hyp_20562 := h_step_hyp_44006
local instance PureShimuraBounds.CoreArithmeticNs3752.val_fld_698 {Sₜ h_step_hyp_20562} {n : ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (delta% PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 n)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 n)) h_step_hyp_20562 := h_step_hyp_44006
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix PureShimura.L
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint IsPolynomialRingsNeZeroPred)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 CoreArithmeticNs2402 Dual CoreArithmeticNs632 MatrixLinearNs466 matrixLinearDef_1292 submodule_iff_lem_102 tensor_liouville_eventually_of_submodule_lem submodule_le_lem_34 tensor_liouville_mem_lem_48 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836 CombinatoricsGraphNs324 ideal_eq_lem_78 artin_galois_exists_of_prod_lem)
open scoped N.CoreArithmeticNs3758
variable {n : ℕ} {D : PolynomialRingsNs280}
theorem combinatorics_graph_exists_lem_282 (w : MatrixLinearNs1074) : IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 9)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => 0 < c ∧ ∀ Z y, MatrixLinearReductionNs D Z y → ∃ P, MatrixLinearNs1958 D y P ((X + Z + 2) ^ c) := fun n =>
  let (.intro (b := _) c w) := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [matrix_linear_mem_lem_56, ← matrix_linear_eq_zero_lem_976]
      exact (a i).trans (computable_le_lem_16 Y c.le_succ)⟩⟩⟩
theorem combinatorics_graph_eq_lem_3464 (w : MatrixLinearNs1074) : MatrixLinearNs1592 := fun n => by
  classical
  obtain ⟨c, w⟩ := combinatorics_graph_exists_lem_282 w n
  refine ⟨1 + c * (e2 n + (complexAnalyticDef_42 n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := card_exists_lem_68 l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := card_exists_lem v
  refine ⟨(R ×ˢ S).image fun p => (matrixMatrixDef_106 p.1 * p.2.1 * matrixMatrixDef_106 p.1⁻¹, arithmeticAction p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := matrix_linear_eq_lem_4614 g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ matrix_linear_eq_lem_9940, ?_⟩
  · show artinGaloisDef_1108 ℚ δ * p.1 * artinGaloisDef_1108 ℚ δ⁻¹ * artinGaloisDef_1108 ℚ (δ * γ) = artinGaloisDef_1108 ℚ (δ * γ) * α
    rw [mul_assoc, ← matrix_eq_lem_940, inv_mul_cancel_left, matrix_eq_lem_940, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show artin_galois_iff_lem_86 _ *ᵥ artinGaloisDef_1108 ℝ δ *ᵥ p.2 = artinGaloisDef_1108 ℝ δ *ᵥ p.2
    rw [card_exists_lem_12, card_exists_lem_12, matrix_eq_lem_926, matrix_eq_lem_926, mulVec_mulVec, mul_assoc, (matrix_linear_eq_lem_8980 δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← ideal_eq_lem_78, ← matrix_linear_exists_lem_320 r.1, mulVec_sub] at matrix_linear_eq_lem_662
    rw [← ideal_eq_lem_78, WittSubspaceNs26.core_arithmetic_eq_lem_24950]
    exact matrix_linear_eq_lem_662
theorem combinatorics_graph_eq_lem_2598 : IsMatrixLinearEqPred660 := fun _ => combinatorics_graph_eq_lem_3464
end PureShimura.CoreArithmeticNs3740.U
