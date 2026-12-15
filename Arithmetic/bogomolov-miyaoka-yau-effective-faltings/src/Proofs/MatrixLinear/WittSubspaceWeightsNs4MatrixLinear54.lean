import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon
import Proofs.CoreArithmetic.CoreArithmeticRingNsRingDerivCoeffEq
import Proofs.MatrixLinear.BirationalMatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1102IdealCoeffAbs

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
open Genus Genus.PolynomialRingsNs50

private def matrixLinearDef_54 (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private theorem deriv_eq_lem_20 {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) :
    LaurentSeries.derivative E (y.map (algebraMap F E)) = (LaurentSeries.derivative F y).map (algebraMap F E) := by
  ext n; simp

private theorem coeff_eq_zero_lem_2 {E : Type} [Field E] {x y : E⸨X⸩} (hx : ∀ n < 0, x.coeff n = 0)
    (hy : ∀ n < 0, y.coeff n = 0) : (∀ n < 0, (x * y).coeff n = 0) ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hxo : 0 ≤ x.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hx0 (by rw [HahnSeries.leadingCoeff_eq]; exact hx _ (not_le.mp h))
  have hyo : 0 ≤ y.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 (by rw [HahnSeries.leadingCoeff_eq]; exact hy _ (not_le.mp h))
  have hmo := HahnSeries.order_mul hx0 hy0
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega), ?_⟩
  rcases hxo.lt_or_eq with h | h
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h, zero_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  rcases hyo.lt_or_eq with h' | h'
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h', mul_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  have hc := HahnSeries.coeff_mul_order_add_order x y
  rw [← h, ← h', add_zero, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← h, ← h'] at hc
  exact hc

private theorem matrix_linear_prop_lem_634 {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : CoreArithmeticEchelonNs2 k y := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
  rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

private theorem matrix_linear_mem_of_submodule_lem_170 {E : Type} [Field E] {s : Set E⸨X⸩} {f : E⸨X⸩}
    (h : f ∈ Submodule.span E s) : f ∈ Algebra.adjoin E s := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact core_arithmetic_mem_lem_1086 _ a hx

theorem matrix_linear_eq_lem_7854 : IsWittSubspaceEqPred774 := by
  intro cells F E _ _ _ g A v ι μ hg hA hD
  obtain ⟨hμ, hι, hk⟩ := hD
  obtain ⟨Φ, hΦ, h_step_hyp_42676, C, hC, h_step_hyp_30228⟩ := MatrixLinearNs760.MatrixLinearNs1102.matrix_linear_eq_lem_8812 cells hA ι (Units.mk0 μ hμ) hι
  have h_mem_hyp_2074 : ∀ f ∈ Submodule.span E (Set.range ι), f ∈ Algebra.adjoin E (Set.range ι) :=
    fun f hf => matrix_linear_mem_of_submodule_lem_170 hf
  obtain ⟨y, hyA, hyo, artin_galois_eq_lem_3756, hyv⟩ := hk (2 * g) ⟨le_refl _, by omega⟩
  obtain ⟨z, h_mem_hyp_1534, h_coeff_ne_hyp, h_log_height_finrank_le_hyp, witt_subspace_prop_lem_538⟩ := hk (2 * g + 1) ⟨by omega, by omega⟩
  have h_step_hyp_56996 : CoreArithmeticEchelonNs2 (2 * g) y := matrix_linear_prop_lem_634 hyo artin_galois_eq_lem_3756
  have h_norm_sum_le_hyp_2 : CoreArithmeticEchelonNs2 (2 * g + 1) z := matrix_linear_prop_lem_634 (by rw [h_coeff_ne_hyp]) h_log_height_finrank_le_hyp
  have h_mem_hyp_748 : y ∈ Algebra.adjoin E (Set.range ι) := h_mem_hyp_2074 y hyA
  have h_eq_hyp_7254 : z ∈ Algebra.adjoin E (Set.range ι) := h_mem_hyp_2074 z h_mem_hyp_1534
  set J := LaurentSeries.derivative E (Φ (single 1 1)) with matrix_eq_zero_lem_168
  refine ⟨(Φ : E⸨X⸩ →+* E⸨X⸩).comp (matrixLinearDef_54 F E), J, y, z, fun a => h_step_hyp_42676 a, fun f => ?_, fun m f hf => ?_,
    ⟨h_mem_hyp_748, h_eq_hyp_7254, h_step_hyp_56996, h_norm_sum_le_hyp_2, hyv, witt_subspace_prop_lem_538, MatrixLinearNs760.Birational.matrix_linear_exists_lem_862 cells.core_arithmetic_eq_lem_24118.val_fld_5536 hg C hC h_step_hyp_30228
      h_mem_hyp_748 h_eq_hyp_7254 h_step_hyp_56996 h_norm_sum_le_hyp_2⟩⟩
  · show LaurentSeries.derivative E (Φ (f.map (algebraMap F E))) = Φ ((LaurentSeries.derivative F f).map _) * J
    rw [MatrixLinearNs760.CoreArithmeticRingNs.deriv_eq_lem_236 hΦ, deriv_eq_lem_20]
  · have hf' : ∀ n < 0, (f.map (algebraMap F E)).coeff n = 0 := fun n hn => by simp [hf n hn]
    obtain ⟨h_step_hyp_36128, h_mem_hyp_4094⟩ := hΦ 0 _ hf'
    have hX : ∀ n < (1 : ℤ), (single 1 (1 : E) : E⸨X⸩).coeff n = 0 := fun n hn => by
      simp [show n ≠ 1 by omega]
    obtain ⟨hX1, hX2⟩ := hΦ 1 _ hX
    have h_mem_hyp_1720 : ∀ n, J.coeff n = ((n + 1 : ℤ) : E) * (Φ (single 1 1)).coeff (n + 1) := fun n => by
      rw [matrix_eq_zero_lem_168, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right, zsmul_eq_mul]
      simp only [Nat.cast_one]
    have h_coeff_lt_hyp_2 : ∀ n < 0, J.coeff n = 0 := fun n hn => by rw [h_mem_hyp_1720, hX1 _ (by omega), mul_zero]
    have h_lt_hyp_1466 : J.coeff 0 = μ := by
      rw [h_mem_hyp_1720, zero_add, hX2]; simp
    have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, (∀ n < 0, (J ^ k).coeff n = 0) ∧ (J ^ k).coeff 0 = μ ^ k := by
      intro k
      induction k with
      | zero => exact ⟨fun n hn => by simp [HahnSeries.coeff_one, show n ≠ 0 by omega], by simp [HahnSeries.coeff_one]⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := coeff_eq_zero_lem_2 ih.1 h_coeff_lt_hyp_2
        exact ⟨by rw [pow_succ]; exact h1, by rw [pow_succ, h2, ih.2, h_lt_hyp_1466, pow_succ]⟩
    obtain ⟨h1, h2⟩ := coeff_eq_zero_lem_2 h_step_hyp_36128 (deriv_coeff_nat_deg_le_lem_6 m).1
    refine ⟨h1, ?_⟩
    show (Φ (f.map (algebraMap F E)) * J ^ m).coeff 0 = _
    rw [h2, h_mem_hyp_4094, (deriv_coeff_nat_deg_le_lem_6 m).2]
    simp [mul_comm]

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
