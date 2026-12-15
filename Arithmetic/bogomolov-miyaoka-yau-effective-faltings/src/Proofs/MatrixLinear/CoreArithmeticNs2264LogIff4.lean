import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

namespace MatrixLinearNs2572

theorem log_iff_lem_4 (x : ℝ≥0) (m : ℤ) : matrixLinearDef_900 (x ^ m) = m * matrixLinearDef_900 x := by
  simp [matrixLinearDef_900, NNReal.coe_zpow, Real.log_zpow]

end MatrixLinearNs2572

theorem matrix_linear_eq_lem_1224 : IsMatrixLinearEqPred78 := by
  intro hC hA hB L Ω F _ _ _ _ _ _ t hb hg C b r hr
  obtain ⟨h_step_hyp_57442, -, ⟨r', e, h_mem_hyp_2074, hli, hinv, log_height_finrank_le_lem_62, -⟩, -, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  have : FiniteDimensional Ω (C.X.R 2 0) := hC.val_fld_3990 Ω F _
  have IsPolyCoeffNatDegLePred6 : ((2 : ℤ) • C.X.K + 0 : SchemesCurvesNs8 Ω F).deg_ne_lem = 4 * (genus Ω F : ℤ) - 4 := by
    rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, hC.val_fld_2456 Ω F C.X]; ring
  have hdim : finrank Ω (C.X.R 2 0) = r := by
    have h1 := hC.val_fld_3828 Ω F ((2 : ℤ) • C.X.K + 0) (by rw [IsPolyCoeffNatDegLePred6]; omega)
    rw [IsPolyCoeffNatDegLePred6] at h1
    show finrank Ω (matrixDef_200 Ω ((2 : ℤ) • C.X.K + 0)) = r
    omega
  have hr' : r' = r := by
    rw [← hdim, ← h_mem_hyp_2074, finrank_span_eq_card hli, Fintype.card_fin]
  subst hr'
  obtain ⟨g, c, h_le_hyp_7400, hon⟩ := (hA.degree L Ω t hb F F F).core_arithmetic_eq_lem_18102 C.N (C.ν 2) r' e b hli log_height_finrank_le_lem_62
    (by rw [h_mem_hyp_2074]; exact h_step_hyp_57442.1 b)
  obtain ⟨hu, ⟨w, h_le_hyp_9900, h_log_height_eq_hyp_10⟩, -⟩ := (hA.mean L Ω t hb).deriv_norm_eventually_lem C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, matrix_linear_eq_zero_lem_502] at h_log_height_eq_hyp_10; linarith
  have h_step_hyp_12326 : ∀ k, e k ∈ C.X.R 2 0 := fun k => h_mem_hyp_2074 ▸ Submodule.subset_span ⟨k, rfl⟩
  set S : Fin r' → F := fun i => ∑ k, g i k • e k with hS
  have h_mem_hyp_2668 : ∀ i, S i ∈ C.X.R 2 0 := fun i =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h_step_hyp_12326 k)
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 := hon.apply i
    rw [h, zero_smul, hon.core_arithmetic_eq_zero_lem_6] at h1
    exact zero_ne_one h1
  set n : Fin r' → ℤ := fun i => ⌊matrixLinearDef_900 (b.1 (c i)) / b.tensor_liouville_prop_lem_2 C.N⌋ with hn
  have hcs : ∀ i, (c i * w ^ (-n i)) • (w ^ n i • S i) = c i • S i := fun i => by
    rw [smul_smul, mul_assoc, ← zpow_add₀ hw0, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨fun i => (w ^ n i) • S i, fun i => c i * w ^ (-n i), ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (h_mem_hyp_2668 i)
    · have h_lin_indep_hyp_158 := hon.nat_deg_eq_of_lin_indep_deriv_lem
      have hle : Submodule.span Ω (Set.range fun i => c i • S i) ≤ C.X.R 2 0 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (h_mem_hyp_2668 i)
      have heq := Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_eq_card h_lin_indep_hyp_158, Fintype.card_fin, hdim])
      rw [← heq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show c i • S i ∈ _
      rw [← hcs i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro γ i
    have hfix : ∀ a ∈ C.N.1, γ a = a := fun a ha => γ.commutes ⟨a, ha⟩
    have h_le_hyp_10892 : ∀ (a : Ω) (f : F), C.ρ γ (a • f) = γ a • C.ρ γ f := fun a f => by
      rw [Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, ← Algebra.smul_def]
    show C.ρ γ (w ^ n i • ∑ k, g i k • e k) = w ^ n i • ∑ k, g i k • e k
    rw [h_le_hyp_10892, map_zpow₀, hfix w h_le_hyp_9900, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h_le_hyp_10892, hfix _ (h_le_hyp_7400 i k), hinv γ k]
  · have h3 : (fun i => (c i * w ^ (-n i)) • (w ^ n i • S i)) = fun i => c i • S i := funext hcs
    rw [h3]; exact hon
  · intro i
    have hbc : b.1 (c i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hc0 i)
    have hbw : b.1 w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
    rw [map_mul, map_zpow₀, artin_galois_le_lem_1172 hbc (zpow_ne_zero _ hbw), MatrixLinearNs2572.log_iff_lem_4, h_log_height_eq_hyp_10]
    have h1 := Int.floor_le (matrixLinearDef_900 (b.1 (c i)) / b.tensor_liouville_prop_lem_2 C.N)
    have h2 := Int.lt_floor_add_one (matrixLinearDef_900 (b.1 (c i)) / b.tensor_liouville_prop_lem_2 C.N)
    rw [le_div_iff₀ hu] at h1
    rw [div_lt_iff₀ hu] at h2
    simp only [hn]
    push_cast
    constructor <;> nlinarith

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
