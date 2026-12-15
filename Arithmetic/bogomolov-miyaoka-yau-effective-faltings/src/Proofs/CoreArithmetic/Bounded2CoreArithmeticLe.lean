import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)

namespace CoreArithmeticNs94
variable {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}

private theorem core_arithmetic_le_lem_280 (h : L.WittSubspaceNs36) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.combinatorics_graph_le_lem_2790.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_eq_hyp_32 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h_eq_hyp_32.trans hρ

private theorem core_arithmetic_le_lem_3780 (h : L.WittSubspaceNs36) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.combinatorics_graph_le_lem_2790.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have h_le_hyp_6742 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [CoreArithmeticGeneratorsNs.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem core_arithmetic_le_lem_984 (h : L.WittSubspaceNs36) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.combinatorics_graph_le_lem_2790.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.combinatorics_graph_le_lem_2790.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_lt_hyp_852 : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := core_arithmetic_le_lem_280 h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h_eq_hyp_32 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have cont_eq_lem_314 : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have h_lt_hyp_1872 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.prop_fld_2326
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [CoreArithmeticGeneratorsNs.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [CoreArithmeticGeneratorsNs.ε]; positivity
        gcongr
end CoreArithmeticNs94

open CoreArithmeticNs94 in
theorem core_arithmetic_eq_lem_16110 : IsCoreArithmeticEqPred520 := by
  intro h_step_hyp_55342 h_eq_hyp_4872 h_step_hyp_44320 h_step_hyp_24776 A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk polynomial_rings_eq_lem_7266 hD
    rep lin_indep_exists_lem loc off combinatorics_graph_eq_of_sum_lem_38 card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with h_step_hyp_53444
  have two := core_arithmetic_le_lem_280 h
  have cpos : 0 < c := by rw [h_step_hyp_53444]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.ConvexMeasureReductionNs2 (k⁻¹ • y) := polynomial_rings_eq_lem_7266.smul k⁻¹
  obtain ⟨y₃, f₃, h_step_hyp_35848, D₃, d₃⟩ :=
    A.convex_measure_exists_lem_386 (f1.convex_measure_le_lem_8 c) (FilteredRingGrading.convex_measure_prop_lem_1338 (k⁻¹ • y) c) 1
  have convexMeasureDef_462 : ConvexMeasureNs2026.ConvexMeasureNs836 y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, h_step_hyp_53444, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at h_step_hyp_35848
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.convex_measure_eq_lem_1554 k⁻¹ 0 y
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 convexMeasureDef_462 g, ?_⟩, ?_⟩
  · change A.D (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y₃) ≤ D
    rw [A.convex_measure_eq_lem_2552 g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).convex_measure_le_lem_8 c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.convex_measure_eventually_lem_166 f1 c
      _ ≤ D := hD1
  refine (h_step_hyp_55342 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.normDef_24.1
  have hπ' : L.π ≤ 1 / 1000 := h.normDef_24.2.1
  have m1 := (h_step_hyp_24776 L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have mvpolyPolyDef_862 : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [mvpolyPolyDef_862] at m1
  have matrix_linear_le_lem_238 : L.S.AbelianHeightsLogDerivNs P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := h_step_hyp_44320 L.S P w E hP m1.1 hE.1
    have core_arithmetic_exists_lem_1322 : 0 ≤ tac_step_4 L.S a 0 := Real.sqrt_nonneg _
    have h_le_hyp_3694 : tac_step_4 L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have matrix_eq_lem_630 : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.prop_fld_2326
      calc tac_step_4 L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ core_arithmetic_exists_lem_1322 (h_eq_hyp_4872 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt matrix_eq_lem_630]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have h_step_hyp_32724 : dist ((L.S.IsConvexMeasureExistsPred2 w a P E).convex_measure_le_lem_8 c) (L.S.IsConvexMeasureExistsPred2 w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := core_arithmetic_le_lem_984 h h_le_hyp_3694
      rwa [h_step_hyp_53444, NNReal.coe_natCast]
    have d1 : dist (A.primeDef_126 P y₃) (A.primeDef_126 P ((k⁻¹ • y).convex_measure_le_lem_8 c)) ≤ 2 := by
      refine ((A.convex_measure_le_lem_2554 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.primeDef_126 P ((k⁻¹ • y).convex_measure_le_lem_8 c)) ((L.S.IsConvexMeasureExistsPred2 w a P E).convex_measure_le_lem_8 c) ≤ e := by
      rw [A.convex_measure_lt_lem_308]
      refine ((FilteredRingGrading.abs_integral_eq_lem_10 c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.primeDef_126 P y₃) (A.primeDef_126 P ((k⁻¹ • y).convex_measure_le_lem_8 c)) (L.S.IsConvexMeasureExistsPred2 w a P E),
      dist_triangle (A.primeDef_126 P ((k⁻¹ • y).convex_measure_le_lem_8 c)) ((L.S.IsConvexMeasureExistsPred2 w a P E).convex_measure_le_lem_8 c) (L.S.IsConvexMeasureExistsPred2 w a P E)]
  have matrix_linear_le_lem_1950 := (h_step_hyp_24776 L.S P Z w a y₃ _ _ hP matrix_linear_le_lem_238).sum_ne_zero_of_abs_lem y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := lin_indep_exists_lem P hP
  have val_fld_864 := (h_step_hyp_24776 L.S P Z w a y₃ _ _ hP matrix_linear_le_lem_1950).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    combinatorics_graph_eq_of_sum_lem_38 (by linarith)
  have h_le_hyp_8334 : 0 ≤ L.S.coreArithmeticDef_620 (L.π + L.π + 100 * L.π) := by
    unfold CoreArithmeticNs106.coreArithmeticDef_620; positivity
  have h_eq_hyp_9596 := h.normDef_24.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have h_card_le_hyp_308 : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.coreArithmeticDef_620 (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.coreArithmeticDef_620 (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := core_arithmetic_le_lem_3780 h
  refine (h_step_hyp_24776 L.S P Z' w' a (g • y₃) _ _ hP val_fld_864).sum_ne_zero_of_abs_lem (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
