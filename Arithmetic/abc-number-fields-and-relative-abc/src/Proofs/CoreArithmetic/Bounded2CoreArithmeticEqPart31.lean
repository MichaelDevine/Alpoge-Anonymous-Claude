import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmetic3032Part2
import Proofs.CoreArithmetic.CoreArithmeticNs216CoreArithmeticEq
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

theorem core_arithmetic_eq_lem_17238 : IsCoreArithmeticEqPred2602 := by
  intro h_step_hyp_55342 h_eq_hyp_4872 h_step_hyp_24776 h_step_hyp_48850 h_step_hyp_32352 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.core_arithmetic_le_lem_5734
  have h_le_hyp_4226 := hK.core_arithmetic_le_lem_1576
  have h_le_hyp_9902 : 0 ≤ K.S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
  have h_eq_hyp_1724 := hK.core_arithmetic_le_lem_2354
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.witt_subspace_le_of_submodule_lem_4 (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.convex_measure_le_lem_26 59
    push_cast at h₁
    linarith
  have h_card_lt_hyp : (c : ℝ) * K.μ + c' * K.μ + K.S.coreArithmeticDef_1400 < K.S.card := by
    refine hK.card_le_lem_334 ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.coreArithmeticDef_1400 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_le_hyp_11786 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.prop_fld_278]) (by norm_num))
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (h_step_hyp_32352 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') h_le_hyp_11786)
  have h_eq_hyp_1262 := (h_step_hyp_32352 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) h_le_hyp_11786)
  have hπ := hK.normDef_24.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.CoreArithmeticNs3162 Z w d x f j m →
      K.S.MatrixLinearCommNs Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (h_step_hyp_55342 K.S).mono hx.2 le_rfl fun P hP hR => (h_step_hyp_24776 K.S P Z w d x f _ hP hR).sum_ne_zero_of_abs_lem x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := h_step_hyp_48850 K.S Z w a b y y' e e' _ _ _ hF polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_1262 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') h_card_lt_hyp
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (h_eq_hyp_4872 K.S a b).2.2⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124 matrix_linear_exists_lem_20)
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open PlacedTensorLiouville PlacedTensorLiouville.Heights

private theorem combinatorics_graph_eq_lem_2310 {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_52) : MatrixLinearNs2764 Z Z 0 := by
  simp [MatrixLinearNs2764, MatrixLinearNs370.card_abs_prod_le_lem]

private theorem core_arithmetic_prop_lem_404 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → convexMeasureDef_52)
    (IsConvexMeasureExistsPred82 : ∀ α, MatrixLinearNs370.Loc (Z α)) (β : τ) : MatrixLinearNs370.Loc (matrix_linear_exists_lem_20 φ Z β) :=
  (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82).comp fun v => φ v β

theorem core_arithmetic_eq_lem_7398 : IsCoreArithmeticEqPred218 := by
  intro X _ _ _ σ _ Z pt IsConvexMeasureExistsPred82
  obtain ⟨-, -, -, -, h_step_hyp_26678, -, -, -, -, h_step_hyp_61678, hComp, -, -, -, -, -, -, -, -, -, -, -, -,
      h_step_hyp_38768, h_step_hyp_54214,
    -, -, -, -, -⟩ := E.CoreArithmeticNs3364.core_arithmetic_prop_lem_3032.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact combinatorics_graph_eq_lem_2310 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : MatrixLinearNs2764 (convexMeasureDef_90 g (convexMeasureDef_90 g' Z)) (convexMeasureDef_90 g (matrix_linear_exists_lem_20 φ' Z)) p' :=
        h_step_hyp_61678 _ _ _ g (fun α => (IsConvexMeasureExistsPred82 α).convex_measure_eq_lem_1760 g') (core_arithmetic_prop_lem_404 φ' Z IsConvexMeasureExistsPred82) hg'
      have h2 : MatrixLinearNs2764 (matrix_linear_exists_lem_20 φ' (convexMeasureDef_90 g Z)) (matrix_linear_exists_lem_20 φ' (matrix_linear_exists_lem_20 φ Z)) p :=
        h_step_hyp_26678 (convexMeasureDef_90 g Z) (matrix_linear_exists_lem_20 φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact h_step_hyp_54214 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ mvpoly_poly_eq_zero_lem_82 ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • mvpoly_poly_eq_zero_lem_82) mvpoly_poly_eq_zero_lem_82 ≤ dist (g • mvpoly_poly_eq_zero_lem_82) (g • pt) + (dist (g • pt) pt + dist pt mvpoly_poly_eq_zero_lem_82) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist mvpoly_poly_eq_zero_lem_82 pt + (dist (g • pt) pt + dist pt mvpoly_poly_eq_zero_lem_82) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt mvpoly_poly_eq_zero_lem_82 := by rw [dist_comm mvpoly_poly_eq_zero_lem_82 pt]; linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)

namespace CoreArithmeticNs420

variable {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n}

theorem core_arithmetic_le_lem_878 (hK : K.CoreArithmeticNs1444) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.coreArithmeticDef_1504 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.coreArithmeticDef_1504 60 / 3 := by
  obtain ⟨h_log_le_hyp_818, -⟩ := hK.nodes
  obtain ⟨h_step_hyp_26342, h_le_hyp_12318, -, h_step_hyp_12360⟩ := hK.card_eq_lem_318
  have hQ := hK.core_arithmetic_le_lem_2252
  have h_eq_hyp_4640 := hK.core_arithmetic_le_lem_4584 60
  have h_le_hyp_9964 : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast h_log_le_hyp_818
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ K.k := (hK.convex_measure_le_lem_26 122).trans h_le_hyp_9964
  have he := hK.convex_measure_lt_lem_126 60
  have h_lt_hyp_894 : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.coreArithmeticDef_1504 60 ^ 2 := by
    have core_arithmetic_eq_lem_23628 := Real.sq_sqrt h_lt_hyp_894
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.val_fld_6058
  have h_le_hyp_6070 := hK.core_arithmetic_le_lem_1700
  have h_le_hyp_464 : 0 ≤ K.k * K.coreArithmeticDef_1504 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨h_le_hyp_464, ?_⟩, Real.sqrt_le_iff.2 ⟨h_le_hyp_464, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.coreArithmeticDef_1504 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have val_fld_4140 : K.lam = (K.Q : ℝ) ^ 60 * K.coreArithmeticDef_1504 60 := by
      rw [hK.core_arithmetic_eq_lem_15244 (a := 60) (i := 0) (j := 60) rfl, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878]
    have hnk := hK.core_arithmetic_le_lem_758
    rw [val_fld_4140] at hnk
    have h_eq_hyp_5556 : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have h_le_hyp_5894 : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have val_fld_1674 : 0 ≤ ((K.Q : ℝ) ^ 60 * K.coreArithmeticDef_1504 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.coreArithmeticDef_1504 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.coreArithmeticDef_1504 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.coreArithmeticDef_1504 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.coreArithmeticDef_1504 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.coreArithmeticDef_1504 60 ^ 2 := by rw [h_eq_hyp_5556]
        _ ≤ K.k * K.coreArithmeticDef_1504 60 ^ 2 := by gcongr
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.coreArithmeticDef_1504 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.coreArithmeticDef_1504 60 / 3) ^ 2 := by ring

theorem core_arithmetic_le_lem_5932 (hK : K.CoreArithmeticNs1444) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, h_step_hyp_39216, -, -, -, -, -, h_le_hyp_4602⟩ := hK.nodes
  have h_le_hyp_6802 : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast h_step_hyp_39216
  push_cast at h_le_hyp_6802
  have hη := K.S.val_fld_6058
  have h_le_hyp_6070 := hK.core_arithmetic_le_lem_1700
  have hD := hK.core_arithmetic_le_lem_4090
  have h_eq_hyp_2196 := hK.low.2.2.1
  have h_le_hyp_4226 := hK.coreArithmeticDef_1400.2.2
  have h_le_hyp_12794 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 20) (by norm_num)
  have h_lt_hyp_894 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.core_arithmetic_le_lem_5734
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_step_hyp_26342, h_le_hyp_12318, -⟩ := hK.card_eq_lem_318
      exact_mod_cast le_trans h_le_hyp_12318 (le_trans (Nat.le_mul_of_pos_left _ (hK.core_arithmetic_le_lem_702 45)) h_step_hyp_26342)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have h_step_hyp_48476 : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right h_le_hyp_12794 (mul_nonneg h_lt_hyp_894 hD.le)).trans h_le_hyp_4226
  have h_le_hyp_10724 : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ h_le_hyp_6070
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924
      nlinarith
    nlinarith
  linarith

end CoreArithmeticNs420

open CoreArithmeticNs420 in
theorem core_arithmetic_eq_lem_2832 : IsCoreArithmeticEqPred2308 := by
  intro convexMeasureDef_102 _ core_arithmetic_exists_lem_1016 fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc coeff_ne_zero_of_val_lem artin_galois_eq_lem_4524 hinj h_abs_le_hyp_192 h_tendsto_hyp_20
    hrep hframe h_cont_hyp_126
  obtain ⟨hfin, val_fld_5684, h_step_hyp_13630⟩ := h_tendsto_hyp_20
  obtain ⟨h_log_le_hyp_818, h_step_hyp_39216, h_le_hyp_5516, h_le_hyp_4142, -, h_step_hyp_4630, h_step_hyp_13996, h_le_hyp_4602⟩ := hK.nodes
  have schemes_curves_mem_lem_272 : 1 ≤ K.k := le_trans (hK.core_arithmetic_le_lem_702 122) h_log_le_hyp_818
  have h_step_hyp_12788 : ∀ v, A.D (g v • y) = A.D y := fun v => A.convex_measure_eq_lem_2552 (g v) hfin
  obtain ⟨C⟩ := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.card_exists_fld K.k K.ρ₀ K.k N (fun v => g v • y) hinj h_abs_le_hyp_192 schemes_curves_mem_lem_272
    fun v => ⟨hfin.matrix_linear_eq_lem_120 (g v), CoreArithmeticNs1618.convex_measure_le_lem_210 val_fld_5684 (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [h_step_hyp_12788]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_eventually_lem_60
  have h_eq_hyp_3386 := hK.core_arithmetic_le_lem_4090
  have h_eq_hyp_2196 := hK.low.2.2.1
  have h_le_hyp_10326 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.convex_measure_le_lem_3906
  have h_le_hyp_6802 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast h_step_hyp_39216
  have h_le_hyp_1606 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have h_le_hyp_428 : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left h_step_hyp_13630 (Nat.cast_nonneg _)).trans h_le_hyp_5516
  have h_le_hyp_5582 : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_step_hyp_26342, h_le_hyp_12318, -⟩ := hK.card_eq_lem_318
      exact_mod_cast le_trans h_le_hyp_12318 (le_trans (Nat.le_mul_of_pos_left _ (hK.core_arithmetic_le_lem_702 45)) h_step_hyp_26342)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.height C s hsN
    refine ⟨hf, hl.mono (h_step_hyp_39216.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * logHeightFinrankDef_2 s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ h_le_hyp_1606 h_le_hyp_6802 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * finrankLogDef_16 A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have h_le_hyp_5530 : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have h_lt_hyp_1466 : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_5530 h_lt_hyp_1466]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (h_le_hyp_10326.trans h_le_hyp_5530) h_lt_hyp_1466]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have core_arithmetic_eq_lem_7230 : K.S.ConvexMeasureNs2124 ((1 : ℕ) * K.μ) fun P => ConvexMeasureNs2250 P w' ∧ ∀ v, K.S.AbelianHeightsLogDerivNs P Z
        (coreArithmeticDef_198 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.CoreArithmeticNs16)) w') a (g v • y) (K.coreArithmeticDef_1504 60)
          ((99 : ℕ) * K.π) :=
      (convexMeasureDef_102 K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (core_arithmetic_exists_lem_1016 K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (h_cont_hyp_126 v).1 (h_cont_hyp_126 v).2⟩
    have h_inj_hyp_214 : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h coeff_ne_zero_of_val_lem
      · exact absurd h.symm coeff_ne_zero_of_val_lem
      · rfl
    have h_sum_hyp_258 : ∑ _β : Unit, (mass_2 n K.S.κ (fun j => a (α, j)) - mass_2 n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (Arithmetic2.E.CoreArithmeticNs216.core_arithmetic_eq_lem_4700.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.prop_fld_2326 artin_galois_eq_lem_4524).2
    have hX : ∑ v, A.D (g v • y) + logDef_84 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : logHeightFinrankDef_2 s + K.k + 1 ≤ 5 * K.J := by linarith
    have h_eq_hyp_5202 := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.coreArithmeticDef_1504 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) h_inj_hyp_214 (fun _ => artin_galois_eq_lem_4524) h_sum_hyp_258 hsN h_le_hyp_4142 hX hT
      core_arithmetic_eq_lem_7230
    obtain ⟨hη₁, hη₂⟩ := core_arithmetic_le_lem_878 hK
    have hm := core_arithmetic_le_lem_5932 hK
    refine (convexMeasureDef_102 K.S).mono h_eq_hyp_5202 ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.coreArithmeticDef_1504 60 := mul_nonneg (Nat.cast_nonneg _) (hK.convex_measure_lt_lem_126 60).le
      linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs370
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)

namespace CoreArithmeticNs2218

private theorem core_arithmetic_eq_lem_1788 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    tac_step_4 S (absDef_178 a a) 0 = √2 * tac_step_4 S a 0 := by
  unfold tac_step_4 polynomialRingsDef_1168
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, absDef_178, matrixMatrixDef_4]
  ring

end CoreArithmeticNs2218

theorem core_arithmetic_eq_lem_13394 : IsCoreArithmeticEqPred1628 := by
  intro val_fld_2900 transfer val_fld_6316 val_fld_3450 core_arithmetic_eq_lem_6156 A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c IsConvexMeasureExistsPred82 hy hc
  obtain ⟨h_step_hyp_18200, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_1422, h_step_hyp_22618, -, -, -, h_step_hyp_36218, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  choose I hI using IsConvexMeasureExistsPred82.1
  obtain ⟨V, I', hdisj, hV⟩ := h_step_hyp_1422 (Finset.univ.biUnion I) z
  have h_step_hyp_41566 : ConvexMeasureNs2086 (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := h_step_hyp_22618 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      IsConvexMeasureExistsPred82 (fun _ => le_rfl) (by simp [card_abs_prod_le_lem])
    simpa using h
  have h_subset_hyp_150 : ∀ β, Loc (V β) := fun β => h_step_hyp_41566.1 (.inr β)
  obtain ⟨g, hoff⟩ := h_step_hyp_36218 Z V 0 IsConvexMeasureExistsPred82.1 h_subset_hyp_150 (by rw [hV.2]; exact IsConvexMeasureExistsPred82.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have h_le_hyp_4054 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.prop_fld_278]) (by norm_num)
    omega
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := core_arithmetic_eq_lem_6156 K hK
  have h_step_hyp_13232 : K.ConvexMeasureNs408 c (g • y) := (witt_subspace_eq_of_mvpoly_poly_lem_350.mv g y h_step_hyp_18200.1).2.2.1 c h_step_hyp_18200
  have ht := transfer K.S y (g • y) (witt_subspace_eq_of_mvpoly_poly_lem_350.low c y h_step_hyp_18200 hQ) (witt_subspace_eq_of_mvpoly_poly_lem_350.low c (g • y) h_step_hyp_13232 hQ)
  refine ⟨g, V, h_step_hyp_41566, ⟨?_, ?_⟩, CoreArithmeticNs2218.core_arithmetic_eq_lem_1788 K.S a⟩
  · have h := witt_subspace_eq_of_mvpoly_poly_lem_350.box c c y (g • y) h_step_hyp_18200 h_step_hyp_13232 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (val_fld_2900 K.S).mono ((val_fld_2900 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.core_arithmetic_le_lem_1576, hK.core_arithmetic_le_lem_5734]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.AbelianHeightsLogDerivNs P V w a (g • y) e (i * K.π) := by
        simpa using (val_fld_6316 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 IsConvexMeasureExistsPred82.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := val_fld_3450 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.mvpoly_poly_eq_lem_4 hP IsConvexMeasureExistsPred82.1 h_subset_hyp_150 hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.core_arithmetic_le_lem_2354])⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι]
  {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem core_arithmetic_eq_lem_2236 (hR : CombinatoricsGraphNs294 K dep τ) (β : WittSubspaceNs122 dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = (i : ℕ) + 1 ∧
      ArtinGaloisStruct12 K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1
  unfold core_arithmetic_le_lem_14 at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem sum_mem_lem_1620 (u : ℤ) (β : WittSubspaceNs122 dep) {i : Fin (K.Q ^ 13 + 1)}
    (h_eq_hyp_2206 : core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = (i : ℕ) + 1) (hb : ArtinGaloisStruct12 K dep τ (β, false) = .inl (β, i))
    (w : MatrixLinearNs1568 K dep → ℤ) :
    absSumDef_8 K dep τ u w (ArtinGaloisStruct12 K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (IsConvexMeasureEqZeroPred14 K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, absSumDef_8, h_eq_hyp_2206, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [IsConvexMeasureEqZeroPred14, Nat.sub_zero]

section ArtinGaloisNs1214
variable [DecidableEq ι]

private theorem core_arithmetic_eq_lem_652 (y : ι → K.C → ℤ) (v : MatrixLinearNs1568 K dep × K.C → ℤ) (x : CoreArithmeticStruct12 K dep)
    (c : K.C) :
    coreArithmeticDef_2810 K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [coreArithmeticDef_2810, coreArithmeticDef_2272]

private theorem core_arithmetic_eq_lem_8850 (y : ι → K.C → ℤ) (v : MatrixLinearNs1568 K dep × K.C → ℤ)
    (β : WittSubspaceNs122 dep) (c : K.C) :
    coreArithmeticDef_2810 K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) c * v (.inr (β, true), ∅) := by
  simp [coreArithmeticDef_2810, coreArithmeticDef_2272]

private theorem core_arithmetic_eq_lem_17502 (y : ι → K.C → ℤ) (v : MatrixLinearNs1568 K dep × K.C → ℤ)
    (β : WittSubspaceNs122 dep) (c : K.C) :
    coreArithmeticDef_2810 K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [coreArithmeticDef_2810, coreArithmeticDef_2272]

private theorem core_arithmetic_eq_lem_18530 (hR : CombinatoricsGraphNs294 K dep τ) (z : ι → K.C → ℤ)
    (v : MatrixLinearNs1568 K dep × K.C → ℤ) :
    coreArithmeticDef_1942 K dep τ z v ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id =
      coreArithmeticDef_356 K dep z (v ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, coreArithmeticDef_1942, coreArithmeticDef_356, coreArithmeticDef_2272, hR.inj_eq_lem_582.eq_iff]
  rfl

private theorem core_arithmetic_eq_lem_836 (hR : CombinatoricsGraphNs294 K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : MatrixLinearNs1568 K dep × K.C → ℤ) :
    artin_galois_eq_lem_548 (absSumDef_8 K dep τ u) (coreArithmeticDef_2810 K dep y v) ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id =
      coreArithmeticDef_356 K dep (fun l I => y l I * u ^ core_arithmetic_le_lem_14 K τ l)
        (artin_galois_eq_lem_548 (absSumDef_8 K dep τ u) v ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, h_eq_hyp_2206, hb⟩ := core_arithmetic_eq_lem_2236 hR β
    have hsum : ∀ β' : WittSubspaceNs122 dep, ((β', false) : MatrixLinearNs1586 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, artin_galois_eq_lem_548, coreArithmeticDef_356, coreArithmeticDef_2272, hsum]
    rw [sum_mem_lem_1620 u β h_eq_hyp_2206 hb, sum_mem_lem_1620 u β h_eq_hyp_2206 hb]
    simp only [IsConvexMeasureEqZeroPred14, core_arithmetic_eq_lem_652, core_arithmetic_eq_lem_8850, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, h_eq_hyp_2206]
    simp only [ArtinGaloisStruct12, absSumDef_8]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, artin_galois_eq_lem_548, coreArithmeticDef_356, coreArithmeticDef_2272, ArtinGaloisStruct12, absSumDef_8, core_arithmetic_eq_lem_17502]
    simp

end ArtinGaloisNs1214

private theorem core_arithmetic_eq_lem_21332 (hR : CombinatoricsGraphNs294 K dep τ) (u : ℤ) (β : WittSubspaceNs122 dep) :
    ∃ f : (CoreArithmeticStruct12 K dep → ℤ) → ℤ, ∀ v, absSumDef_8 K dep τ u v (ArtinGaloisStruct12 K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * v (.inr (β, false)) := by
  obtain ⟨i, h_eq_hyp_2206, hb⟩ := core_arithmetic_eq_lem_2236 hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [sum_mem_lem_1620 u β h_eq_hyp_2206 hb, h_eq_hyp_2206]
  rfl

theorem core_arithmetic_eq_lem_16856 : IsCoreArithmeticEqPred2952 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : CombinatoricsGraphNs294 K dep τ := hR K dep τ hN hS
  exact ⟨core_arithmetic_eq_lem_18530 h, fun y v x c => core_arithmetic_eq_lem_652 y v x c, core_arithmetic_eq_lem_836 h,
    core_arithmetic_eq_lem_21332 h⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
