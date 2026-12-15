import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124 matrix_linear_exists_lem_20)
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open Function

namespace CoreArithmeticExtendNs

section Extend
variable {A : ConvexMeasureReductionNs} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem sum_eq_of_inj_lem_4 {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]

theorem core_arithmetic_eq_of_inj_lem_90 {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    matrixMatrixDef_4 σ' n κ (Prod.map f id p) (Prod.map f id q) = matrixMatrixDef_4 σ n κ p q := by
  simp only [matrixMatrixDef_4, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]

theorem sum_eq_of_inj_lem_10 (S : CoreArithmeticNs106 A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    polynomialRingsDef_1168 S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, matrixMatrixDef_4 σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold polynomialRingsDef_1168
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact sum_eq_of_inj_lem_4 hF w _

theorem core_arithmetic_eq_of_inj_lem_100 (S : CoreArithmeticNs106 A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    tac_step_4 S (Function.extend (Prod.map f id) w 0) 0 = tac_step_4 S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [tac_step_4, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [sum_eq_of_inj_lem_10 S hf]
  unfold polynomialRingsDef_1168
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := sum_eq_of_inj_lem_4 hF w fun y => matrixMatrixDef_4 σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (matrixMatrixDef_4 σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [core_arithmetic_eq_of_inj_lem_90 hf]
  ring

end Extend

section MatrixLinearAlgebraNs2
variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem combinatorics_graph_prop_of_sum_lem_66 (K : CoreArithmeticNs104 A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.affineHeight z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold CoreArithmeticNs104.affineHeight Heights.mass_2
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem core_arithmetic_le_lem_1524 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q) (h_step_hyp_21172 : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.prop_fld_2326
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.ackermannBound.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.core_arithmetic_le_lem_6550.le
  exact mul_le_mul h1 hz h_step_hyp_21172 (mul_nonneg hK.core_arithmetic_le_lem_6550.le (by positivity))

theorem supp_tot_deg_le_of_mvpoly_poly_lem_4 {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.CoreArithmeticNs1444) (R : CombinatoricsGraphNs294 K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : WittSubspaceNs122 dep → ℝ≥0) (p : MatrixLinearNs1586 dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * matrix_linear_le_lem_4 K dep (ArtinGaloisStruct12 K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ (Prod.map (ArtinGaloisStruct12 K dep τ) id p) y * (absDef_20 K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.prop_fld_2326
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg matrix_eq_zero_lem_168 (hK.core_arithmetic_le_lem_4584 12).le
  have h_le_hyp_4054 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left matrix_eq_zero_lem_168 (hK.core_arithmetic_le_lem_4584 12) (hK.core_arithmetic_le_lem_48 (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left matrix_eq_zero_lem_168 (hK.core_arithmetic_le_lem_4584 13) (hK.core_arithmetic_le_lem_48 (by norm_num))
  have h_step_hyp_7750 : 0 ≤ ℓ := by linarith
  have h_sum_le_hyp_142 : 0 ≤ ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ (Prod.map (ArtinGaloisStruct12 K dep τ) id p) y * (absDef_20 K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (absDef_20 K dep τ y).2
    unfold matrixMatrixDef_4
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.WittSubspaceNs122.coreArithmeticDef_96 β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have h_prod_ne_zero_hyp_6 : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.core_arithmetic_le_lem_5030
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * matrix_linear_le_lem_4 K dep (ArtinGaloisStruct12 K dep τ (β, b)) ≤
      ℓ * ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ (Prod.map (ArtinGaloisStruct12 K dep τ) id ((β, b), j)) y * (absDef_20 K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ
            (Prod.map (ArtinGaloisStruct12 K dep τ) id ((β, b), j)) y * (absDef_20 K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := mul_le_mul_of_nonneg_left hc h_prod_ne_zero_hyp_6
      _ = _ := by ring
  cases b with
  | true =>
    have h_eq_hyp_6500 : matrix_linear_le_lem_4 K dep (ArtinGaloisStruct12 K dep τ (β, true)) = K.val_fld_6270 := rfl
    rw [h_eq_hyp_6500]
    have hz : K.val_fld_6270 ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.IsSchemesCurvesNeZeroPred10.2.2.1
      have := hK.IsSchemesCurvesNeZeroPred10.2.1
      linarith
    have := core_arithmetic_le_lem_1524 hK hm0 hm (zero_le_one.trans hK.IsSchemesCurvesNeZeroPred10.1) hz
    have := mul_nonneg h_step_hyp_7750 h_sum_le_hyp_142
    linarith
  | false =>
    have h_eq_hyp_2206 := R.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
    have log_height_finrank_log_le_lem_8 : matrix_linear_le_lem_4 K dep (ArtinGaloisStruct12 K dep τ (β, false)) = K.val_fld_610 + (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) * K.L :=
      R.prop_fld_2016 β _ h_eq_hyp_2206.2.1
    rw [log_height_finrank_log_le_lem_8]
    set r : ℝ := (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have h_abs_hyp_36 : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ (Prod.map (ArtinGaloisStruct12 K dep τ) id ((β, false), j)) y * (absDef_20 K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ
        (Prod.map (ArtinGaloisStruct12 K dep τ) id ((β, false), j)) y * (absDef_20 K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (absDef_20 K dep τ y).2
          unfold matrixMatrixDef_4
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (ArtinGaloisStruct12 K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.prop_fld_16, matrixMatrixDef_4, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, IsWittSubspaceLePred124, hj, hr]
      push_cast
      ring
    have h_le_hyp_722 : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ (Prod.map (ArtinGaloisStruct12 K dep τ) id ((β, false), j)) y * (absDef_20 K dep τ y : ℝ) :=
      mul_le_mul hℓ h_abs_hyp_36 (mul_nonneg (mul_nonneg hm0 hκ) hr0) h_step_hyp_7750
    have h_step_hyp_21172 : 0 ≤ K.val_fld_610 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.IsSchemesCurvesNeZeroPred10.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.IsSchemesCurvesNeZeroPred10.2.2.2.2.2) (Nat.cast_nonneg _)
      have := hK.IsSchemesCurvesNeZeroPred10.1
      have := mul_nonneg hr0 (div_nonneg matrix_eq_zero_lem_168 (hK.core_arithmetic_le_lem_4584 60).le)
      linarith
    have hz : K.val_fld_610 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.IsSchemesCurvesNeZeroPred10.2.2.2.2.1
      have norm_le_lem_480 : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast h_eq_hyp_2206.2.1
        have := hK.convex_measure_le_lem_26 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right norm_le_lem_480 (div_nonneg matrix_eq_zero_lem_168 (hK.core_arithmetic_le_lem_4584 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by rw [hK.core_arithmetic_eq_lem_16542 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 := hK.core_arithmetic_le_lem_16 matrix_eq_zero_lem_168 (by norm_num)
      linarith
    have hc := core_arithmetic_le_lem_1524 hK hm0 hm h_step_hyp_21172 hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.val_fld_610 + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.val_fld_610 + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith

end MatrixLinearAlgebraNs2

end CoreArithmeticExtendNs

open CoreArithmeticExtendNs in
theorem core_arithmetic_eq_lem_6322 : IsCoreArithmeticEqPred1168 := by
  intro _ h_step_hyp_53930 h_le_hyp_14450 A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := h_step_hyp_53930 K dep τ hK hS
  have hG := (h_le_hyp_14450 K dep τ hK hS).prop_fld_1080 N s t hst
  have hF : Injective (Prod.map (ArtinGaloisStruct12 K dep τ) (id : Fin n → Fin n)) := R.inj_eq_lem_582.prodMap injective_id
  refine ⟨Function.extend (Prod.map (ArtinGaloisStruct12 K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [core_arithmetic_eq_of_inj_lem_100 K.S R.inj_eq_lem_582]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.core_arithmetic_le_lem_6550 hK.tendsto_eventually_lem_46
    nlinarith
  · rw [sum_eq_of_inj_lem_10 K.S R.inj_eq_lem_582]
    have hκ := K.S.prop_fld_2326
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.core_arithmetic_le_lem_6550.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.core_arithmetic_le_lem_4924.le (hK.core_arithmetic_le_lem_4584 12).le))
    have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.affineHeight (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ) (G.wt dep s t) =
        ∑ p : MatrixLinearNs1586 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * matrix_linear_le_lem_4 K dep (ArtinGaloisStruct12 K dep τ p.1))) := by
      rw [combinatorics_graph_prop_of_sum_lem_66, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : MatrixLinearNs1586 dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ (Prod.map (ArtinGaloisStruct12 K dep τ) id p) y * (absDef_20 K dep τ y : ℝ) =
        ∑ p : MatrixLinearNs1586 dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ (Prod.map (ArtinGaloisStruct12 K dep τ) id p) y * (absDef_20 K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (supp_tot_deg_le_of_mvpoly_poly_lem_4 hK R hℓ s t p) val_fld_4070
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : MatrixLinearNs1586 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.coreArithmeticDef_1504 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : MatrixLinearNs1586 dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) * (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg val_fld_4070 hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.coreArithmeticDef_1504 10 * K.lam * K.J) := by
            rw [hK.core_arithmetic_eq_lem_16542 K.J (a := 2) (i := 10) (j := 12) rfl, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
            ring
    rw [mul_sub, h1, h2]
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
