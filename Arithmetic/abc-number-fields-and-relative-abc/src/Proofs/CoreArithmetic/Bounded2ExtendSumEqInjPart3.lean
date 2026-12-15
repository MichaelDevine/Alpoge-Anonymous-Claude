import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4

section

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

theorem sum_eq_of_inj_lem_10 (S : CoreArithmeticNs106 A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0)
    (b : σ' × Fin n → ℝ) :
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

theorem core_arithmetic_le_lem_1524 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q)
    (h_step_hyp_21172 : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.prop_fld_2326
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.ackermannBound.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.core_arithmetic_le_lem_6550.le
  exact mul_le_mul h1 hz h_step_hyp_21172 (mul_nonneg hK.core_arithmetic_le_lem_6550.le (by positivity))

theorem supp_tot_deg_le_of_mvpoly_poly_lem_4 {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.CoreArithmeticNs1444)
    (R : CombinatoricsGraphNs294 K dep τ) {ℓ : ℝ}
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
  have h_sum_le_hyp_142 : 0 ≤ ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ (Prod.map (ArtinGaloisStruct12 K dep τ) id p) y *
      (absDef_20 K dep τ y : ℝ) := by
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
      ℓ * ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ (Prod.map (ArtinGaloisStruct12 K dep τ) id ((β, b), j)) y *
          (absDef_20 K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ
            (Prod.map (ArtinGaloisStruct12 K dep τ) id ((β, b), j)) y * (absDef_20 K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) :=
              mul_le_mul_of_nonneg_left hc h_prod_ne_zero_hyp_6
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
        ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ (Prod.map (ArtinGaloisStruct12 K dep τ) id ((β, false), j)) y *
            (absDef_20 K dep τ y : ℝ) := by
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
        ℓ * ∑ y, matrixMatrixDef_4 (MatrixLinearNs1568 K dep) n K.S.κ (Prod.map (ArtinGaloisStruct12 K dep τ) id ((β, false), j)) y *
            (absDef_20 K dep τ y : ℝ) :=
      mul_le_mul hℓ h_abs_hyp_36 (mul_nonneg (mul_nonneg hm0 hκ) hr0) h_step_hyp_7750
    have h_step_hyp_21172 : 0 ≤ K.val_fld_610 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.IsSchemesCurvesNeZeroPred10.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.IsSchemesCurvesNeZeroPred10.2.2.2.2.2)
          (Nat.cast_nonneg _)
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
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by
            rw [hK.core_arithmetic_eq_lem_16542 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 :=
          hK.core_arithmetic_le_lem_16 matrix_eq_zero_lem_168 (by norm_num)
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
  have hF : Injective (Prod.map (ArtinGaloisStruct12 K dep τ) (id : Fin n → Fin n)) :=
      R.inj_eq_lem_582.prodMap injective_id
  refine ⟨Function.extend (Prod.map (ArtinGaloisStruct12 K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_,
      fun x hx => ?_, ?_, ?_⟩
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
        ∑ p : MatrixLinearNs1586 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
            ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * matrix_linear_le_lem_4 K dep (ArtinGaloisStruct12 K dep τ p.1))) := by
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
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg val_fld_4070 hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.coreArithmeticDef_1504 10 * K.lam * K.J) := by
            rw [hK.core_arithmetic_eq_lem_16542 K.J (a := 2) (i := 10) (j := 12) rfl, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
            ring
    rw [mul_sub, h1, h2]
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_le_lem_784 {L : Type*} [CoreArithmeticExtendNs4 L] (u w : FilteredRingGrading L) : u.matrix_linear_eq_lem_3254 ⊞₂ w.matrix_linear_eq_lem_3254 = (u ⊞₂ w).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664,
    CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

private theorem core_arithmetic_le_lem_5268 {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have polynomial_rings_eq_lem_496 : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

theorem core_arithmetic_eq_lem_12636 : IsCoreArithmeticEqPred760 := by
  intro val_fld_5784 val_fld_3550 val_fld_5506 val_fld_4644 val_fld_2834 A n ι _ _ K dep τ hK hS R q m hg ω hω polynomial_rings_eq_lem_148 x hx
  have hR := val_fld_5784 K dep τ hK hS
  have hG := val_fld_3550 K dep τ hK hS
  have L := val_fld_5506 K hK R.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))
  have lin_indep_exists_lem : K.S.ConvexMeasureNs1988 R.F ((10 : ℕ) * K.π) :=
    ((val_fld_4644 K hK).2 R.F (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ) R.val_fld_3420 hR.card.2.2).1
      (fun α => (hR.size (ArtinGaloisStruct12 K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.CoreArithmeticNs3162 R.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (mvpolyPolyDef_720 K dep τ ω) (R.Θ ω) (K.coreArithmeticDef_1504 60) 100 1 := R.prop_fld ω
  have h_step_hyp_16150 := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have h_step_hyp_8356 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.core_arithmetic_le_lem_4868 (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.core_arithmetic_le_lem_702 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.prop_fld_278]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have h_le_hyp_12198 : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.core_arithmetic_le_lem_4868 (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.prop_fld_278 (Nat.le_self_pow (by norm_num) _))
  have h_eq_hyp_974 := val_fld_2834 K hK R.F _ _ _ _ _ _ _ 100 10 _ _ lin_indep_exists_lem hΘ h_step_hyp_16150 (by norm_num) (by norm_num) h_step_hyp_8356
  have derivDef_58 := val_fld_2834 K hK R.F _ _ _ _ _ _ _ 10 10 _ _ lin_indep_exists_lem hx hx (by norm_num) (by norm_num) h_le_hyp_12198
  have h_tot_deg_le_hyp_18 := val_fld_2834 K hK R.F _ _ _ _ _ _ _ 100 100 _ _ lin_indep_exists_lem hΘ hΘ (by norm_num) (by norm_num) q0
  have h_eq_hyp_6882 : ∀ β : WittSubspaceNs122 dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have convexMeasureDef_860 := (hG.prop_fld_1080 1 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) h_eq_hyp_6882).1
  simp only [Nat.cast_one, one_smul, one_mul] at convexMeasureDef_860
  have h_eq_hyp_3208 := hG.prop_fld_766 ω hω
  have h_eq_hyp_4578 := hG.prop_fld_182 ω
  have hQ := hK.core_arithmetic_le_lem_2252
  have val_fld_4140 := hK.convex_measure_eventually_lem_86
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924
  have h_le_hyp_4022 := hK.core_arithmetic_lt_lem_774
  have h_eq_hyp_4608 := (hK.convex_measure_le_lem_3740 (Nat.zero_le 60)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
  have h_eq_hyp_8392 := (hK.convex_measure_le_lem_3740 (Nat.zero_le 50)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
  have h_eq_hyp_832 := (hK.convex_measure_le_lem_3740 (Nat.zero_le 37)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
  have h_le_hyp_11608 : 0 ≤ K.lam := hK.tendsto_eventually_lem_46.le
  have h_le_hyp_7088 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_le_hyp_11608
  have h_le_hyp_1572 : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_le_hyp_11608
  have IsZmodLePred10 : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ h_le_hyp_11608
  have coreArithmeticDef_782 : ((K.Q ^ 13 : ℕ) : ℝ) * K.coreArithmeticDef_1504 50 = K.coreArithmeticDef_1504 37 := by
    rw [Nat.cast_pow]; exact hK.core_arithmetic_eq_lem_15244 rfl
  have hnx : norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ K.Q * K.lam := by
    have := (abs_le.1 derivDef_58.2.2.1).2
    linarith
  have hnt : norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 h_tot_deg_le_hyp_18.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 h_eq_hyp_974.1).2
    linarith
  have hdc : dist (R.Θ ω).matrix_linear_eq_lem_3254 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).matrix_linear_eq_lem_3254 ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (FilteredRingGrading.abs_le_lem_1176 (show PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 from A.mass_2) _ _).trans hD
  have h_abs_le_hyp_118 : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).matrix_linear_eq_lem_3254 = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.matrix_linear_eq_lem_3254 := FilteredRingGrading.abs_eq_lem_792 _ _
  rw [h_abs_le_hyp_118] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have diff_on_diff_exists_lem_8 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have h_log_le_hyp_706 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.IsSchemesCurvesNeZeroPred10.1))
  have h_step_hyp_10218 := hg.lo
  have h_eq_hyp_4270 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.coreArithmeticDef_1504 11 * K.J := by
    simp only [CoreArithmeticNs104.L, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]; field_simp
  have h_step_hyp_11276 : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.core_arithmetic_eq_lem_2562
  have h_le_hyp_2734 : K.coreArithmeticDef_1504 11 ≤ K.coreArithmeticDef_1504 10 := hK.convex_measure_le_lem_3740 (by norm_num)
  have h_eq_hyp_1130 := hK.convex_measure_lt_lem_126 10
  have h_eq_hyp_42 := hK.convex_measure_lt_lem_126 11
  have det_eq_lem_342 : norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 ≤ (K.Q : ℝ) ^ 13 * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 ≤ dist (R.Θ ω).matrix_linear_eq_lem_3254 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.matrix_linear_eq_lem_3254) +
        norm_integral_eq_of_measurable_lem (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.matrix_linear_eq_lem_3254) := dist_triangle _ _ _
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.primePrimeDef_28 q m ω) (R.IsConvexMeasureExistsPred2 q m) ≤ m * norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 := by
      unfold CoreArithmeticLawsNs.primePrimeDef_28 CoreArithmeticLawsNs.IsConvexMeasureExistsPred2
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054]
      refine ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 _ _).1.trans_eq ?_
      rw [← core_arithmetic_le_lem_784, dist_comm, CoreArithmeticNs3666.convex_measure_le_lem_3588, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd diff_on_diff_exists_lem_8.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 ≤ K.L * norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 :=
      mul_le_mul_of_nonneg_right h_log_le_hyp_706 (convex_measure_eq_zero_lem_728 _)
    have h₃ := mul_le_mul_of_nonneg_left det_eq_lem_342 h_le_hyp_4022.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + 8 / 10 * (K.coreArithmeticDef_1504 11 * K.J) := by
      rw [← h_eq_hyp_4270, ← h_step_hyp_11276]; ring
    have h₅ : K.coreArithmeticDef_1504 11 * K.J ≤ K.coreArithmeticDef_1504 10 * K.J := mul_le_mul_of_nonneg_right h_le_hyp_2734 matrix_eq_zero_lem_168.le
    have h₆ : 0 ≤ K.coreArithmeticDef_1504 11 * K.J := by positivity
    linarith
  ·
    unfold CoreArithmeticLawsNs.primePrimeDef_28 CoreArithmeticLawsNs.IsConvexMeasureExistsPred2
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054]
    have g1 := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist.convex_measure_eq_lem_4730 q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_5064, NNReal.coe_natCast] at g1
    have my : K.ConvexMeasureNs408 1 R.y₀ := R.val_fld_2600.1
    have mΘ : K.ConvexMeasureNs408 1 (R.Θ ω) := (R.prop_fld ω).1
    have g2 := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.prop_fld_278]) _)
    rw [NNReal.coe_natCast] at g2
    have h_eq_hyp_1380 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.suppSumDef q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      polynomial_rings_eq_lem_148.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.primeDef_90 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [h_eq_hyp_1380] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := core_arithmetic_le_lem_5268 hK.core_arithmetic_le_lem_6550 hm1 (convex_measure_eq_zero_lem_728 _) hcd
    have polynomial_rings_eq_lem_3802 : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [CoreArithmeticNs104.L]; field_simp
    have polynomial_rings_eq_lem_418 : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.coreArithmeticDef_1504 11 * K.J) := by
      simp only [CoreArithmeticNs104.L, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]; field_simp
    have h_step_hyp_10080 : K.J / (K.Q : ℝ) ^ 43 ≤ K.coreArithmeticDef_1504 11 * K.J := by
      have h₁ : K.coreArithmeticDef_1504 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right val_fld_4140 (by positivity)
      have h₃ : K.coreArithmeticDef_1504 43 * K.J ≤ K.coreArithmeticDef_1504 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.convex_measure_le_lem_3740 (by norm_num)) matrix_eq_zero_lem_168.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 / (K.Q : ℝ) ^ 12 := by
      have := convex_measure_eq_zero_lem_728 (R.Θ ω).matrix_linear_eq_lem_3254
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.coreArithmeticDef_1504 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right h_log_le_hyp_706 hS1
      have h₂ : norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ h_le_hyp_4022.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have h_eq_hyp_8556 := convex_measure_eq_zero_lem_728 v.matrix_linear_eq_lem_3254
    set cd := A.B.primeDef_90 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with h_step_hyp_53444
    have h_log_hyp_386 : Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * √(2 * cd)) ≤
        norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (28 / 10 * (K.coreArithmeticDef_1504 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg diff_on_diff_exists_lem_8.le h_eq_hyp_8556)
      have h₂ := mul_le_mul_of_nonneg_left hS2 h_eq_hyp_8556
      calc Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * √(2 * cd))
          = Real.log (q : ℕ) * norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 *
            (m * (2 / (K.Q : ℝ) ^ 30 + norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 / (K.Q : ℝ) ^ 12)) := h₁
        _ = norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + norm_integral_eq_of_measurable_lem (R.Θ ω).matrix_linear_eq_lem_3254 / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := CoreArithmeticNs3666.convex_measure_le_lem_66 v.matrix_linear_eq_lem_3254 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).matrix_linear_eq_lem_3254 (R.Θ ω).matrix_linear_eq_lem_3254
    rw [h_abs_le_hyp_118, CoreArithmeticNs3666.convex_measure_eq_lem_5064, cN] at hip
    have h_step_hyp_6666 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.matrix_linear_eq_lem_3254) (R.Θ ω).matrix_linear_eq_lem_3254 ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.matrix_linear_eq_lem_3254) (R.Θ ω).matrix_linear_eq_lem_3254) ≤
        norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (8 / 10 * (K.coreArithmeticDef_1504 11 * K.J)) := by
      have h₁ := mul_le_mul h_log_le_hyp_706 (mul_le_mul_of_nonneg_left h_step_hyp_6666 h_eq_hyp_8556) (mul_nonneg h_eq_hyp_8556 dist_nonneg)
        h_le_hyp_4022.le
      calc _ ≤ K.L * (norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [h_eq_hyp_4270]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← h_step_hyp_11276]; exact mul_le_mul_of_nonneg_right h_log_le_hyp_706 (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right h_step_hyp_10218 (pow_pos hK.core_arithmetic_le_lem_6550 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [CoreArithmeticNs104.L]; field_simp
      linarith
    have h_lt_hyp_2094 : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos matrix_eq_zero_lem_168 (pow_pos hK.core_arithmetic_le_lem_6550 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h_eq_hyp_7716 := CoreArithmeticNs3666.abs_le_lem_606 v.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254
    have has_deriv_eq_lem_70 : -(norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (K.coreArithmeticDef_1504 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * tensorLiouvilleDef_126 v.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * tensorLiouvilleDef_126 v.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254| ≤
          K.J / (K.Q : ℝ) ^ 47 * (norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (h_eq_hyp_7716.trans (mul_le_mul_of_nonneg_left hnx h_eq_hyp_8556)) (abs_nonneg _)
          h_lt_hyp_2094.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (K.Q * K.lam)) =
          norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * (K.coreArithmeticDef_1504 46 * K.J) := by
        rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * tensorLiouvilleDef_126 v.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254)
      linarith
    have hE : K.coreArithmeticDef_1504 46 * K.J + 36 / 10 * (K.coreArithmeticDef_1504 11 * K.J) ≤ K.coreArithmeticDef_1504 10 * K.J := by
      have h₁ : K.coreArithmeticDef_1504 46 * K.J ≤ K.coreArithmeticDef_1504 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.convex_measure_le_lem_3740 (by norm_num)) matrix_eq_zero_lem_168.le
      have h₂ : 100 * K.coreArithmeticDef_1504 11 * K.J ≤ K.coreArithmeticDef_1504 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.core_arithmetic_le_lem_574 (by norm_num)) matrix_eq_zero_lem_168.le
      have h₃ : 0 ≤ K.coreArithmeticDef_1504 11 * K.J := by positivity
      linarith
    have h_exp_le_hyp_114 := mul_le_mul_of_nonneg_left hE h_eq_hyp_8556
    have matrix_linear_exists_lem_712 := mul_le_mul_of_nonneg_left g1 diff_on_diff_exists_lem_8.le
    have h_eq_hyp_3792 := mul_le_mul_of_nonneg_left hip hu0
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
