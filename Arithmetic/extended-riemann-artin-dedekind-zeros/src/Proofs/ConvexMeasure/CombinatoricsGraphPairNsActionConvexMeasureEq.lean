module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
import Proofs.ConvexMeasure.ConvexMeasureNs2018CardZmodLe
import Proofs.CoreArithmetic.CoreArithmeticNs1508SumLe1002
import Proofs.CoreArithmetic.CoreArithmeticNs2156CoreArithmeticEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphPairNs

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

section CoreArithmeticNs3616

variable {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem convex_measure_eq_zero_lem_164 {v : ℤ} (core_arithmetic_eq_lem_15176 : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    e.combinatoricsGraphDef_2 v X π = 0 ∨ e.combinatoricsGraphDef_2 v X π = 1 := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : ((X (e.up π)).val : ℤ) < q (e.up π) := by exact_mod_cast ZMod.val_lt _
  have h2 : ((X (e.lo π)).val : ℤ) < q (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have h3 : v * ((X (e.lo π)).val : ℤ) ≤ q (e.up π) := le_trans (mul_le_mul_of_nonneg_left h2.le core_arithmetic_eq_lem_15176) h
  have core_arithmetic_le_lem_1142 : 0 ≤ ((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ) :=
    add_nonneg (by positivity) (mul_nonneg core_arithmetic_eq_lem_15176 (by positivity))
  have core_arithmetic_exists_lem_828 := Int.ediv_nonneg core_arithmetic_le_lem_1142 hU.le
  have has_deriv_eq_lem_62 : (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ) < 2 :=
    Int.ediv_lt_of_lt_mul hU (by linarith)
  unfold combinatoricsGraphDef_2
  omega

theorem convex_measure_eq_lem_2314 {v : ℤ} (core_arithmetic_eq_lem_15176 : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    ((e.convexMeasureDef_556 v X π : ℕ) : ℤ) = e.combinatoricsGraphDef_2 v X π := by
  rcases e.convex_measure_eq_zero_lem_164 core_arithmetic_eq_lem_15176 X π h with h' | h' <;> simp [convexMeasureDef_556, h']

theorem bij_prop_lem_34 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (wi : ℤ) :
    Function.Bijective (e.ex (q := q) a wi) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨CoreArithmeticNs2156.inj_prop_lem_132 e ha wi, CoreArithmeticNs2156.card_eq_lem_454 e ha⟩

private theorem core_arithmetic_dvd_lem_128 (a : ℕ) (π : Pl) : e.matrix_linear_prop_lem_860 a q (e.up π) = a * q (e.up π) := by
  simp [matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.up]

private theorem core_arithmetic_eq_lem_3734 (a : ℕ) (π : Pl) : e.matrix_linear_prop_lem_860 a q (e.lo π) = q (e.lo π) / a := by
  simp [matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.lo]

private theorem exp_eq_zero_lem (a : ℕ) (wi : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    e.ex a wi X' (e.up π) = ((e.convexMeasureDef_702 a wi X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [ex, CombinatoricsGraphPairNs.up]

private theorem combinatorics_graph_eq_lem_158 (a : ℕ) (wi : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    e.ex a wi X' (e.lo π) = ((e.convexMeasureDef_160 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [ex, CombinatoricsGraphPairNs.lo]

private theorem core_arithmetic_lt_lem_450 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    e.convexMeasureDef_160 a X' π < q (e.lo π) := by
  have h_eq_hyp_8490 : (X' (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.core_arithmetic_eq_lem_3734 a π)
  unfold convexMeasureDef_160
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by have := ha.1; omega)
  have h3 : a * ((X' (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h_eq_hyp_8490
  have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
  rw [Nat.mul_add, mul_one] at h3
  omega

private theorem convex_measure_lt_lem_250 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] {wi : ℤ} (hw : 0 ≤ wi) (X' : Box (e.matrix_linear_prop_lem_860 a q))
    (π : Pl) : e.convexMeasureDef_702 a wi X' π < q (e.up π) := by
  have hL : (X' (e.up π)).val < a * q (e.up π) := lt_of_lt_of_eq (ZMod.val_lt _) (e.core_arithmetic_dvd_lem_128 a π)
  have h_le_hyp_5712 : (X' (e.up π)).val / a < q (e.up π) := Nat.div_lt_of_lt_mul hL
  have h_step_hyp_61820 : (((X' (e.up π)).val / a : ℕ) : ℤ) < q (e.up π) := by exact_mod_cast h_le_hyp_5712
  have h0 : (0 : ℤ) ≤ wi * (e.convexMeasureDef_160 a X' π : ℤ) := mul_nonneg hw (by positivity)
  unfold convexMeasureDef_702
  have : (0 : ℤ) ≤ ((X' (e.lo π)).val : ℤ) := by positivity
  linarith

private theorem convex_measure_eq_lem_2952 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (wi : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q))
    (π : Pl) : e.convexMeasureDef_838 a wi X' π = -(e.convexMeasureDef_702 a wi X' π / q (e.up π)) := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have polynomial_rings_lt_lem_106 : (0 : ℤ) < a := by exact_mod_cast ha.1
  have hlo : ((e.ex a wi X' (e.lo π)).val : ℤ) = e.convexMeasureDef_160 a X' π := by
    rw [e.combinatorics_graph_eq_lem_158, ZMod.val_natCast_of_lt (e.core_arithmetic_lt_lem_450 ha X' π)]
  have mvpoly_poly_ideal_exists_lem_42 : ((e.ex a wi X' (e.up π)).val : ℤ) = e.convexMeasureDef_702 a wi X' π % q (e.up π) := by
    rw [e.exp_eq_zero_lem, ZMod.val_intCast]
  have hL : ((X' (e.up π)).val : ℤ) =
      a * (((X' (e.up π)).val / a : ℕ) : ℤ) + (((X' (e.up π)).val % a : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod _ _).symm
  unfold convexMeasureDef_838
  rw [hlo, mvpoly_poly_ideal_exists_lem_42]
  have hnum : (a : ℤ) * (e.convexMeasureDef_702 a wi X' π % q (e.up π) + wi * e.convexMeasureDef_160 a X' π) + e.convexMeasureDef_160 a X' π -
      ((X' (e.up π)).val : ℤ) = ((a : ℤ) * q (e.up π)) * (-(e.convexMeasureDef_702 a wi X' π / q (e.up π))) := by
    rw [Int.emod_def, hL]
    simp only [convexMeasureDef_702, convexMeasureDef_160]
    push_cast
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ (mul_pos polynomial_rings_lt_lem_106 hU).ne']

theorem convex_measure_le_lem_2892 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    0 ≤ e.convexMeasureDef_838 a wi X' π ∧ e.convexMeasureDef_838 a wi X' π ≤ 2 := by
  rw [e.convex_measure_eq_lem_2952 ha wi X' π]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hy1 := e.convex_measure_lt_lem_250 hw X' π
  have hx : (X' (e.lo π)).val < q (e.lo π) :=
    lt_of_lt_of_le (lt_of_lt_of_eq (ZMod.val_lt _) (e.core_arithmetic_eq_lem_3734 a π)) (Nat.div_le_self _ _)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := e.core_arithmetic_lt_lem_450 ha X' π
  have hx' : ((X' (e.lo π)).val : ℤ) < q (e.up π) := by
    have h0 := lt_of_lt_of_le hx hq
    exact_mod_cast h0
  have hwl : wi * (e.convexMeasureDef_160 a X' π : ℤ) ≤ q (e.up π) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast polynomial_rings_le_of_mvpoly_poly_lem_152.le) hw) hwq
  have hy2 : -(2 * (q (e.up π) : ℤ)) < e.convexMeasureDef_702 a wi X' π := by
    unfold convexMeasureDef_702
    have : (0 : ℤ) ≤ (((X' (e.up π)).val / a : ℕ) : ℤ) := by positivity
    linarith
  set y := e.convexMeasureDef_702 a wi X' π
  have hr0 : 0 ≤ y % (q (e.up π) : ℤ) := Int.emod_nonneg _ hU.ne'
  have hr1 : y % (q (e.up π) : ℤ) < q (e.up π) := Int.emod_lt_of_pos _ hU
  rw [Int.emod_def] at hr0 hr1
  set d := y / (q (e.up π) : ℤ)
  constructor
  · by_contra h
    have h1 : 1 ≤ d := by omega
    nlinarith
  · by_contra h
    have h1 : d ≤ -3 := by omega
    nlinarith

theorem convex_measure_eq_lem_3362 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    ((e.convexMeasureDef_816 a wi X' π : ℕ) : ℤ) = e.convexMeasureDef_838 a wi X' π := by
  have h := e.convex_measure_le_lem_2892 ha hw X' π hwq hq
  have : e.convexMeasureDef_838 a wi X' π = 0 ∨ e.convexMeasureDef_838 a wi X' π = 1 ∨ e.convexMeasureDef_838 a wi X' π = 2 := by omega
  rcases this with h' | h' | h' <;> simp [convexMeasureDef_816, h']

private theorem convex_measure_eq_zero_lem_322 {A B : towerBound → Prop} (h : ∀ o, A o ↔ B o) : card_abs_prod_le_lem A = card_abs_prod_le_lem B := by
  rw [show A = B from funext fun o => propext (h o)]

theorem convex_measure_ne_zero_lem_178 {v : ℤ} {Hn J : ℝ} (core_arithmetic_eq_lem_15176 : 0 ≤ v) (h_mem_hyp_70 : (v : ℝ) ≤ Hn) (matrix_eq_zero_lem_168 : 1 ≤ J) (X : towerBound → Box q)
    (hX : MatrixLinearNs1134 X) (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    card_abs_prod_le_lem (fun o => e.combinatoricsGraphDef_2 v (X o) π ≠ 0) ≤ 2 / J := by
  have coeff_ne_zero_of_val_lem : e.up π ≠ e.lo π := by simp [CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_eq_hyp_8526 : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg core_arithmetic_eq_lem_15176
  have hiff : ∀ o, e.combinatoricsGraphDef_2 v (X o) π ≠ 0 ↔ q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val := by
    intro o
    have hnum : ((X o (e.up π)).val : ℤ) + v * ((X o (e.lo π)).val : ℤ) =
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) := by push_cast; rw [h_eq_hyp_8526]
    unfold combinatoricsGraphDef_2
    rw [hnum]
    constructor
    · intro h_step_hyp_11710
      by_contra hlt
      rw [not_le] at hlt
      exact h_step_hyp_11710 (Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hlt))
    · intro IsSumExistsPred28 h0
      have h1 := Int.ediv_le_ediv hU (show ((q (e.up π) : ℕ) : ℤ) ≤
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) by exact_mod_cast IsSumExistsPred28)
      rw [Int.ediv_self hU.ne', h0] at h1
      omega
  have hcg : (fun o => e.combinatoricsGraphDef_2 v (X o) π ≠ 0) =
      (fun o => q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val) :=
    funext fun o => propext (hiff o)
  rw [hcg]
  refine (ConvexMeasureNs2018.convex_measure_le_of_zmod_lem_168 (fun o => X o (e.up π)) (fun o => X o (e.lo π))
    (ConvexMeasureNs2018.convex_measure_eq_of_zmod_lem_430 X hX coeff_ne_zero_of_val_lem) (fun b => v.toNat * b.val) (G := v.toNat * q (e.lo π))
    (fun b => Nat.mul_le_mul_left _ (ZMod.val_lt b).le)).trans ?_
  have h_step_hyp_868 : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast h_eq_hyp_8526
  have h_lt_hyp_1466 : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  rw [div_le_div_iff₀ hU' h_lt_hyp_1466]
  push_cast
  rw [h_step_hyp_868]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h_mem_hyp_70 (mul_nonneg hlo h_lt_hyp_1466.le)]

theorem convex_measure_ne_zero_lem_24 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (matrix_linear_eq_lem_2406 : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_le_hyp_1782 : 1 ≤ Hn) (matrix_eq_zero_lem_168 : 1 ≤ J) (X' : towerBound → Box (e.matrix_linear_prop_lem_860 a q))
    (hX : MatrixLinearNs1134 X') (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    card_abs_prod_le_lem (fun o => e.convexMeasureDef_838 a wi (X' o) π ≠ 0) ≤ 2 / J := by
  have coeff_ne_zero_of_val_lem : e.up π ≠ e.lo π := by simp [CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have ha0 : 0 < a := ha.1
  have hwn : ((wi.toNat : ℕ) : ℤ) = wi := Int.toNat_of_nonneg hw
  set w' := wi.toNat
  have hP : ∀ o, e.convexMeasureDef_838 a wi (X' o) π ≠ 0 →
      (X' o (e.up π)).val < ((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a)) * a := by
    intro o h
    rw [e.convex_measure_eq_lem_2952 ha wi (X' o) π] at h
    have hy1 := e.convex_measure_lt_lem_250 hw (X' o) π
    have hneg : e.convexMeasureDef_702 a wi (X' o) π < 0 := by
      by_contra IsSumExistsPred28
      rw [not_lt] at IsSumExistsPred28
      exact h (by rw [Int.ediv_eq_zero_of_lt IsSumExistsPred28 hy1, neg_zero])
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : e.convexMeasureDef_160 a (X' o) π ≤ a * (X' o (e.lo π)).val + a := by
      unfold convexMeasureDef_160
      have := Nat.mod_lt (X' o (e.up π)).val ha0
      omega
    have h_eq_hyp_1262 : wi * (e.convexMeasureDef_160 a (X' o) π : ℤ) ≤ wi * ((a * (X' o (e.lo π)).val + a : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast polynomial_rings_le_of_mvpoly_poly_lem_152) hw
    unfold convexMeasureDef_702 at hneg
    have log_height_le_lem_26 : (X' o (e.up π)).val / a < (X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) := by
      have : ((((X' o (e.up π)).val / a : ℕ) : ℤ)) <
          (((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) : ℕ) : ℤ) := by
        push_cast
        rw [hwn]
        push_cast at h_eq_hyp_1262 hneg ⊢
        linarith
      exact_mod_cast this
    exact (Nat.div_lt_iff_lt_mul ha0).1 log_height_le_lem_26
  have hg : ∀ x : ZMod (e.matrix_linear_prop_lem_860 a q (e.lo π)),
      (x.val + w' * (a * x.val + a)) * a ≤ (q (e.lo π) + w' * q (e.lo π)) * a := by
    intro x
    have h1 : x.val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.core_arithmetic_eq_lem_3734 a π)
    have h2 : a * (x.val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h1
    have h3 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    have h4 : x.val ≤ q (e.lo π) := le_trans h1.le (Nat.div_le_self _ _)
    rw [Nat.mul_add, mul_one] at h2
    apply Nat.mul_le_mul_right
    exact Nat.add_le_add h4 (Nat.mul_le_mul_left _ (by omega))
  refine (ConvexMeasureNs2018.convex_measure_le_of_zmod_lem_38 (fun o => X' o (e.up π)) (fun o => X' o (e.lo π))
    (ConvexMeasureNs2018.convex_measure_eq_of_zmod_lem_430 X' hX coeff_ne_zero_of_val_lem) _ hg hP).trans ?_
  rw [e.core_arithmetic_dvd_lem_128 a π]
  have hwr : ((w' : ℕ) : ℝ) = (wi : ℝ) := by exact_mod_cast hwn
  have h_lt_hyp_1466 : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have haU : (0 : ℝ) < ((a * q (e.up π) : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < (a : ℝ) * q (e.up π) := mul_pos (by linarith) hU'
    exact_mod_cast h0
  rw [div_le_div_iff₀ haU h_lt_hyp_1466]
  push_cast
  rw [hwr]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  have h1 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * Hn * ((q (e.lo π) : ℝ) * J) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hlo h_lt_hyp_1466.le)
  have h2 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * (q (e.up π) : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ a)]

theorem log_card_le_lem_130 {v : ℤ} {Hn J : ℝ} (core_arithmetic_eq_lem_15176 : 0 ≤ v) (h_mem_hyp_70 : (v : ℝ) ≤ Hn) (matrix_eq_zero_lem_168 : 4 ≤ J) (X : towerBound → Box q)
    (hX : MatrixLinearNs1134 X) (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.convexMeasureDef_556 v (X o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine CoreArithmeticNs1508.sum_le_lem_1002 (c := 1) (by norm_num) (fun o => e.convexMeasureDef_556 v (X o)) (hX.1.comp (e.convexMeasureDef_556 v)) matrix_eq_zero_lem_168
    fun π => ?_
  rw [convex_measure_eq_zero_lem_322 (fun o => show e.convexMeasureDef_556 v (X o) π ≠ 0 ↔ e.combinatoricsGraphDef_2 v (X o) π ≠ 0 by
    unfold convexMeasureDef_556; split_ifs with h <;> simp [h])]
  exact e.convex_measure_ne_zero_lem_178 core_arithmetic_eq_lem_15176 h_mem_hyp_70 hJ1 X hX π (hq π)

theorem log_card_le_lem_94 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (matrix_linear_eq_lem_2406 : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_le_hyp_1782 : 1 ≤ Hn) (matrix_eq_zero_lem_168 : 4 ≤ J) (X' : towerBound → Box (e.matrix_linear_prop_lem_860 a q))
    (hX : MatrixLinearNs1134 X') (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.convexMeasureDef_816 a wi (X' o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine CoreArithmeticNs1508.sum_le_lem_1002 (c := 2) le_rfl (fun o => e.convexMeasureDef_816 a wi (X' o)) (hX.1.comp (e.convexMeasureDef_816 a wi)) matrix_eq_zero_lem_168
    fun π => ?_
  rw [convex_measure_eq_zero_lem_322 (fun o => show e.convexMeasureDef_816 a wi (X' o) π ≠ 0 ↔ e.convexMeasureDef_838 a wi (X' o) π ≠ 0 by
    unfold convexMeasureDef_816; split_ifs <;> simp_all)]
  exact e.convex_measure_ne_zero_lem_24 ha matrix_linear_eq_lem_2406 hw hwH h_le_hyp_1782 hJ1 X' hX π (hq π)

end CoreArithmeticNs3616

section Action

variable {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem convex_measure_eq_lem_5698 (v : ℤ) (B : Box Q) (D : Box q) (α : σ) (hα : ¬ e.IsSchemesCurvesEqPred360 α) :
    e.wittSubspaceDef_454 v (IsZmodZmodEqPred20 B D) α = IsZmodZmodEqPred20 (e.wittSubspaceDef_454 v B) (e.wittSubspaceDef_454 v D) α := by
  simp only [e.core_arithmetic_eq_lem_1172 v _ α hα, IsZmodZmodEqPred20]

theorem zmod_eq_lem_376 (v : ℤ) (B : Box Q) (D : Box q) (π : Pl)
    (hlo : (B (e.lo π)).val + (D (e.lo π)).val < Q (e.lo π)) :
    e.wittSubspaceDef_454 v (IsZmodZmodEqPred20 B D) (e.up π) =
      e.wittSubspaceDef_454 v B (e.up π) + (((e.wittSubspaceDef_454 v D (e.up π)).val : ℕ) : ZMod (Q (e.up π))) +
        ((((q (e.up π) : ℤ) * e.combinatoricsGraphDef_2 v D π : ℤ)) : ZMod (Q (e.up π))) := by
  rw [e.zmod_eq_lem_522, e.zmod_eq_lem_522, e.zmod_eq_lem_522]
  simp only [IsZmodZmodEqPred20]
  have h_le_hyp_12514 : (D (e.lo π)).val < Q (e.lo π) := by omega
  have zmodDef_48 : (B (e.lo π) + (((D (e.lo π)).val : ℕ) : ZMod (Q (e.lo π)))).val =
      (B (e.lo π)).val + (D (e.lo π)).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt h_le_hyp_12514]
    omega
  rw [zmodDef_48]
  set z : ℤ := ((D (e.up π)).val : ℤ) + v * ((D (e.lo π)).val : ℤ) with hz
  have h_coeff_eq_hyp_48 : D (e.up π) + (((v * ((D (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) = ((z : ℤ) : ZMod (q (e.up π))) := by
    rw [hz]; push_cast; rw [ZMod.natCast_zmod_val]
  have h_mem_hyp_2062 : e.combinatoricsGraphDef_2 v D π = z / (q (e.up π) : ℤ) := rfl
  rw [h_coeff_eq_hyp_48, h_mem_hyp_2062]
  have hv' : (((((z : ℤ) : ZMod (q (e.up π))).val : ℕ)) : ZMod (Q (e.up π))) = ((z % (q (e.up π) : ℤ) : ℤ) : ZMod (Q (e.up π))) := by
    rw [← ZMod.val_intCast]; push_cast; rfl
  rw [hv']
  have key : ((z % (q (e.up π) : ℤ) + (q (e.up π) : ℤ) * (z / (q (e.up π) : ℤ)) : ℤ) : ZMod (Q (e.up π))) = ((z : ℤ) : ZMod (Q (e.up π))) := by
    rw [Int.emod_def]; ring_nf
  rw [hz] at key
  push_cast at key ⊢
  linear_combination -key

def IsConvexMeasureLtPred38 (a : ℕ) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) (D : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) : ℤ :=
  ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)

theorem zmod_eq_lem_164 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (h_le_hyp_7376 : e.MatrixLinearNs364 a Q)
    (haq : e.MatrixLinearNs364 a q) (wi : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) (D : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl)
    (mvpoly_poly_ideal_exists_lem_42 : (X' (e.up π)).val + (D (e.up π)).val < e.matrix_linear_prop_lem_860 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.matrix_linear_prop_lem_860 a Q (e.lo π)) :
    e.ex a wi (IsZmodZmodEqPred20 X' D) (e.lo π) =
      e.ex a wi X' (e.lo π) + ((((e.convexMeasureDef_160 a D π : ℕ) : ℤ) - a * e.IsConvexMeasureLtPred38 a X' D π : ℤ) : ZMod (Q (e.lo π))) := by
  rw [CoreArithmeticNs2156.combinatorics_graph_eq_lem_158, CoreArithmeticNs2156.combinatorics_graph_eq_lem_158, ← Int.cast_natCast (e.convexMeasureDef_160 a (IsZmodZmodEqPred20 X' D) π),
    CoreArithmeticNs2156.core_arithmetic_eq_lem_432 e X' D π mvpoly_poly_ideal_exists_lem_42 hlo]
  unfold IsConvexMeasureLtPred38
  push_cast
  ring

theorem zmod_eq_lem_106 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (h_le_hyp_7376 : e.MatrixLinearNs364 a Q)
    (haq : e.MatrixLinearNs364 a q) (wi : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a Q)) (D : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl)
    (mvpoly_poly_ideal_exists_lem_42 : (X' (e.up π)).val + (D (e.up π)).val < e.matrix_linear_prop_lem_860 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.matrix_linear_prop_lem_860 a Q (e.lo π)) :
    e.ex a wi (IsZmodZmodEqPred20 X' D) (e.up π) =
      e.ex a wi X' (e.up π) + ((e.convexMeasureDef_702 a wi D π + e.IsConvexMeasureLtPred38 a X' D π * (1 + wi * a) : ℤ) : ZMod (Q (e.up π))) := by
  have ha0 : 0 < a := h_le_hyp_7376.1
  have hd := congrArg (Nat.cast : ℕ → ℤ) (CoreArithmeticNs2156.core_arithmetic_eq_lem_2538 (X' (e.up π)).val (D (e.up π)).val a ha0)
  push_cast at hd
  rw [CoreArithmeticNs2156.exp_eq_zero_lem, CoreArithmeticNs2156.exp_eq_zero_lem]
  have hU : e.convexMeasureDef_702 a wi (IsZmodZmodEqPred20 X' D) π =
      e.convexMeasureDef_702 a wi X' π + (e.convexMeasureDef_702 a wi D π + e.IsConvexMeasureLtPred38 a X' D π * (1 + wi * a)) := by
    simp only [convexMeasureDef_702, CoreArithmeticNs2156.core_arithmetic_eq_lem_432 e X' D π mvpoly_poly_ideal_exists_lem_42 hlo, CoreArithmeticNs2156.core_arithmetic_eq_lem_15032 X' D _ mvpoly_poly_ideal_exists_lem_42,
      CoreArithmeticNs2156.core_arithmetic_eq_lem_15032 X' D _ hlo]
    unfold IsConvexMeasureLtPred38
    push_cast at hd ⊢
    linear_combination hd
  rw [hU]
  push_cast
  ring

theorem zmod_eq_lem_1060 {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (wi : ℤ)
    (X' : Box (e.matrix_linear_prop_lem_860 a Q)) (D : Box (e.matrix_linear_prop_lem_860 a q)) (i : h_step_hyp_49496)
    (h : (X' (e (Sum.inr i))).val + (D (e (Sum.inr i))).val < e.matrix_linear_prop_lem_860 a Q (e (Sum.inr i))) :
    e.ex a wi (IsZmodZmodEqPred20 X' D) (e (Sum.inr i)) =
      e.ex a wi X' (e (Sum.inr i)) + (((D (e (Sum.inr i))).val : ℕ) : ZMod (Q (e (Sum.inr i)))) := by
  have hD : (D (e (Sum.inr i))).val < e.matrix_linear_prop_lem_860 a Q (e (Sum.inr i)) := by omega
  simp only [ex, Equiv.symm_apply_apply, IsZmodZmodEqPred20]
  rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt hD]
  · push_cast; rfl
  · exact h

end Action

theorem convex_measure_le_of_zmod_lem_124 {Q q : ℕ} [NeZero Q] [NeZero q] (B : towerBound → ZMod Q) (D : towerBound → ZMod q)
    (h : MatrixLinearNs1134 fun o => (B o, D o)) : card_abs_prod_le_lem (fun o => Q ≤ (B o).val + (D o).val) ≤ (q : ℝ) / Q := by
  exact ConvexMeasureNs2018.convex_measure_le_of_zmod_lem_168 B D h (fun d => d.val) (G := q) (fun d => (ZMod.val_lt d).le)

end ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphPairNs
