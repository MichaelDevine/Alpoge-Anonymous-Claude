module
public import Proofs.CoreArithmetic.CoreArithmeticNs2462CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs228

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticPointNs
open AnalyticZeroFree.CoreArithmeticNs2462

variable {e S : ℝ} {n i₀ : ℕ}

section Point

variable {x y : ℝ} {w : ℕ → ℝ}

theorem core_arithmetic_le_lem_3740 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) : i₀ + 3 ≤ n := by
  have h1 := H.prop_fld_2204
  have h2 : 0 < 1 / (2 * e) := by have := H.polynomial_rings_lt_lem_40; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

theorem core_arithmetic_eq_lem_32 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : CoreArithmeticNs2462.T e x y w i = 0 :=
  (CoreArithmeticNs2462.core_arithmetic_eq_zero_lem_694 H).2 i (by omega)

theorem core_arithmetic_eq_zero_lem_80 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : CoreArithmeticNs2462.ackermannBound e x y w i = 0 := by
  unfold CoreArithmeticNs2462.ackermannBound
  rw [core_arithmetic_eq_lem_32 H hi]
  split_ifs
  · rfl
  · exact min_eq_left H.val_fld_5790.le

theorem core_arithmetic_eq_zero_lem_608 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : CoreArithmeticNs2462.q e x y w n i = 0 := by
  unfold CoreArithmeticNs2462.q
  rw [core_arithmetic_eq_zero_lem_80 H hi, Finset.Ioo_eq_empty (show ¬ i < n by omega), Finset.sum_empty, add_zero]

theorem core_arithmetic_eq_zero_lem_104 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : CoreArithmeticNs2462.p e x y w n i = 0 := by
  unfold CoreArithmeticNs2462.p CoreArithmeticNs2462.tau_2
  rw [core_arithmetic_eq_zero_lem_608 H hi, core_arithmetic_eq_zero_lem_80 H hi, core_arithmetic_eq_lem_32 H hi]
  norm_num

theorem core_arithmetic_eq_zero_lem_94 (γ : ℝ) (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : CoreArithmeticNs3406.convexMeasureDef_308 γ e w i = 0 := by
  unfold CoreArithmeticNs3406.convexMeasureDef_308 CoreArithmeticNs3406.IsCoreArithmeticIffPred82
  rw [if_neg (show ¬ i = 0 by omega), hz (i - 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem core_arithmetic_eq_zero_lem_982 (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : CoreArithmeticNs3406.convexMeasureDef_146 e w i = 0 := by
  unfold CoreArithmeticNs3406.convexMeasureDef_146
  rw [hz (i + 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem core_arithmetic_le_lem_3876 (γ : ℝ) (hw : Antitone w) (i : ℕ) :
    CoreArithmeticNs3406.convexMeasureDef_308 γ e w (i + 1) ≤ CoreArithmeticNs3406.convexMeasureDef_308 γ e w i := by
  have h1 : CoreArithmeticNs3406.IsCoreArithmeticIffPred82 γ w (i + 1) = w i := by
    unfold CoreArithmeticNs3406.IsCoreArithmeticIffPred82
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  have h2 : w (i + 1) ≤ CoreArithmeticNs3406.IsCoreArithmeticIffPred82 γ w i := by
    unfold CoreArithmeticNs3406.IsCoreArithmeticIffPred82
    split_ifs with h
    · subst h
      have := hw (Nat.zero_le (0 + 1))
      linarith [le_max_right γ 0]
    · exact hw (by omega)
  unfold CoreArithmeticNs3406.convexMeasureDef_308
  exact max_le_max (by linarith) le_rfl

theorem core_arithmetic_le_lem_1878 (hw : Antitone w) (i : ℕ) : CoreArithmeticNs3406.convexMeasureDef_146 e w (i + 1) ≤ CoreArithmeticNs3406.convexMeasureDef_146 e w i := by
  unfold CoreArithmeticNs3406.convexMeasureDef_146
  exact max_le_max (by linarith [hw (Nat.le_succ i), hw (Nat.le_succ (i + 1))]) le_rfl

theorem core_arithmetic_le_lem_2502 (γ : ℝ) (hγ : γ ≤ 1) (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    CoreArithmeticNs3406.convexMeasureDef_308 γ e w i ≤ S + 1 := by
  have h1 : CoreArithmeticNs3406.IsCoreArithmeticIffPred82 γ w i ≤ S + 1 := by
    unfold CoreArithmeticNs3406.IsCoreArithmeticIffPred82
    split_ifs
    · linarith [hS 0, max_le hγ zero_le_one]
    · linarith [hS (i - 1)]
  unfold CoreArithmeticNs3406.convexMeasureDef_308
  exact max_le (by linarith [hS i]) (by linarith [hS 0])

theorem core_arithmetic_le_lem_4398 (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    CoreArithmeticNs3406.convexMeasureDef_146 e w i ≤ S + 1 := by
  unfold CoreArithmeticNs3406.convexMeasureDef_146
  exact max_le (by linarith [hS i, hS (i + 1)]) (by linarith [hS 0])

theorem core_arithmetic_eq_zero_lem_846 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 e x y w i = 0 :=
  core_arithmetic_eq_zero_lem_94 _ H.polynomial_rings_lt_lem_40 H.core_arithmetic_eq_zero_lem_84 (core_arithmetic_le_lem_3740 H) hi

theorem core_arithmetic_eq_zero_lem_494 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : CoreArithmeticNs2462.coreArithmeticDef_1234 e w i = 0 :=
  core_arithmetic_eq_zero_lem_982 H.polynomial_rings_lt_lem_40 H.core_arithmetic_eq_zero_lem_84 (core_arithmetic_le_lem_3740 H) hi

theorem core_arithmetic_eq_zero_lem_440 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : CoreArithmeticNs2462.coreArithmeticDef_942 e x y w n i = 0 := by
  unfold CoreArithmeticNs2462.coreArithmeticDef_942
  rw [core_arithmetic_eq_zero_lem_104 H hi, core_arithmetic_eq_zero_lem_846 H hi, core_arithmetic_eq_zero_lem_80 H hi]
  norm_num

theorem core_arithmetic_eq_zero_lem_192 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) {i : ℕ} (hi : n ≤ i) : CoreArithmeticNs2462.coreArithmeticDef_2510 e x y w n i = 0 := by
  unfold CoreArithmeticNs2462.coreArithmeticDef_2510
  rw [core_arithmetic_eq_zero_lem_608 H hi, core_arithmetic_eq_zero_lem_494 H hi, core_arithmetic_eq_zero_lem_80 H hi]
  norm_num

theorem core_arithmetic_le_lem_1284 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (i : ℕ) :
    CoreArithmeticNs2462.p e x y w n (i + 1) ≤ CoreArithmeticNs2462.p e x y w n i :=
  (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 H i).2.2.2.trans (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 H i).2.1

theorem core_arithmetic_le_lem_4908 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (i : ℕ) :
    CoreArithmeticNs2462.q e x y w n (i + 1) ≤ CoreArithmeticNs2462.q e x y w n i :=
  (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 H (i + 1)).2.1.trans (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 H i).2.2.2

theorem core_arithmetic_le_lem_5958 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    CoreArithmeticNs2462.absDef_274 e x y w n (i + 1) ≤ CoreArithmeticNs2462.absDef_274 e x y w n i :=
  (CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H i (by omega)).2.2.2.trans (CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H i (by omega)).2.2.1

theorem core_arithmetic_le_lem_1248 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    CoreArithmeticNs2462.IsConvexMeasureEqPred134 e x y w n (i + 1) ≤ CoreArithmeticNs2462.IsConvexMeasureEqPred134 e x y w n i :=
  (CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H (i + 1) hi).2.2.1.trans (CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H i (by omega)).2.2.2

theorem core_arithmetic_le_lem_2794 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    CoreArithmeticNs2462.a' e x y w n i ≤ S + 1 + n := by
  have h := CoreArithmeticNs2462.core_arithmetic_le_lem_2670 H i
  unfold CoreArithmeticNs2462.a'
  linarith [hS i]

theorem abs_le_lem_280 (i : ℕ) : CoreArithmeticNs2462.absDef_274 e x y w n i ≤ CoreArithmeticNs2462.a' e x y w n i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact min_le_left _ _

theorem core_arithmetic_le_lem_4336 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (hS : ∀ i, w i ≤ S) : (n : ℝ) ≤ S + 1 + n := by
  linarith [H.prop_fld_2124 0, hS 0]

theorem matrix_linear_le_lem_1802 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (hS : ∀ i, w i ≤ S) : 0 ≤ S + 1 + n := by
  linarith [H.prop_fld_2124 0, hS 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem core_arithmetic_le_lem_2496 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    CoreArithmeticNs2462.absDef_274 e x y w n i ≤ S + 1 + n :=
  (abs_le_lem_280 i).trans (core_arithmetic_le_lem_2794 H hS i)

theorem core_arithmetic_le_lem_5340 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (i : ℕ) :
    CoreArithmeticNs2462.coreArithmeticDef_942 e x y w n (i + 1) ≤ max (CoreArithmeticNs2462.coreArithmeticDef_942 e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (CoreArithmeticNs2462.core_arithmetic_eq_lem_16362 H (i + 1) hi).1, ← (CoreArithmeticNs2462.core_arithmetic_eq_lem_16362 H i (by omega)).1]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (core_arithmetic_le_lem_5958 H hi) _) le_rfl)
  · rw [core_arithmetic_eq_zero_lem_440 H hi]
    exact le_max_right _ _

theorem core_arithmetic_le_lem_4152 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (i : ℕ) :
    CoreArithmeticNs2462.coreArithmeticDef_2510 e x y w n (i + 1) ≤ max (CoreArithmeticNs2462.coreArithmeticDef_2510 e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (CoreArithmeticNs2462.core_arithmetic_eq_lem_16362 H (i + 1) hi).2, ← (CoreArithmeticNs2462.core_arithmetic_eq_lem_16362 H i (by omega)).2]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (core_arithmetic_le_lem_1248 H hi) _) le_rfl)
  · rw [core_arithmetic_eq_zero_lem_192 H hi]
    exact le_max_right _ _

theorem core_arithmetic_le_lem_3002 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    CoreArithmeticNs2462.coreArithmeticDef_942 e x y w n i ≤ S + 1 + n := by
  have h0 := core_arithmetic_le_lem_4336 H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (CoreArithmeticNs2462.core_arithmetic_eq_lem_16362 H i hi).1]
    have h1 := core_arithmetic_le_lem_2496 H hS i
    unfold CoreArithmeticNs2462.mvpolyPolyDef_720
    exact max_le (by linarith [H.polynomial_rings_lt_lem_40]) (matrix_linear_le_lem_1802 H hS)
  · rw [core_arithmetic_eq_zero_lem_440 H hi]
    exact matrix_linear_le_lem_1802 H hS

theorem core_arithmetic_le_lem_5080 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    CoreArithmeticNs2462.coreArithmeticDef_2510 e x y w n i ≤ S + 1 + n := by
  have h0 := core_arithmetic_le_lem_4336 H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (CoreArithmeticNs2462.core_arithmetic_eq_lem_16362 H i hi).2]
    have h1 := core_arithmetic_le_lem_2496 H hS i
    have h2 := (CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H i hi).2.2.1
    unfold CoreArithmeticNs2462.mvpolyPolyDef_720
    exact max_le (by linarith [H.polynomial_rings_lt_lem_40]) (matrix_linear_le_lem_1802 H hS)
  · rw [core_arithmetic_eq_zero_lem_192 H hi]
    exact matrix_linear_le_lem_1802 H hS

theorem core_arithmetic_le_lem_3446 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then CoreArithmeticNs2462.absDef_274 e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then CoreArithmeticNs2462.absDef_274 e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [core_arithmetic_le_lem_5958 H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem core_arithmetic_le_lem_3136 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then CoreArithmeticNs2462.IsConvexMeasureEqPred134 e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then CoreArithmeticNs2462.IsConvexMeasureEqPred134 e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [core_arithmetic_le_lem_1248 H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem mvpoly_poly_supp_exists_lem_12 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then CoreArithmeticNs2462.c' e x y w n (i + 1) else 0) ≤
      max (if i < n then CoreArithmeticNs2462.c' e x y w n i else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    unfold CoreArithmeticNs2462.c'
    exact le_max_of_le_left (by linarith [core_arithmetic_le_lem_1284 H i, H.sum_eq_lem_88 (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem core_arithmetic_le_lem_3888 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (i : ℕ) :
    (if i + 1 ≤ n then CoreArithmeticNs2462.a' e x y w n (i + 1) else 0) ≤
      max (if i ≤ n then CoreArithmeticNs2462.a' e x y w n i else 0) 0 := by
  rcases le_or_gt (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i ≤ n by omega)]
    unfold CoreArithmeticNs2462.a'
    exact le_max_of_le_left (by linarith [core_arithmetic_le_lem_4908 H i, H.sum_eq_lem_88 (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 ≤ n by omega)]
    exact le_max_right _ _

theorem core_arithmetic_le_lem_6200 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then CoreArithmeticNs2462.absDef_274 e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := core_arithmetic_le_lem_4336 H hS
  split_ifs with hi
  · linarith [core_arithmetic_le_lem_2496 H hS i]
  · exact matrix_linear_le_lem_1802 H hS

theorem core_arithmetic_le_lem_2754 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then CoreArithmeticNs2462.IsConvexMeasureEqPred134 e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := core_arithmetic_le_lem_4336 H hS
  split_ifs with hi
  · linarith [core_arithmetic_le_lem_2496 H hS i, (CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H i hi).2.2.1]
  · exact matrix_linear_le_lem_1802 H hS

theorem core_arithmetic_le_lem_1066 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then CoreArithmeticNs2462.c' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := core_arithmetic_le_lem_4336 H hS
  split_ifs with hi
  · unfold CoreArithmeticNs2462.c'
    linarith [hS i, (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 H i).2.2.1]
  · exact matrix_linear_le_lem_1802 H hS

theorem artin_galois_le_lem_954 (H : CoreArithmeticNs2462.MatrixLinearNs104 e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i ≤ n then CoreArithmeticNs2462.a' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := core_arithmetic_le_lem_4336 H hS
  split_ifs with hi
  · exact core_arithmetic_le_lem_2794 H hS i
  · exact matrix_linear_le_lem_1802 H hS

end Point

end AnalyticZeroFree.CoreArithmeticPointNs
