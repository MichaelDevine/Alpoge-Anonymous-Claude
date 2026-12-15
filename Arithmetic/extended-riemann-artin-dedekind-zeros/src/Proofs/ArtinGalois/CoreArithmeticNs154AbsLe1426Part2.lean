module

public import Proofs.MatrixLinear.CoreArithmeticNs154MatrixLinearIffPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart60

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {I : Type} [Fintype I]

theorem ArtinGaloisNs1612.abs_le_lem_1426 (F : ArtinGaloisNs1612 M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit}
    (hY : F.ArtinGaloisNs1492 h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l))
    {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    ConvexMeasureNs2062.convexMeasureDef_34 (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w' Y)) (F.matrixLinearDef_1292 c' (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w Y))) ≤ 4 * val (F.E B) +
      2 * (IsCardSumLePred6 (fun n => F.E {k | n ≤ (-x) k}) s (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w' Y)) -
        IsCardSumLePred6 (fun n => F.E {k | n ≤ (-x) k}) s (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  rw [ArtinGaloisNs1612.matrix_linear_eq_lem_11832 (F.matrix_linear_eq_lem_4500 x _) hc']
  rw [F.abs_le_lem_30, F.abs_le_lem_30]
  refine (ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _ (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w' (F.matrixLinearDef_1292 w Y))) _).trans ?_
  have sum_ne_zero_of_abs_lem := ArtinGaloisNs1612.matrix_linear_le_lem_1388 hY H
  have r := card_le_lem_1216 (fun n => F.E {k | n ≤ (-x) k}) s
  linarith [(F.matrix_linear_le_lem_846 (-x) _ _).trans ((ConvexMeasureNs2062.convex_measure_le_lem_2826 _ _).trans_le sum_ne_zero_of_abs_lem),
    F.abs_le_lem_2206 _ w' (F.matrixLinearDef_1292 w Y) _ hs,
    r (F.matrixLinearDef_1292 w' (F.matrixLinearDef_1292 w Y)) (F.matrixLinearDef_1292 w' Y), r (F.matrixLinearDef_1292 w (F.matrixLinearDef_1292 w₀ Y)) (F.matrixLinearDef_1292 w Y),
    mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem s.card.cast_nonneg,
    mul_le_mul_of_nonneg_left (ArtinGaloisNs1612.matrix_linear_le_lem_1388 hY H₀) s.card.cast_nonneg,
    F.abs_le_lem_1128 w (F.matrixLinearDef_1292 w₀ Y) s fun n => {k | n ≤ (-x) k}]
variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def polyPrimeDef (i : ℕ) : ConvexMeasureNs412 K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem artin_galois_eq_lem_7292 (f i : ℕ) (s : OnePoint K) :
    (polyPrimeDef K p i).up 1 ((ConvexMeasureNs412.convexMeasureDef_12 K p).matrix_linear_exists_of_poly_lem (f + i) s) = (ConvexMeasureNs412.convexMeasureDef_12 K p).matrix_linear_exists_of_poly_lem f s := by
  cases s with
  | infty => rfl
  | coe a =>
    exact congrArg _ (show iterateFrobeniusEquiv K p i ((frobeniusEquiv K p).symm^[f + i] a) =
      (frobeniusEquiv K p).symm^[f] a by
        rw [add_comm f i, Function.iterate_add_apply, iterateFrobeniusEquiv_def,
          iterate_frobeniusEquiv_symm_pow_p_pow])
theorem artin_galois_eq_lem_6924 (f : ℕ) : (ConvexMeasureNs412.convexMeasureDef_12 K p).matrix_linear_exists_of_poly_lem f (0 : K) = (0 : K) :=
  congrArg _ (show (frobeniusEquiv K p).symm^[f] 0 = 0 from Function.iterate_fixed (map_zero _) f)
theorem artin_galois_eq_lem_1234 (i : ℕ) : (polyPrimeDef K p i).up 1 (0 : K) = (0 : K) :=
  by simpa only [artin_galois_eq_lem_6924] using artin_galois_eq_lem_7292 p 0 i ((0 : K) : OnePoint K)
variable [Infinite K]
theorem artin_galois_eq_lem_6216 (f i : ℕ) {X : MatrixLinearNs1896 M} (hX : X.ConvexMeasureNs128) (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) :
    ConvexMeasureNs1758.convexMeasureDef_596 (f + i) (0 : K) c (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX) =
      (X.pull (polyPrimeDef K p i)).convexMeasureDef_436 (matrixDef_26 (0 : K)) c := by
  have hY := (X.combinatorics_graph_eq_lem_660 (polyPrimeDef K p i)).2.1.2 hX
  have e : ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX = ConvexMeasureNs1758.gen _ (f + i) _ hY :=
    ConvexMeasureNs1758.ext fun s => by
      show X.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 _) = (X.pull _).convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 _)
      rw [MatrixLinearNs1896.matrix_eq_lem_2380 _ _ _ (convex_measure_ne_zero_lem_80 _), ← ConvexMeasureNs412.matrix_linear_lt_lem_428, artin_galois_eq_lem_7292]
  have hc : c.smul ((ConvexMeasureNs412.convexMeasureDef_12 K p).q ^ 0) = c := by
    cases c
    simp [ConvexMeasureNs2026.ConvexMeasureNs20.smul]
  have g := ConvexMeasureNs1758.convex_measure_eq_lem_2278 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (f + i) (0 : K) c 0 _ hY
  rw [Nat.add_zero, artin_galois_eq_lem_6924, hc] at g
  exact e ▸ g
theorem ArtinGaloisNs1612.artin_galois_eq_of_abs_lem_6 {F : ArtinGaloisNs1612 M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ)
    {X : MatrixLinearNs1896 M} (hX : X.ConvexMeasureNs128) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : ConvexMeasureNs2026.ConvexMeasureNs20 M}
    (hc : F.CoreArithmeticNs42 c fun k => (p ^ i : ℕ) * x k + w k) :
    ConvexMeasureNs1758.convexMeasureDef_596 (f + i) (0 : K) c (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX) =
      F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w (F.IsAbsIffPred16 x R (X.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (0 : K)) _))) := by
  rw [artin_galois_eq_lem_6216, ArtinGaloisNs1612.matrix_linear_eq_lem_8500 hx X (polyPrimeDef K p i) (0 : K) hw hc, artin_galois_eq_lem_1234]
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
