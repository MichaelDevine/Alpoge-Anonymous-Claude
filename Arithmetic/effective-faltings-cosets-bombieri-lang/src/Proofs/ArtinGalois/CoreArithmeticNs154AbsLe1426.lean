module

public import Proofs.MatrixLinear.CoreArithmeticNs154MatrixLinearIffPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart12

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {I : Type} [Fintype I]

theorem ArtinGaloisNs1612.abs_le_lem_1426 (F : ArtinGaloisNs1612 M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit} (hY : F.ArtinGaloisNs1492 h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l)) {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    ConvexMeasureNs2062.convexMeasureDef_34 (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w' Y)) (F.matrixLinearDef_1292 c' (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w Y))) ≤ 4 * val (F.E B) +
      2 * (IsCardSumLePred6 (fun n => F.E {k | n ≤ (-x) k}) s (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w' Y)) -
        IsCardSumLePred6 (fun n => F.E {k | n ≤ (-x) k}) s (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  have sum_ne_zero_of_abs_lem := ArtinGaloisNs1612.matrix_linear_le_lem_1388 hY H
  have convex_measure_le_lem_3234 := ArtinGaloisNs1612.matrix_linear_le_lem_1388 hY H₀
  have card : (0 : ℝ) ≤ s.card := s.card.cast_nonneg
  have h₁ := (F.matrix_linear_le_lem_846 (-x) _ _).trans sum_ne_zero_of_abs_lem
  have h₂ := F.abs_le_lem_2206 (-x) w' (F.matrixLinearDef_1292 w Y) s hs
  have h₃ := (card_le_lem_1216 (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem card)
  have h₄ := (card_le_lem_1216 (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left convex_measure_le_lem_3234 card)
  have h₅ := F.abs_le_lem_1128 w (F.matrixLinearDef_1292 w₀ Y) s fun n => {k | n ≤ (-x) k}
  rw [ArtinGaloisNs1612.matrix_linear_eq_lem_11832 (F.matrix_linear_eq_lem_4500 x _) hc', F.abs_le_lem_30, F.abs_le_lem_30]
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2826] at h₁
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w' Y)) (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w' (F.matrixLinearDef_1292 w Y)))
    (F.matrixLinearDef_1292 w' (F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w Y)))]

variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def polyPrimeDef (i : ℕ) : ConvexMeasureNs412 K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem artin_galois_eq_lem_7292 (f i : ℕ) (s : OnePoint K) :
    (polyPrimeDef K p i).up 1 ((ConvexMeasureNs412.convexMeasureDef_12 K p).matrix_linear_exists_of_poly_lem (f + i) s) = (ConvexMeasureNs412.convexMeasureDef_12 K p).matrix_linear_exists_of_poly_lem f s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe a =>
    refine congrArg OnePoint.some ?_
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one]
    exact (iterate_frobenius p i _).symm.trans
      (Function.RightInverse.iterate (frobeniusEquiv K p).apply_symm_apply i _)
theorem artin_galois_eq_lem_6924 (f : ℕ) : (ConvexMeasureNs412.convexMeasureDef_12 K p).matrix_linear_exists_of_poly_lem f (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ f)
theorem artin_galois_eq_lem_1234 (i : ℕ) : (polyPrimeDef K p i).up 1 (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ 1)

variable [Infinite K]
theorem artin_galois_eq_lem_6216 (f i : ℕ) {X : MatrixLinearNs1896 M} (hX : X.ConvexMeasureNs128) (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) :
    ConvexMeasureNs1758.convexMeasureDef_596 (f + i) (0 : K) c (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX) = (X.pull (polyPrimeDef K p i)).convexMeasureDef_436 (matrixDef_26 (0 : K)) c := by
  have det : (matrixDef_26 ((0 : K) : OnePoint K)).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have hX' : (X.pull (polyPrimeDef K p i)).ConvexMeasureNs128 := (X.combinatorics_graph_eq_lem_660 _).2.1.2 hX
  have e : ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX = ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) (f + i + 0) _ hX' := ConvexMeasureNs1758.ext fun s => by
    change X.convex_measure_eq_lem_120 _ = (X.pull (polyPrimeDef K p i)).convex_measure_eq_lem_120 _
    rw [MatrixLinearNs1896.matrix_eq_lem_2380 _ _ _ (convex_measure_ne_zero_lem_80 _), ← ConvexMeasureNs412.matrix_linear_lt_lem_428, add_zero, artin_galois_eq_lem_7292]
  rw [e, ConvexMeasureNs1758.convex_measure_eq_lem_2278, artin_galois_eq_lem_6924]
  exact MatrixLinearNs1896.convex_measure_eq_lem_4138 det _ c det (one_smul K _).symm _ 0 (by simp [ConvexMeasureNs20.smul]) (by simp [ConvexMeasureNs20.smul])
theorem ArtinGaloisNs1612.artin_galois_eq_of_abs_lem_6 {F : ArtinGaloisNs1612 M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ) {X : MatrixLinearNs1896 M}
    (hX : X.ConvexMeasureNs128) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : ConvexMeasureNs2026.ConvexMeasureNs20 M}
    (hc : F.CoreArithmeticNs42 c fun k => (p ^ i : ℕ) * x k + w k) : ConvexMeasureNs1758.convexMeasureDef_596 (f + i) (0 : K) c (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX) =
      F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w (F.IsAbsIffPred16 x R (X.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (0 : K)) _))) := by
  rw [artin_galois_eq_lem_6216, ArtinGaloisNs1612.matrix_linear_eq_lem_8500 hx X (polyPrimeDef K p i) _ hw hc, artin_galois_eq_lem_1234]
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
