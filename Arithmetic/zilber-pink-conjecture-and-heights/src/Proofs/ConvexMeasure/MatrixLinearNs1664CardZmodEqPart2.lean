module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodLePred2Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1664ConvexMeasureEqPart4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

theorem card_zmod_eq_lem_24 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (by rw [ZMod.card])
theorem prime_zmod_exists_lem_2 : (2 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).two_le
theorem card_zmod_exists_lem_4 (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have := (Fact.out : p.Prime).two_le
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ, card_zmod_eq_lem_24]; omega) :
      ({s, t} : Finset _).card < Finset.univ.card)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2⟩
theorem convex_measure_exists_of_zmod_lem_4 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, hst, -⟩ := card_zmod_exists_lem_4 s s
  obtain ⟨u, artin_galois_eq_lem_9628, htu⟩ := card_zmod_exists_lem_4 s t
  exact ⟨t, u, hst, artin_galois_eq_lem_9628, htu⟩
theorem sum_mem_lem_1212 (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  simp [card_zmod_eq_lem_24]

variable {X Y Z L : ConvexMeasureNs34 a}

theorem convex_measure_eq_lem_6982 (X Y : ConvexMeasureNs34 a) : convex_measure_eq_lem_828 X Y = convex_measure_eq_lem_828 Y X := convex_measure_eq_lem_500 _ _
theorem convex_measure_eq_lem_4916 (s t : ℝ≥0) (X Y : ConvexMeasureNs34 a) :
    convex_measure_eq_lem_828 (s • X) (t • Y) = s * t * convex_measure_eq_lem_828 X Y := convex_measure_le_lem_1476 s t (X.f 0) (Y.f 0)
theorem convex_measure_eq_lem_2292 (s : ℝ≥0) (X Y : ConvexMeasureNs34 a) : convex_measure_eq_lem_828 (s • X) Y = s * convex_measure_eq_lem_828 X Y :=
  convex_measure_eq_lem_1146 s (X.f 0) (Y.f 0)
theorem convex_measure_eq_lem_5060 (t : ℝ≥0) (X Y : ConvexMeasureNs34 a) : convex_measure_eq_lem_828 X (t • Y) = t * convex_measure_eq_lem_828 X Y :=
  convex_measure_eq_lem_5064 t (X.f 0) (Y.f 0)
theorem convex_measure_le_lem_4158 (X : ConvexMeasureNs34 a) : convex_measure_eq_lem_828 X X = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := convex_measure_eq_zero_lem_266 _
theorem convex_measure_ne_lem_34 (h : ConvexMeasureNs92 X Y) (s) : tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 s) = convex_measure_eq_lem_828 X Y / 2 := by
  classical
  rw [h.matrix_linear_eq_lem_4708, if_pos rfl]
theorem convex_measure_eq_lem_7516 (h : ConvexMeasureNs92 X Y) {s t} (hst : s ≠ t) :
    tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) = -convex_measure_eq_lem_828 X Y / 2 := by
  classical
  rw [h.matrix_linear_eq_lem_4708, if_neg hst]
theorem convex_measure_eq_lem_1862 (X : ConvexMeasureNs34 a) (s) : norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 s) ^ 2 = convex_measure_eq_lem_828 X X / 2 := by
  rw [← convex_measure_eq_zero_lem_266]
  exact convex_measure_ne_lem_34 X.matrix_linear_eq_lem_12230 s
theorem convex_measure_eq_lem_4784 (h : ConvexMeasureNs92 X Y) {s t} (hst : s ≠ t) : ConvexMeasureNs1122 (Y.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) (X.convex_measure_eq_lem_6218 s) := by
  rw [ConvexMeasureNs1122, convex_measure_ne_lem_34 h, convex_measure_eq_lem_7516 h hst]
  ring
theorem convex_measure_eq_lem_3046 (h : ConvexMeasureNs92 X Y) (s) :
    dist (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 s) ^ 2 = (convex_measure_eq_lem_828 X X + convex_measure_eq_lem_828 Y Y - 2 * convex_measure_eq_lem_828 X Y) / 2 := by
  rw [abs_le_lem_16, convex_measure_eq_lem_1862, convex_measure_eq_lem_1862, convex_measure_ne_lem_34 h]
  ring
theorem convex_measure_eq_lem_4040 (h : ConvexMeasureNs92 X Y) (s t) :
    dist (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 s) = dist (X.convex_measure_eq_lem_6218 t) (Y.convex_measure_eq_lem_6218 t) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [convex_measure_eq_lem_3046 h, convex_measure_eq_lem_3046 h])

variable [Algebra (ZMod p) K]

def convexMeasureDef_462 (X : ConvexMeasureNs34 a) (v : OnePoint K) : M.F := X.convex_measure_eq_lem_6218 (Function.invFun (linear_recurrence_le_lem p) v)

theorem convex_measure_eq_lem_3790 (X : ConvexMeasureNs34 a) (s) : convexMeasureDef_462 X (linear_recurrence_le_lem p s) = X.convex_measure_eq_lem_6218 s := by
  rw [convexMeasureDef_462, Function.leftInverse_invFun (linear_recurrence_le_lem p).injective]
variable [Infinite K] [CharP K p] [PerfectRing K p]

def polynomial_rings_mem_of_has_deriv_deriv_lem (X : ConvexMeasureNs34 a) : CurveReduction p M := submoduleDef p (Finset.univ.map (linear_recurrence_le_lem p)) (convexMeasureDef_462 X)

def deg_ne_lem (X : ConvexMeasureNs34 a) (η : CurveReduction p M) : ℝ := ConvexMeasureNs1422.PolynomialRingsLemmasNs (Finset.univ.map (linear_recurrence_le_lem p)) (convexMeasureDef_462 X) η

theorem convex_measure_eq_lem_3452 (X : ConvexMeasureNs34 a) (η : CurveReduction p M) :
    deg_ne_lem X η = ∑ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (X.convex_measure_eq_lem_6218 s) η - η.matrix_linear_le_lem_12 := by
  rw [deg_ne_lem, ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_map]
  simp only [convex_measure_eq_lem_3790]
theorem convex_measure_eq_lem_3164 (X : ConvexMeasureNs34 a) (t) : (polynomial_rings_mem_of_has_deriv_deriv_lem X).convex_measure_eq_lem_120 t = X.star 1 t := by
  simp [polynomial_rings_mem_of_has_deriv_deriv_lem, convex_measure_eq_lem_6696, ConvexMeasureNs34.star, zmodZmodDef_176]
  rfl
theorem convex_measure_eq_lem_3802 (X : ConvexMeasureNs34 a) : norm_integral_eq_of_measurable_lem (polynomial_rings_mem_of_has_deriv_deriv_lem X) = X.S := by
  rw [ConvexMeasureNs34.S, ← convex_measure_eq_lem_3164, ConvexMeasureNs1422.convex_measure_eq_lem_4080]
theorem convex_measure_le_lem_2516 (X : ConvexMeasureNs34 a) : ConvexMeasureNs1422.ConvexMeasureNs996 (Finset.univ.map (linear_recurrence_le_lem p)) (convexMeasureDef_462 X) (polynomial_rings_mem_of_has_deriv_deriv_lem X) :=
  convex_measure_eq_lem_3984 p _ _
theorem convex_measure_le_lem_1108 (X : ConvexMeasureNs34 a) {η : CurveReduction p M} (h : η.ConvexMeasureNs310) : deg_ne_lem X η ≤ tensorLiouvilleDef_126 η (polynomial_rings_mem_of_has_deriv_deriv_lem X) :=
  (convex_measure_le_lem_2516 X).le η h
theorem convex_measure_le_lem_1640 (X : ConvexMeasureNs34 a) : deg_ne_lem X (polynomial_rings_mem_of_has_deriv_deriv_lem X) = X.S ^ 2 :=
  convex_measure_eq_lem_3802 X ▸ (convex_measure_le_lem_2516 X).eq
theorem linearRecurrenceDef_4 {R : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 X R) :
    X.S ^ 2 - R.S ^ 2 - 2 * (deg_ne_lem X (polynomial_rings_mem_of_has_deriv_deriv_lem R) - deg_ne_lem R (polynomial_rings_mem_of_has_deriv_deriv_lem R)) ≤
      2 * ((p + 1) * dist (X.convex_measure_eq_lem_6218 OnePoint.infty) (R.convex_measure_eq_lem_6218 OnePoint.infty)) ^ 2 := by
  have e := ((convex_measure_le_lem_2516 R).linearRecurrenceDef_4 (convex_measure_le_lem_2516 X)).2
  have hs : ∑ s, dist (convexMeasureDef_462 R (linear_recurrence_le_lem p s)) (convexMeasureDef_462 X (linear_recurrence_le_lem p s)) =
      (p + 1) * dist (X.convex_measure_eq_lem_6218 OnePoint.infty) (R.convex_measure_eq_lem_6218 OnePoint.infty) := by
    rw [← sum_mem_lem_1212]
    exact Finset.sum_congr rfl fun s _ => by rw [convex_measure_eq_lem_3790, convex_measure_eq_lem_3790, dist_comm, convex_measure_eq_lem_4040 h]
  rw [Finset.sum_map, hs, convex_measure_eq_lem_3802, convex_measure_eq_lem_3802] at e
  exact e
end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
