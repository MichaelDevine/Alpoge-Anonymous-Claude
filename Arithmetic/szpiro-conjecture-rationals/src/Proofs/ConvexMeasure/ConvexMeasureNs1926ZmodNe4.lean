module

public import Proofs.ConvexMeasure.MatrixLinearNs370CardZmodEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666ConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X Y Z : ConvexMeasureNs34 a}

theorem zmod_ne_lem_4 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) := OnePoint.coe_injective.ne zero_ne_one
theorem zmod_ne_lem_90 : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := OnePoint.infty_ne_coe _
theorem zmod_eq_lem_100 : absZmodDef_34 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by
  change e p 0 + (0 : ZMod p) • e p 1 = _
  rw [_root_.zero_smul, add_zero]
theorem zmod_eq_lem_692 : absZmodDef_34 ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by
  change e p 0 + (1 : ZMod p) • e p 1 = _
  rw [_root_.one_smul]
theorem zmod_eq_lem_298 : absZmodDef_42 ((1 : ZMod p) : OnePoint (ZMod p)) = IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1 := by
  change (1 : ZMod p) • IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1 = _
  rw [_root_.one_smul]
theorem zmod_exists_lem_4 (X : ConvexMeasureNs34 a) : X.H (absZmodDef_42 ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  change X.H ((0 : ZMod p) • IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1) = _
  rw [_root_.zero_smul, zero_sub, ← neg_one_smul (ZMod p), X.convex_measure_ne_zero_lem_106 _ _ (neg_ne_zero.2 one_ne_zero)]

theorem convex_measure_eq_of_zmod_lem_16 {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : MatrixLinearNs2728 p, ∀ X : ConvexMeasureNs34 a,
      a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 s) = X.convex_measure_eq_lem_6218 s' ∧ a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 t) = X.convex_measure_eq_lem_6218 t' ∧ a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 u) = X.convex_measure_eq_lem_6218 u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, h⟩ := MatrixLinearNs2728.zmod_ne_zero_of_matrix_lem h₁ h₂ h₃ h₁' h₂' h₃'
  have move : ∀ (X : ConvexMeasureNs34 a) c, a.convexMeasureDef_370 g (X.convex_measure_eq_lem_6218 c) = X.convex_measure_eq_lem_6218 (π c) := fun X c => by
    obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h c
    rw [convex_measure_eq_lem_6890, e, e', X.convex_measure_eq_lem_2454 r _ hr, X.convex_measure_ne_zero_lem_106 r' _ hr', convex_measure_eq_lem_6218]
  exact ⟨g, fun X => by simp only [move, hs, ht, hu, and_self]⟩
theorem core_arithmetic_eq_lem_24402 (g : MatrixLinearNs2728 p) (x y : M.F) : a.convexMeasureDef_370 g (x ⊞₂ y) = a.convexMeasureDef_370 g x ⊞₂ a.convexMeasureDef_370 g y := convex_measure_eq_lem_1150 _ _ x y
theorem matrix_linear_eq_lem_2596 (g : MatrixLinearNs2728 p) (x y : M.F) : tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) = tensorLiouvilleDef_126 x y := convex_measure_eq_lem_2520 _ _ x y

theorem convex_measure_eq_lem_7516 (h : ConvexMeasureNs92 X Y) {s t} (hst : s ≠ t) : tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) = -convex_measure_eq_lem_828 X Y / 2 := by
  classical
  rw [h.matrix_linear_eq_lem_4708, ite_eq_right hst]
theorem convex_measure_eq_lem_4784 (h : ConvexMeasureNs92 X Y) {s t} (hst : s ≠ t) : ConvexMeasureNs1122 (Y.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) (X.convex_measure_eq_lem_6218 s) :=
  (Y.matrix_linear_eq_lem_6532 hst).convex_measure_iff_lem_44.1 (h.matrix_linear_prop_lem_2008 hst).1
theorem convex_measure_ne_lem_118 (h : ConvexMeasureNs92 X Y) {s t} (hst : s ≠ t) : ConvexMeasureNs1122 (Y.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 t) (X.convex_measure_eq_lem_6218 t) :=
  (Y.matrix_linear_eq_lem_6532 hst).convex_measure_iff_lem_44.1 (h.matrix_linear_prop_lem_2008 hst).2
theorem convex_measure_ne_lem_30 (h : ConvexMeasureNs92 Z X) {s t} (hst : s ≠ t) : Z.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 t ⊞₂ X.convex_measure_eq_lem_6218 s = Z.convex_measure_eq_lem_6218 s :=
  ConvexMeasureNs1122.witt_subspace_prop_lem_2 (X.matrix_linear_eq_lem_6532 hst.symm) (convex_measure_eq_lem_4784 h hst).symm
theorem convex_measure_eq_lem_7080 (h : ConvexMeasureNs92 Z X) {s t} (hst : s ≠ t) :
    tensorLiouvilleDef_126 (Z.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 t) (X.convex_measure_eq_lem_6218 s) = (convex_measure_eq_lem_828 Z X - convex_measure_eq_lem_828 X X) / 2 := by
  rw [convex_measure_eq_lem_500, ConvexMeasureNs1122.convex_measure_le_lem_3684 (X.matrix_linear_eq_lem_6532 hst.symm) (convex_measure_eq_lem_4784 h hst).symm (convex_measure_eq_lem_4784 X.matrix_linear_eq_lem_12230 hst).symm,
    convex_measure_eq_lem_7516 X.matrix_linear_eq_lem_12230 hst, convex_measure_eq_lem_500, h.convex_measure_eq_zero_lem_296]
  ring

def ConvexMeasureNs354 (Z X : ConvexMeasureNs34 a) : Prop := ∀ s t u, s ≠ t → s ≠ u → Z.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 t = Z.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 u

theorem convex_measure_eq_lem_5314 (h : ConvexMeasureNs92 Z X) {s t u} (hst : s ≠ t) (artin_galois_eq_lem_9628 : s ≠ u)
    (hN : -tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 u) (Z.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 t) ≤ (convex_measure_eq_lem_828 Z X - convex_measure_eq_lem_828 X X) / 2) :
    Z.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 t = Z.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 u := by
  have matrix_linear_eq_lem_3368 := X.matrix_linear_eq_lem_6532 artin_galois_eq_lem_9628
  refine matrix_linear_eq_lem_3368.witt_subspace_prop_lem_2 ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (le_antisymm (matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 _) ?_))
    (matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (h.matrix_linear_prop_lem_2008 artin_galois_eq_lem_9628).1 matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652) ?_
  · rw [convex_measure_eq_lem_7080 h hst, convex_measure_eq_lem_500]
    linarith
  · rw [convex_measure_ne_lem_30 h hst, convex_measure_ne_lem_30 h artin_galois_eq_lem_9628]

theorem ConvexMeasureNs354.det_sum_exists_lem (h : ConvexMeasureNs354 Z X) : ConvexMeasureNs354 Z.det_sum_exists_lem X.det_sum_exists_lem := by
  obtain ⟨γ, hγ⟩ := matrix_zmod_exists_lem_16 (K := K) (p := p)
  intro s t u hst artin_galois_eq_lem_9628
  simp only [hγ]
  exact h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne artin_galois_eq_lem_9628)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
