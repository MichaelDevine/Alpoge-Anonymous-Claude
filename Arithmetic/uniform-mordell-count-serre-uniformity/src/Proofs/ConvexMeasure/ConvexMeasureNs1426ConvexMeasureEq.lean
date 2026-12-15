module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodLePred2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
variable {A B C W X Y Z : ConvexMeasureNs34 a}

theorem convex_measure_eq_lem_6982 (A B : ConvexMeasureNs34 a) : convex_measure_eq_lem_828 A B = convex_measure_eq_lem_828 B A := convex_measure_eq_lem_500 _ _
theorem convex_measure_le_lem_4158 (A : ConvexMeasureNs34 a) : convex_measure_eq_lem_828 A A = norm_integral_eq_of_measurable_lem (A.f 0) ^ 2 := convex_measure_eq_zero_lem_266 _
theorem convex_measure_le_lem_1754 (A : ConvexMeasureNs34 a) : 0 ≤ convex_measure_eq_lem_828 A A := by rw [convex_measure_le_lem_4158]; positivity
theorem convex_measure_eq_lem_2292 (c : ℝ≥0) (A B : ConvexMeasureNs34 a) : convex_measure_eq_lem_828 (c • A) B = c * convex_measure_eq_lem_828 A B := convex_measure_eq_lem_1146 c _ _
theorem convex_measure_eq_lem_5060 (c : ℝ≥0) (A B : ConvexMeasureNs34 a) : convex_measure_eq_lem_828 A (c • B) = c * convex_measure_eq_lem_828 A B := convex_measure_eq_lem_5064 c _ _
theorem convex_measure_eq_lem_6846 {A' B' : ConvexMeasureNs34 a} (h : Eqv A A') (h' : Eqv B B') : convex_measure_eq_lem_828 A B = convex_measure_eq_lem_828 A' B' := by
  rw [convex_measure_eq_lem_828, h.1, h'.1]
theorem tensor_liouville_eq_lem_746 (A : ConvexMeasureNs34 a) : Eqv A A := ⟨rfl, rfl⟩
theorem tensor_liouville_eq_lem_148 (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem tensor_liouville_eq_lem_122 (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem convex_measure_eq_lem_2526 (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) := ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem convex_measure_eq_lem_32 {Z' : ConvexMeasureNs34 a} (h : ConvexMeasureNs1172 X Y Z) (h' : ConvexMeasureNs1172 X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem convex_measure_eq_lem_7078 (h : ConvexMeasureNs92 A B) (c : ℝ≥0) : ConvexMeasureNs92 (c • A) B := by
  simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using h.smul c 1
theorem convex_measure_eq_lem_284 (h : ConvexMeasureNs92 A B) (c : ℝ≥0) : ConvexMeasureNs92 A (c • B) := (convex_measure_eq_lem_7078 h.symm c).symm
theorem convex_measure_eq_lem_1900 (h : ConvexMeasureNs1172 X Y Z) (hX : ConvexMeasureNs92 X W) (hY : ConvexMeasureNs92 Y W) : convex_measure_eq_lem_828 W Z = convex_measure_eq_lem_828 W X + convex_measure_eq_lem_828 W Y := by
  rw [convex_measure_eq_lem_6982 W, convex_measure_eq_lem_6982 W, convex_measure_eq_lem_6982 W, h.convex_measure_eq_lem_828 hX hY]
theorem convex_measure_eq_lem_2404 (h : ConvexMeasureNs1172 X Y Z) : ConvexMeasureNs92 Z X := h.convex_measure_eq_lem_100 (matrix_linear_eq_lem_12230 X) h.1.symm
theorem convex_measure_eq_lem_5288 (h : ConvexMeasureNs1172 X Y Z) : ConvexMeasureNs92 Z Y := h.convex_measure_eq_lem_100 h.1 (matrix_linear_eq_lem_12230 Y)

theorem convex_measure_eq_lem_7076 (A B : ConvexMeasureNs34 a) : dist (A.f 0) (B.f 0) ^ 2 = convex_measure_eq_lem_828 A A + convex_measure_eq_lem_828 B B - 2 * convex_measure_eq_lem_828 A B := by
  rw [abs_le_lem_16, convex_measure_le_lem_4158, convex_measure_le_lem_4158]
theorem core_arithmetic_ne_zero_lem_806 (h : ConvexMeasureNs92 A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, abs_le_lem_16, abs_le_lem_16, A.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 0),
    B.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 0), h.lin_indep_integral_zmod_eq_zero_lem (convex_measure_eq_lem_5268 0)]
theorem convex_measure_eq_zero_lem_1112 (h : ConvexMeasureNs92 A B) (h0 : convex_measure_eq_lem_828 A A + convex_measure_eq_lem_828 B B - 2 * convex_measure_eq_lem_828 A B ≤ 0) : Eqv A B := by
  have hf : dist (A.f 0) (B.f 0) = 0 := by
    rw [← convex_measure_eq_lem_7076] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))
  exact ⟨dist_eq_zero.1 hf, dist_eq_zero.1 ((core_arithmetic_ne_zero_lem_806 h).trans hf)⟩
theorem convex_measure_prop_lem_126 {X' Y' Z' : ConvexMeasureNs34 a} (h : ConvexMeasureNs1172 X Y Z) (hX : Eqv X X') (hY : Eqv Y Y') (IsConvexMeasureExistsPred82 : Eqv Z Z') :
    ConvexMeasureNs1172 X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← hX.1, ← hY.1, ← IsConvexMeasureExistsPred82.1, h.2.1], by rw [← hX.2, ← hY.2, ← IsConvexMeasureExistsPred82.2, h.2.2]⟩
theorem convex_measure_prop_lem_1096 (hAB : ConvexMeasureNs92 A B) (hAC : ConvexMeasureNs92 A C) (hBC : ConvexMeasureNs92 B C) (h₁ : convex_measure_eq_lem_828 C A = convex_measure_eq_lem_828 A A + convex_measure_eq_lem_828 B A)
    (h₂ : convex_measure_eq_lem_828 C B = convex_measure_eq_lem_828 A B + convex_measure_eq_lem_828 B B) (h₃ : convex_measure_eq_lem_828 C C = convex_measure_eq_lem_828 A C + convex_measure_eq_lem_828 B C) : ConvexMeasureNs1172 A B C := by
  have hs := convex_measure_eq_lem_3594 hAB
  refine convex_measure_prop_lem_126 hs (tensor_liouville_eq_lem_746 _) (tensor_liouville_eq_lem_746 _) (convex_measure_eq_zero_lem_1112 (hs.convex_measure_eq_lem_100 hAC hBC) ?_)
  rw [hs.convex_measure_eq_lem_828 hAC hBC, hs.convex_measure_eq_lem_828 (convex_measure_eq_lem_2404 hs).symm (convex_measure_eq_lem_5288 hs).symm,
    convex_measure_eq_lem_1900 hs (matrix_linear_eq_lem_12230 A) hAB.symm, convex_measure_eq_lem_1900 hs hAB (matrix_linear_eq_lem_12230 B)]
  linarith [convex_measure_eq_lem_6982 A C, convex_measure_eq_lem_6982 B C]
theorem convex_measure_le_lem_2764 (h : ConvexMeasureNs92 A B) : ConvexMeasureNs1172 A ((0 : ℝ≥0) • B) A :=
  ⟨convex_measure_eq_lem_284 h 0, by simp, by simp⟩
theorem convex_measure_eq_lem_3786 (h : ConvexMeasureNs92 A B) (h0 : convex_measure_eq_lem_828 A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  convex_measure_eq_zero_lem_1112 (convex_measure_eq_lem_284 h 0) (by simpa [convex_measure_eq_lem_2292, convex_measure_eq_lem_5060] using h0)
theorem convex_measure_prop_lem_282 {P D D' V R R' : ConvexMeasureNs34 a} (h : ConvexMeasureNs1172 P D R) (h' : ConvexMeasureNs1172 P D' R') (hV : ConvexMeasureNs1172 R V R') :
    ConvexMeasureNs1172 D V D' := by
  have h_eq_hyp_1778 := (convex_measure_eq_lem_2404 hV).symm
  have hP : ∀ {W}, ConvexMeasureNs92 P W → ConvexMeasureNs92 R W → ConvexMeasureNs92 R' W → ConvexMeasureNs92 D W ∧ ConvexMeasureNs92 V W ∧ ConvexMeasureNs92 D' W ∧
      convex_measure_eq_lem_828 D' W = convex_measure_eq_lem_828 D W + convex_measure_eq_lem_828 V W := fun {W} h₁ h₂ h₃ => by
    have hD := h.convex_measure_eq_lem_5748 h₁ h₂
    have hV' := hV.convex_measure_eq_lem_5748 h₂ h₃
    have hD' := h'.convex_measure_eq_lem_5748 h₁ h₃
    refine ⟨hD, hV', hD', ?_⟩
    linarith [h.convex_measure_eq_lem_828 h₁ hD, hV.convex_measure_eq_lem_828 h₂ hV', h'.convex_measure_eq_lem_828 h₁ hD']
  have a₁ := hP (matrix_linear_eq_lem_12230 P) (convex_measure_eq_lem_2404 h) (convex_measure_eq_lem_2404 h')
  have a₂ := hP (convex_measure_eq_lem_2404 h).symm (matrix_linear_eq_lem_12230 R) h_eq_hyp_1778.symm
  have a₃ := hP (convex_measure_eq_lem_2404 h').symm h_eq_hyp_1778 (matrix_linear_eq_lem_12230 R')
  have b₁ := hP a₁.1.symm a₂.1.symm a₃.1.symm
  have b₂ := hP a₁.2.1.symm a₂.2.1.symm a₃.2.1.symm
  have b₃ := hP a₁.2.2.1.symm a₂.2.2.1.symm a₃.2.2.1.symm
  exact convex_measure_prop_lem_1096 b₂.1 b₃.1 b₃.2.1 b₁.2.2.2 b₂.2.2.2 b₃.2.2.2

private theorem tendsto_eq_lem_540 {E : Type*} [MetricSpace E] [CoreArithmeticNs3666 E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => tensorLiouvilleDef_126 (x n) (y n)) atTop (𝓝 (tensorLiouvilleDef_126 x' y')) := by
  simpa only [Function.comp_def] using (cont_eq_lem_206.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem tendsto_eq_lem_238 {E : Type*} [MetricSpace E] [CoreArithmeticNs3666 E] [CoreArithmeticNs176 E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (convex_measure_le_of_cont_lem_2.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def MatrixLinearNs2860 (A : ℕ → ConvexMeasureNs34 a) (B : ConvexMeasureNs34 a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem tendsto_eq_lem_6 (B : ConvexMeasureNs34 a) : MatrixLinearNs2860 (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem MatrixLinearNs2860.convex_measure_eq_lem_828 {A : ℕ → ConvexMeasureNs34 a} (h : MatrixLinearNs2860 A B) (W : ConvexMeasureNs34 a) :
    Tendsto (fun n => convex_measure_eq_lem_828 (A n) W) atTop (𝓝 (convex_measure_eq_lem_828 B W)) :=
  tendsto_eq_lem_540 h.1 tendsto_const_nhds
theorem MatrixLinearNs2860.convex_measure_le_lem_4158 {A : ℕ → ConvexMeasureNs34 a} (h : MatrixLinearNs2860 A B) :
    Tendsto (fun n => ConvexMeasureNs34.convex_measure_eq_lem_828 (A n) (A n)) atTop (𝓝 (ConvexMeasureNs34.convex_measure_eq_lem_828 B B)) :=
  tendsto_eq_lem_540 h.1 h.1
theorem MatrixLinearNs2860.shift {A : ℕ → ConvexMeasureNs34 a} (h : MatrixLinearNs2860 A B) (k : ℕ) : MatrixLinearNs2860 (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem convex_measure_eq_of_tendsto_lem_12 {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → ConvexMeasureNs34 a} (hc : Tendsto c atTop (𝓝 c')) (h : MatrixLinearNs2860 A B) :
    MatrixLinearNs2860 (fun n => c n • A n) (c' • B) :=
  ⟨(CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto (c', B.f 0)).comp (hc.prodMk_nhds h.1),
    (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto (c', B.h 0)).comp (hc.prodMk_nhds h.2)⟩
theorem convex_measure_prop_lem_902 {X Y Z : ℕ → ConvexMeasureNs34 a} {X' Y' Z' : ConvexMeasureNs34 a} (h : ∀ n, ConvexMeasureNs1172 (X n) (Y n) (Z n))
    (h' : ConvexMeasureNs1172 X' Y' Z') (hX : MatrixLinearNs2860 X X') (hY : MatrixLinearNs2860 Y Y') : MatrixLinearNs2860 Z Z' := by
  constructor
  · simp only [(h _).2.1, h'.2.1]
    exact tendsto_eq_lem_238 hX.1 hY.1
  · simp only [(h _).2.2, h'.2.2]
    exact tendsto_eq_lem_238 hX.2 hY.2
theorem convex_measure_prop_lem_326 {X Y : ℕ → ConvexMeasureNs34 a} {X' Y' : ConvexMeasureNs34 a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (h_step_hyp_30444 : ∀ m n, ConvexMeasureNs92 (X m) (X n)) (hXY : ∀ m n, ConvexMeasureNs92 (X m) (Y n)) (h_step_hyp_18690 : ∀ m n, ConvexMeasureNs92 (Y m) (Y n))
    (hX : MatrixLinearNs2860 X X') (hY : MatrixLinearNs2860 Y Y') : Le X' Y' := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  exact Le.convex_measure_prop_of_tendsto_lem_14 (fun n => hk (n + k) (Nat.le_add_left k n)) (fun _ _ => h_step_hyp_30444 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => h_step_hyp_18690 _ _) (hX.shift k) (hY.shift k)

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem convex_measure_le_lem_540 {R D π : ConvexMeasureNs34 a} (hX : ConvexMeasureNs1172 R D X) (hA : ConvexMeasureNs1172 R C A) (h_step_hyp_31534 : ConvexMeasureNs92 X A) (hR : ConvexMeasureNs92 R π)
    (h_step_hyp_33332 : ConvexMeasureNs92 X π) (h_step_hyp_62002 : ConvexMeasureNs92 A π) : IsZmodLePred2 X A π ≤ (convex_measure_eq_lem_828 X π - convex_measure_eq_lem_828 A π) / 2 + convex_measure_eq_lem_828 C π := by
  have hD := hX.convex_measure_eq_lem_5748 hR h_step_hyp_33332
  have hC := hA.convex_measure_eq_lem_5748 hR h_step_hyp_62002
  have hXR := convex_measure_eq_lem_2404 hX
  have hXC := (hA.convex_measure_eq_lem_5748 hXR.symm h_step_hyp_31534.symm).symm
  have h := convex_measure_le_lem_1682 (convex_measure_le_lem_2764 (matrix_linear_eq_lem_12230 X)) hA hXR hXC (convex_measure_eq_lem_7078 hXR 0) (convex_measure_eq_lem_7078 hXC 0) π
  rw [convex_measure_le_lem_3634 hX hD, convex_measure_eq_lem_2722 _ C, convex_measure_le_lem_3634 (convex_measure_le_lem_2764 hXC.symm).symm hC] at h
  linarith [hX.convex_measure_eq_lem_828 hR hD, hA.convex_measure_eq_lem_828 hR hC]
theorem convex_measure_eq_lem_6030 (h : A.ConvexMeasureNs1760) : A.S ^ 2 = (p - 1) ^ 2 * convex_measure_eq_lem_828 A A / 2 := by
  classical
  have h₁ := (matrix_linear_eq_lem_12230 A).matrix_linear_eq_lem_4708 OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, convex_measure_eq_zero_lem_266] at h₁
  rw [S, h, mul_pow, h₁]
  ring
theorem convex_measure_le_lem_2474 [IsAlgClosed K] (hM : M.mass_2 = 1) {P R : ConvexMeasureNs34 a} (hP : P.ConvexMeasureNs1760) (hR : R.ConvexMeasureNs1760)
    (h : ConvexMeasureNs92 P R) : (p + 1) * convex_measure_eq_lem_828 P R ≤ p * convex_measure_eq_lem_828 P P + convex_measure_eq_lem_828 R R := by
  have h₁ := convex_measure_le_lem_3124 hM P hR
  have h₂ : P.S ^ 2 ≤ abelian_heights_eq_lem_3072 P R ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h₁ 2
  rw [convex_measure_eq_lem_6030 hP, convex_measure_eq_lem_4760 h, ← convex_measure_le_lem_4158, ← convex_measure_le_lem_4158] at h₂
  linarith

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
