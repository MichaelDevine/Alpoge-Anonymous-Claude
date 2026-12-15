module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodLePred2Part2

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
theorem convex_measure_eq_lem_2292 (c : ℝ≥0) (A B : ConvexMeasureNs34 a) : convex_measure_eq_lem_828 (c • A) B = c * convex_measure_eq_lem_828 A B :=
  convex_measure_eq_lem_1146 c _ _
theorem convex_measure_eq_lem_5060 (c : ℝ≥0) (A B : ConvexMeasureNs34 a) : convex_measure_eq_lem_828 A (c • B) = c * convex_measure_eq_lem_828 A B :=
  convex_measure_eq_lem_5064 c _ _
theorem convex_measure_eq_lem_6846 {A' B' : ConvexMeasureNs34 a} (h : Eqv A A') (h' : Eqv B B') : convex_measure_eq_lem_828 A B = convex_measure_eq_lem_828 A' B' := by
  rw [convex_measure_eq_lem_828, convex_measure_eq_lem_828, h.1, h'.1]
theorem tensor_liouville_eq_lem_746 (A : ConvexMeasureNs34 a) : Eqv A A := ⟨rfl, rfl⟩
theorem tensor_liouville_eq_lem_148 (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem tensor_liouville_eq_lem_122 (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem convex_measure_eq_lem_2526 (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) :=
  ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem convex_measure_eq_lem_32 {Z' : ConvexMeasureNs34 a} (h : ConvexMeasureNs1172 X Y Z) (h' : ConvexMeasureNs1172 X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem convex_measure_eq_lem_7078 (h : ConvexMeasureNs92 A B) (c : ℝ≥0) : ConvexMeasureNs92 (c • A) B := by
  simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using h.smul c 1
theorem convex_measure_eq_lem_284 (h : ConvexMeasureNs92 A B) (c : ℝ≥0) : ConvexMeasureNs92 A (c • B) := by
  simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using h.smul 1 c
theorem convex_measure_eq_lem_1900 (h : ConvexMeasureNs1172 X Y Z) (hX : ConvexMeasureNs92 X W) (hY : ConvexMeasureNs92 Y W) :
    convex_measure_eq_lem_828 W Z = convex_measure_eq_lem_828 W X + convex_measure_eq_lem_828 W Y := by
  rw [convex_measure_eq_lem_6982 W Z, h.convex_measure_eq_lem_828 hX hY, convex_measure_eq_lem_6982 X, convex_measure_eq_lem_6982 Y]
theorem convex_measure_eq_lem_2404 (h : ConvexMeasureNs1172 X Y Z) : ConvexMeasureNs92 Z X := (Le.convex_measure_eq_lem_100 ⟨Y, h⟩).symm
theorem convex_measure_eq_lem_5288 (h : ConvexMeasureNs1172 X Y Z) : ConvexMeasureNs92 Z Y := convex_measure_eq_lem_2404 h.symm
theorem convex_measure_eq_lem_7076 (A B : ConvexMeasureNs34 a) :
    dist (A.f 0) (B.f 0) ^ 2 = convex_measure_eq_lem_828 A A + convex_measure_eq_lem_828 B B - 2 * convex_measure_eq_lem_828 A B := by
  rw [abs_le_lem_16, convex_measure_le_lem_4158, convex_measure_le_lem_4158]
theorem core_arithmetic_ne_zero_lem_806 (h : ConvexMeasureNs92 A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [abs_le_lem_16, abs_le_lem_16, A.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 0), B.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 0),
      h.lin_indep_integral_zmod_eq_zero_lem (convex_measure_eq_lem_5268 0)])
theorem convex_measure_eq_zero_lem_1112 (h : ConvexMeasureNs92 A B) (h0 : convex_measure_eq_lem_828 A A + convex_measure_eq_lem_828 B B - 2 * convex_measure_eq_lem_828 A B ≤ 0) : Eqv A B := by
  have e : A.f 0 = B.f 0 := dist_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (convex_measure_eq_lem_7076 A B ▸ h0) (sq_nonneg _)))
  exact ⟨e, dist_eq_zero.1 (by rw [core_arithmetic_ne_zero_lem_806 h, e, dist_self])⟩
theorem convex_measure_prop_lem_126 {X' Y' Z' : ConvexMeasureNs34 a} (h : ConvexMeasureNs1172 X Y Z) (hX : Eqv X X') (hY : Eqv Y Y')
    (IsConvexMeasureExistsPred82 : Eqv Z Z') : ConvexMeasureNs1172 X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← IsConvexMeasureExistsPred82.1, ← hX.1, ← hY.1]; exact h.2.1,
    by rw [← IsConvexMeasureExistsPred82.2, ← hX.2, ← hY.2]; exact h.2.2⟩
theorem convex_measure_prop_lem_1096 (hAB : ConvexMeasureNs92 A B) (hAC : ConvexMeasureNs92 A C) (hBC : ConvexMeasureNs92 B C)
    (h₁ : convex_measure_eq_lem_828 C A = convex_measure_eq_lem_828 A A + convex_measure_eq_lem_828 B A) (h₂ : convex_measure_eq_lem_828 C B = convex_measure_eq_lem_828 A B + convex_measure_eq_lem_828 B B)
    (h₃ : convex_measure_eq_lem_828 C C = convex_measure_eq_lem_828 A C + convex_measure_eq_lem_828 B C) : ConvexMeasureNs1172 A B C := by
  have s := convex_measure_eq_lem_3594 hAB
  have e := convex_measure_eq_zero_lem_1112 (s.convex_measure_eq_lem_100 hAC hBC).symm (by
    linarith [convex_measure_eq_lem_1900 s hAC hBC, s.convex_measure_eq_lem_828 A.matrix_linear_eq_lem_12230 hAB.symm, s.convex_measure_eq_lem_828 hAB B.matrix_linear_eq_lem_12230,
      convex_measure_eq_lem_1900 s (convex_measure_eq_lem_2404 s).symm (convex_measure_eq_lem_5288 s).symm, convex_measure_eq_lem_6982 A C,
      convex_measure_eq_lem_6982 B C])
  exact ⟨hAB, e.1, e.2⟩
theorem convex_measure_le_lem_2764 (h : ConvexMeasureNs92 A B) : ConvexMeasureNs1172 A ((0 : ℝ≥0) • B) A :=
  ⟨convex_measure_eq_lem_284 h 0, by simp, by simp⟩
theorem convex_measure_eq_lem_3786 (h : ConvexMeasureNs92 A B) (h0 : convex_measure_eq_lem_828 A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  convex_measure_eq_zero_lem_1112 (convex_measure_eq_lem_284 h 0) (by simpa [convex_measure_eq_lem_2292, convex_measure_eq_lem_5060] using h0)
theorem convex_measure_prop_lem_282 {P D D' V R R' : ConvexMeasureNs34 a} (h : ConvexMeasureNs1172 P D R) (h' : ConvexMeasureNs1172 P D' R')
    (hV : ConvexMeasureNs1172 R V R') : ConvexMeasureNs1172 D V D' := by
  have h_step_hyp_10226 := (hV.convex_measure_eq_lem_5748 (convex_measure_eq_lem_2404 h) (convex_measure_eq_lem_2404 h')).symm
  have h_step_hyp_9514 := h.convex_measure_eq_lem_5748 h_step_hyp_10226 hV.1
  have h_step_hyp_45000 := (h'.convex_measure_eq_lem_5748 h.1 (h.convex_measure_eq_lem_5748 (convex_measure_eq_lem_2404 h').symm
    (convex_measure_eq_lem_2404 hV).symm).symm).symm
  have h_eq_hyp_708 := (h'.convex_measure_eq_lem_5748 h_step_hyp_10226 (convex_measure_eq_lem_5288 hV)).symm
  have lin : ∀ U, ConvexMeasureNs92 P U → ConvexMeasureNs92 D U → ConvexMeasureNs92 V U → ConvexMeasureNs92 D' U →
      convex_measure_eq_lem_828 D' U = convex_measure_eq_lem_828 D U + convex_measure_eq_lem_828 V U := fun U hP hD hV' hD' => by
    have hR := h.convex_measure_eq_lem_100 hP hD
    linarith [hV.convex_measure_eq_lem_828 hR hV', h.convex_measure_eq_lem_828 hP hD, h'.convex_measure_eq_lem_828 hP hD']
  exact convex_measure_prop_lem_1096 h_step_hyp_9514 h_step_hyp_45000 h_eq_hyp_708 (lin D h.1 D.matrix_linear_eq_lem_12230 h_step_hyp_9514.symm h_step_hyp_45000.symm)
    (lin V h_step_hyp_10226 h_step_hyp_9514 V.matrix_linear_eq_lem_12230 h_eq_hyp_708.symm)
    (lin D' h'.1 h_step_hyp_45000 h_eq_hyp_708 D'.matrix_linear_eq_lem_12230)
private theorem tendsto_eq_lem_540 {E : Type*} [MetricSpace E] [CoreArithmeticNs3666 E] [CoreArithmeticNs176 E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => tensorLiouvilleDef_126 (x n) (y n)) atTop (𝓝 (tensorLiouvilleDef_126 x' y')) := by
  simpa only [Function.comp_def] using (cont_eq_lem_206.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem tendsto_eq_lem_238 {E : Type*} [MetricSpace E] [CoreArithmeticNs3666 E] [CoreArithmeticNs176 E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using
    (CoreArithmeticNs3666.convex_measure_le_of_cont_lem_2.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def MatrixLinearNs2860 (A : ℕ → ConvexMeasureNs34 a) (B : ConvexMeasureNs34 a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem tendsto_eq_lem_6 (B : ConvexMeasureNs34 a) : MatrixLinearNs2860 (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem MatrixLinearNs2860.convex_measure_eq_lem_828 {A : ℕ → ConvexMeasureNs34 a} (h : MatrixLinearNs2860 A B) (W : ConvexMeasureNs34 a) :
    Tendsto (fun n => convex_measure_eq_lem_828 (A n) W) atTop (𝓝 (convex_measure_eq_lem_828 B W)) := tendsto_eq_lem_540 h.1 tendsto_const_nhds
theorem MatrixLinearNs2860.convex_measure_le_lem_4158 {A : ℕ → ConvexMeasureNs34 a} (h : MatrixLinearNs2860 A B) :
    Tendsto (fun n => ConvexMeasureNs34.convex_measure_eq_lem_828 (A n) (A n)) atTop (𝓝 (ConvexMeasureNs34.convex_measure_eq_lem_828 B B)) := tendsto_eq_lem_540 h.1 h.1
theorem MatrixLinearNs2860.shift {A : ℕ → ConvexMeasureNs34 a} (h : MatrixLinearNs2860 A B) (k : ℕ) : MatrixLinearNs2860 (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem convex_measure_eq_of_tendsto_lem_12 {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → ConvexMeasureNs34 a} (hc : Tendsto c atTop (𝓝 c'))
    (h : MatrixLinearNs2860 A B) : MatrixLinearNs2860 (fun n => c n • A n) (c' • B) :=
  ⟨(CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto _).comp (hc.prodMk_nhds h.1),
    (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto _).comp (hc.prodMk_nhds h.2)⟩
theorem convex_measure_prop_lem_902 {X Y Z : ℕ → ConvexMeasureNs34 a} {X' Y' Z' : ConvexMeasureNs34 a} (h : ∀ n, ConvexMeasureNs1172 (X n) (Y n) (Z n))
    (h' : ConvexMeasureNs1172 X' Y' Z') (hX : MatrixLinearNs2860 X X') (hY : MatrixLinearNs2860 Y Y') : MatrixLinearNs2860 Z Z' := by
  rw [MatrixLinearNs2860, h'.2.1, h'.2.2]
  exact ⟨(tendsto_eq_lem_238 hX.1 hY.1).congr fun n => (h n).2.1.symm,
    (tendsto_eq_lem_238 hX.2 hY.2).congr fun n => (h n).2.2.symm⟩
theorem convex_measure_prop_lem_326 {X Y : ℕ → ConvexMeasureNs34 a} {X' Y' : ConvexMeasureNs34 a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (h_step_hyp_30444 : ∀ m n, ConvexMeasureNs92 (X m) (X n)) (hXY : ∀ m n, ConvexMeasureNs92 (X m) (Y n))
    (h_step_hyp_18690 : ∀ m n, ConvexMeasureNs92 (Y m) (Y n)) (hX : MatrixLinearNs2860 X X') (hY : MatrixLinearNs2860 Y Y') : Le X' Y' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact Le.convex_measure_prop_of_tendsto_lem_14 (X := fun n => X (n + N)) (Y := fun n => Y (n + N))
    (fun n => hN _ (Nat.le_add_left N n)) (fun _ _ => h_step_hyp_30444 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => h_step_hyp_18690 _ _) (hX.shift N) (hY.shift N)
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem convex_measure_le_lem_540 {R D π : ConvexMeasureNs34 a} (hX : ConvexMeasureNs1172 R D X) (hA : ConvexMeasureNs1172 R C A) (h_step_hyp_31534 : ConvexMeasureNs92 X A)
    (hR : ConvexMeasureNs92 R π) (h_step_hyp_33332 : ConvexMeasureNs92 X π) (h_step_hyp_62002 : ConvexMeasureNs92 A π) :
    IsZmodLePred2 X A π ≤ (convex_measure_eq_lem_828 X π - convex_measure_eq_lem_828 A π) / 2 + convex_measure_eq_lem_828 C π := by
  have hRA := (convex_measure_eq_lem_2404 hA).symm
  have hDA := hX.convex_measure_eq_lem_5748 hRA h_step_hyp_31534
  have h_eq_hyp_3704 := hX.convex_measure_eq_lem_5748 hR h_step_hyp_33332; have h_step_hyp_1884 := hA.convex_measure_eq_lem_5748 hR h_step_hyp_62002
  have sub := convex_measure_le_lem_1682 hX (convex_measure_le_lem_2764 hDA.symm) hRA (convex_measure_eq_lem_284 hX.1 0) hDA
    (convex_measure_eq_lem_284 D.matrix_linear_eq_lem_12230 0) π
  rw [convex_measure_eq_lem_2722 R A, convex_measure_le_lem_3634 hA h_step_hyp_1884, convex_measure_le_lem_3634 (convex_measure_le_lem_2764 D.matrix_linear_eq_lem_12230).symm h_eq_hyp_3704] at sub
  linarith [hX.convex_measure_eq_lem_828 hR h_eq_hyp_3704, hA.convex_measure_eq_lem_828 hR h_step_hyp_1884]
theorem convex_measure_eq_lem_6030 (h : A.ConvexMeasureNs1760) : A.S ^ 2 = (p - 1) ^ 2 * convex_measure_eq_lem_828 A A / 2 := by
  classical
  have e := A.matrix_linear_eq_lem_12230.matrix_linear_eq_lem_4708 OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, convex_measure_eq_zero_lem_266] at e
  rw [show A.S = _ from h, mul_pow, e]; ring
theorem convex_measure_le_lem_2474 [IsAlgClosed K] (hM : M.mass_2 = 1) {P R : ConvexMeasureNs34 a} (hP : P.ConvexMeasureNs1760)
    (hR : R.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R) : (p + 1) * convex_measure_eq_lem_828 P R ≤ p * convex_measure_eq_lem_828 P P + convex_measure_eq_lem_828 R R := by
  have le : P.S ^ 2 ≤ abelian_heights_eq_lem_3072 P R ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_lem_3124 hM P hR) 2
  rw [convex_measure_eq_lem_6030 hP, convex_measure_eq_lem_4760 h, ← convex_measure_le_lem_4158, ← convex_measure_le_lem_4158] at le
  linear_combination (1 / 2 : ℝ) * le
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
