module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs884Part2
public import Proofs.MatrixLinear.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs818
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1874
theorem convex_measure_eq_lem_4748 {E : Type*} [MetricSpace E] [CoreArithmeticNs3666 E] {x y : E} (h : norm_integral_eq_of_measurable_lem x ^ 2 ≤ norm_integral_eq_of_measurable_lem y ^ 2)
    (h' : norm_integral_eq_of_measurable_lem y ^ 2 ≤ tensorLiouvilleDef_126 x y) : x = y := by
  rw [tensorLiouvilleDef_126] at h'
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
  {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
section ArtinGaloisNs2320
variable {X Y A A' C D T : ConvexMeasureNs34 a}
private theorem convex_measure_eq_lem_1904 (X : ConvexMeasureNs34 a) (i : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (X.f i) (X.h i) :=
  X.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 i) (by simp)
theorem abs_eq_lem_1456 (h : ConvexMeasureNs92 X Y) (i j : ℕ) : Y.IsMatrixLinearEqPred1266 i (X.f j) :=
  h.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) (by simp) (matrix_linear_ne_zero_lem j) <| by
    rcases eq_or_ne i j with rfl | hij; exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij])]
theorem abs_eq_zero_lem_112 (h : ConvexMeasureNs92 X Y) (i j : ℕ) : Y.IsMatrixLinearEqPred1266 i (X.h j) :=
  h.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 i) (by simp) (convex_measure_eq_lem_5268 j) <| by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij.symm])]
theorem core_arithmetic_eq_zero_lem_578 (h : ConvexMeasureNs92 X Y) {i j : ℕ} (hij : i ≠ j) : tensorLiouvilleDef_126 (X.h i) (Y.f j) = 0 := by
  rw [convex_measure_eq_lem_500, h.symm.integral_eq_lem_466 (convex_measure_eq_lem_5268 i) (matrix_linear_ne_zero_lem j)]; simp [hij]
theorem core_arithmetic_eq_zero_lem_212 (h : ConvexMeasureNs92 X Y) {i j : ℕ} (hij : i ≠ j) : tensorLiouvilleDef_126 (X.f i) (Y.f j) = 0 := by
  simpa [h.integral_eq_lem_466 (convex_measure_eq_lem_5268 j) (matrix_linear_ne_zero_lem i), hij.symm] using
    ((convex_measure_eq_lem_1904 Y j).polynomial_rings_iff_lem_330 _).1 (abs_eq_lem_1456 h j i)
theorem convex_measure_eq_lem_3930 (hC : ConvexMeasureNs1172 A D C) (hT : ConvexMeasureNs1172 A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := convex_measure_eq_lem_1904 D i
  rw [show C.f i = _ from hC.F (matrix_linear_ne_zero_lem i), show T.h i = _ from hT.H (convex_measure_eq_lem_5268 i)]
  have hx := abs_eq_lem_1456 hC.1 i i
  have hy := abs_eq_zero_lem_112 hT.1 i i
  rw [← o.symm.convex_measure_eq_lem_1594 (o.convex_measure_eq_lem_6714 hx o.convex_measure_eq_lem_3640).symm hy.symm, convex_measure_eq_lem_5090 (A.f i ⊞₂ D.f i),
    ← o.convex_measure_eq_lem_1594 hy hx, o.convex_measure_eq_lem_4070 (o.convex_measure_eq_lem_6714 hy hx), convex_measure_eq_lem_5090]
theorem convex_measure_eq_lem_7190 (h : ConvexMeasureNs1172 X Y C) (i : ConvexMeasureNs142 a b) : ConvexMeasureNs1172 (X.convexMeasureDef_358 i) (Y.convexMeasureDef_358 i) (C.convexMeasureDef_358 i) :=
  ⟨(convex_measure_iff_lem_234 i).2 h.1, (congrArg i.convexMeasureDef_370 h.2.1).trans (convex_measure_eq_lem_1150 i.hom (i.matrixLinearDef_900 Unit) _ _),
    (congrArg i.convexMeasureDef_370 h.2.2).trans (convex_measure_eq_lem_1150 i.hom (i.matrixLinearDef_900 Unit) _ _)⟩
theorem convex_measure_eq_lem_2186 (X : ConvexMeasureNs34 a) (i : ConvexMeasureNs142 a b) :
    (X.convexMeasureDef_358 i).V = i.convexMeasureDef_370 X.V ∧ (X.convexMeasureDef_358 i).V' = i.convexMeasureDef_370 X.V' :=
  ⟨(convex_measure_eq_lem_1150 i.hom (i.matrixLinearDef_900 Unit) _ _).symm, (convex_measure_eq_lem_1150 i.hom (i.matrixLinearDef_900 Unit) _ _).symm⟩
theorem convex_measure_eq_lem_4500 {d : ConvexMeasureNs552 a b} {X' : ConvexMeasureNs34 b} (h : d.CoreArithmeticNs3616 X X') :
    d.convexMeasureDef_370 X.V = X'.V ∧ d.convexMeasureDef_370 X.V' = X'.V' := by
  have f₁ : X'.f 1 = d.convexMeasureDef_370 (X.f 1) := h.F (matrix_linear_ne_zero_lem 1)
  have h₁ : X'.h 1 = d.convexMeasureDef_370 (X.h 1) := h.H (convex_measure_eq_lem_5268 1)
  exact ⟨(convex_measure_eq_lem_5672 d.toConvexMeasureNs2184 ((congrArg₂ tensorLiouvilleDef_126 h.1 f₁).symm.trans
    (X'.prop_fld_870.trans X.prop_fld_870.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.1 f₁).symm,
    (convex_measure_eq_lem_5672 d.toConvexMeasureNs2184 ((congrArg₂ tensorLiouvilleDef_126 h.2 h₁).symm.trans
    (X'.prop_fld_784.trans X.prop_fld_784.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.2 h₁).symm⟩

end ArtinGaloisNs2320

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ConvexMeasureNs34 a}
  (B : ConvexMeasureNs1978 X)
def ConvexMeasureNs724 (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 i u ∧ tensorLiouvilleDef_126 u ((B.convex_measure_ne_zero_lem_166 δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem ConvexMeasureNs724.convex_measure_eq_zero_lem_512 (h : ConvexMeasureNs724 B i u) (δ) : tensorLiouvilleDef_126 u ((B.convex_measure_ne_zero_lem_166 δ).h i) = 0 := by
  rw [(convex_measure_eq_lem_1904 (B.convex_measure_ne_zero_lem_166 δ) i).core_arithmetic_eq_lem_22350 (h δ).1, (h δ).2, neg_zero]
theorem ConvexMeasureNs724.box (h : ConvexMeasureNs724 B i u) (h' : ConvexMeasureNs724 B i v) : ConvexMeasureNs724 B i (u ⊞₂ v) := fun δ => by
  have o := convex_measure_eq_lem_1904 (B.convex_measure_ne_zero_lem_166 δ) i
  refine ⟨o.convex_measure_eq_lem_6714 (h δ).1 (h' δ).1, ?_⟩
  rw [convex_measure_eq_lem_500, o.convex_measure_eq_lem_5946 (h δ).1 (h' δ).1, convex_measure_eq_lem_500, (h δ).2, convex_measure_eq_lem_500, (h' δ).2, add_zero]
theorem ConvexMeasureNs724.smul (h : ConvexMeasureNs724 B i u) (t : ℝ≥0) : ConvexMeasureNs724 B i (t • u) := fun δ =>
  ⟨(convex_measure_eq_lem_1904 (B.convex_measure_ne_zero_lem_166 δ) i).convex_measure_eq_lem_3316 (h δ).1 t, by rw [convex_measure_eq_lem_1146, (h δ).2, mul_zero]⟩
theorem convex_measure_ne_lem_78 (B : ConvexMeasureNs1978 X) (γ) (h : j ≠ i) : ConvexMeasureNs724 B i ((B.convex_measure_ne_zero_lem_166 γ).f j) := fun δ =>
  ⟨abs_eq_lem_1456 (B.convex_measure_eq_lem_100 γ δ) i j, core_arithmetic_eq_zero_lem_212 (B.convex_measure_eq_lem_100 γ δ) h⟩
theorem convex_measure_ne_lem (B : ConvexMeasureNs1978 X) (γ) (h : j ≠ i) : ConvexMeasureNs724 B i ((B.convex_measure_ne_zero_lem_166 γ).h j) := fun δ =>
  ⟨abs_eq_zero_lem_112 (B.convex_measure_eq_lem_100 γ δ) i j, core_arithmetic_eq_zero_lem_578 (B.convex_measure_eq_lem_100 γ δ) h⟩
theorem convex_measure_eq_zero_lem_868 (B : ConvexMeasureNs1978 X) (γ γ') (h : j ≠ i) : ConvexMeasureNs724 B i (B.core_arithmetic_eq_of_matrix_lem_476 γ γ' j) :=
  (convex_measure_ne_lem_78 B γ h).box (convex_measure_ne_lem B γ' h)
theorem ConvexMeasureNs724.core_arithmetic_eq_of_matrix_lem_476 (h : ConvexMeasureNs724 B i u) (γ γ') :
    FilteredRingGrading.WittSubspacePointsNs4 (B.core_arithmetic_eq_of_matrix_lem_476 γ γ' i) (B.core_arithmetic_eq_of_matrix_lem_476 γ' γ i) u ∧ tensorLiouvilleDef_126 u (B.core_arithmetic_eq_of_matrix_lem_476 γ γ' i) = 0 := by
  have o' := (convex_measure_eq_lem_1904 (B.convex_measure_ne_zero_lem_166 γ') i).symm
  have k₁ := (abs_eq_lem_1456 (B.convex_measure_eq_lem_100 γ γ') i i).symm
  refine ⟨?_, ?_⟩
  · rw [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, convex_measure_eq_lem_5090 ((B.convex_measure_ne_zero_lem_166 γ').f i)]
    exact o'.core_arithmetic_prop_lem_1120 (convex_measure_eq_lem_1904 _ i) k₁ (abs_eq_zero_lem_112 (B.convex_measure_eq_lem_100 γ γ') i i).symm (h γ').1.symm (h γ).1
  · rw [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, o'.convex_measure_le_lem_3684 k₁ (h γ').1.symm, (h γ).2, h.convex_measure_eq_zero_lem_512, add_zero]
theorem convex_measure_le_lem_1916 (B : ConvexMeasureNs1978 X) (γ : ConvexMeasureNs884 (p := p)) (i : ℕ) :
    (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.convex_measure_ne_zero_lem_166 γ).h i = B.core_arithmetic_eq_of_matrix_lem_476 γ.primePrimeDef_36 γ.primeDef_106 i := by
  have hC := B.add γ.primePrimeDef_36 (γ.primePrimeDef_2.convexMeasureDef_20 γ.primePrimeDef_36) γ.primePrimeDef_2 fun _ =>
    (add_tsub_cancel_of_le tsub_le_self).symm
  have hT := B.add γ.primeDef_106 (γ.primePrimeDef_2.convexMeasureDef_20 γ.primePrimeDef_36) (γ.smul ((p + 1) / 2)) fun μ => by
    change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
  rw [← convex_measure_eq_lem_880, ← (B.smul _ γ (γ.smul _) fun _ => rfl).H (convex_measure_eq_lem_5268 i), convex_measure_eq_lem_3930 hC hT i]
  rfl
theorem convex_measure_eq_lem_1376 (B : ConvexMeasureNs1978 X) (γ γ') :
    a.convexMeasureDef_370 (primeDef_232 p 0 1) (B.core_arithmetic_eq_of_matrix_lem_476 γ γ' 1) = B.core_arithmetic_eq_of_matrix_lem_476 γ γ' 0 := by
  have hf : a.convexMeasureDef_370 (primeDef_232 p 0 1) ((B.convex_measure_ne_zero_lem_166 γ).f 1) = (B.convex_measure_ne_zero_lem_166 γ).f 0 := by
    rw [(B.convex_measure_ne_zero_lem_166 γ).prop_fld_178 _ _ (matrix_linear_ne_zero_lem 1), convex_measure_eq_lem_7374, Equiv.swap_apply_right]
  have hh : a.convexMeasureDef_370 (primeDef_232 p 0 1) ((B.convex_measure_ne_zero_lem_166 γ').h 1) = (B.convex_measure_ne_zero_lem_166 γ').h 0 :=
    ((B.convex_measure_ne_zero_lem_166 γ').prop_fld_2368 _ _ (convex_measure_eq_lem_5268 1)).trans
      (congrArg _ ((convex_measure_ne_zero_lem_182 0 1 1).trans (by rw [Equiv.swap_apply_right])))
  rw [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, convex_measure_eq_lem_1886, hf, hh]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs818
