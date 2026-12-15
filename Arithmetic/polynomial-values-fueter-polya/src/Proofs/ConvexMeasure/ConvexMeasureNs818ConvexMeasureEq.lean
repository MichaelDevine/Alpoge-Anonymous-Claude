module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs884
public import Proofs.ConvexMeasure.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs818
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1874

theorem convex_measure_eq_lem_4748 {E : Type*} [MetricSpace E] [CoreArithmeticNs3666 E] {x y : E} (h : norm_integral_eq_of_measurable_lem x ^ 2 ≤ norm_integral_eq_of_measurable_lem y ^ 2)
    (h' : norm_integral_eq_of_measurable_lem y ^ 2 ≤ tensorLiouvilleDef_126 x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [abs_le_lem_16 x y]) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
section ArtinGaloisNs2320
variable {X Y A A' C D T : ConvexMeasureNs34 a}
theorem abs_eq_lem_1456 (h : ConvexMeasureNs92 X Y) (i j : ℕ) : Y.IsMatrixLinearEqPred1266 i (X.f j) :=
  h.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) (by simp) (matrix_linear_ne_zero_lem j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij])])
theorem abs_eq_zero_lem_112 (h : ConvexMeasureNs92 X Y) (i j : ℕ) : Y.IsMatrixLinearEqPred1266 i (X.h j) :=
  h.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 i) (by simp) (convex_measure_eq_lem_5268 j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij.symm])])
theorem core_arithmetic_eq_zero_lem_578 (h : ConvexMeasureNs92 X Y) {i j : ℕ} (hij : i ≠ j) : tensorLiouvilleDef_126 (X.h i) (Y.f j) = 0 := by
  rw [convex_measure_eq_lem_500, h.symm.integral_eq_lem_466 (convex_measure_eq_lem_5268 i) (matrix_linear_ne_zero_lem j)]
  simp [hij]
theorem core_arithmetic_eq_zero_lem_212 (h : ConvexMeasureNs92 X Y) {i j : ℕ} (hij : i ≠ j) : tensorLiouvilleDef_126 (X.f i) (Y.f j) = 0 := by
  have h₁ := (core_arithmetic_eq_lem_16966 Y j).core_arithmetic_eq_lem_22350 (abs_eq_lem_1456 h j i)
  rw [convex_measure_eq_lem_500, core_arithmetic_eq_zero_lem_578 h.symm hij.symm] at h₁
  exact neg_eq_zero.1 h₁.symm
theorem convex_measure_eq_lem_3930 (hC : ConvexMeasureNs1172 A D C) (hT : ConvexMeasureNs1172 A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := core_arithmetic_eq_lem_16966 D i
  have polynomial_rings_eq_lem_3802 := abs_eq_lem_1456 hC.1 i i
  have h_eq_hyp_2404 := abs_eq_zero_lem_112 hT.1 i i
  rw [f, ConvexMeasureNs34.h, hC.F (matrix_linear_ne_zero_lem i), hT.H (convex_measure_eq_lem_5268 i),
    ← o.symm.convex_measure_eq_lem_1594 (o.convex_measure_eq_lem_6714 polynomial_rings_eq_lem_3802 o.convex_measure_eq_lem_3640).symm h_eq_hyp_2404.symm, convex_measure_eq_lem_5090 _ (A'.h i), ← o.convex_measure_eq_lem_1594 h_eq_hyp_2404 polynomial_rings_eq_lem_3802,
    o.convex_measure_eq_lem_4070 (o.convex_measure_eq_lem_6714 h_eq_hyp_2404 polynomial_rings_eq_lem_3802), convex_measure_eq_lem_5090]
theorem convex_measure_eq_lem_7190 (h : ConvexMeasureNs1172 X Y C) (i : ConvexMeasureNs142 a b) : ConvexMeasureNs1172 (X.convexMeasureDef_358 i) (Y.convexMeasureDef_358 i) (C.convexMeasureDef_358 i) :=
  ⟨(convex_measure_iff_lem_234 i).2 h.1, (congrArg i.convexMeasureDef_370 h.2.1).trans (convex_measure_eq_lem_1150 _ _ _ _),
    (congrArg i.convexMeasureDef_370 h.2.2).trans (convex_measure_eq_lem_1150 _ _ _ _)⟩
theorem convex_measure_eq_lem_2186 (X : ConvexMeasureNs34 a) (i : ConvexMeasureNs142 a b) : (X.convexMeasureDef_358 i).V = i.convexMeasureDef_370 X.V ∧ (X.convexMeasureDef_358 i).V' = i.convexMeasureDef_370 X.V' :=
  ⟨(convex_measure_eq_lem_1150 _ _ _ _).symm, (convex_measure_eq_lem_1150 _ _ _ _).symm⟩
theorem convex_measure_eq_lem_4500 {d : ConvexMeasureNs552 a b} {X' : ConvexMeasureNs34 b} (h : d.CoreArithmeticNs3616 X X') : d.convexMeasureDef_370 X.V = X'.V ∧ d.convexMeasureDef_370 X.V' = X'.V' := by
  have hf := fun i => h.F (matrix_linear_ne_zero_lem i)
  have hh := fun i => h.H (convex_measure_eq_lem_5268 i)
  constructor
  · rw [V, V, f, f, f, f, hf, hf]
    exact convex_measure_eq_lem_5672 d.toConvexMeasureNs2184 (by rw [X.prop_fld_870]; exact (hf 0 ▸ hf 1 ▸ X'.prop_fld_870).le)
  · rw [V', V', ConvexMeasureNs34.h, ConvexMeasureNs34.h, ConvexMeasureNs34.h, ConvexMeasureNs34.h, hh, hh]
    exact convex_measure_eq_lem_5672 d.toConvexMeasureNs2184 (by rw [X.prop_fld_784]; exact (hh 0 ▸ hh 1 ▸ X'.prop_fld_784).le)
end ArtinGaloisNs2320

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ConvexMeasureNs34 a} (B : ConvexMeasureNs1978 X)
def ConvexMeasureNs724 (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 i u ∧ tensorLiouvilleDef_126 u ((B.convex_measure_ne_zero_lem_166 δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem ConvexMeasureNs724.convex_measure_eq_zero_lem_512 (h : ConvexMeasureNs724 B i u) (δ) : tensorLiouvilleDef_126 u ((B.convex_measure_ne_zero_lem_166 δ).h i) = 0 := by
  rw [(core_arithmetic_eq_lem_16966 _ i).core_arithmetic_eq_lem_22350 (h δ).1, (h δ).2, neg_zero]
theorem ConvexMeasureNs724.box (h : ConvexMeasureNs724 B i u) (h' : ConvexMeasureNs724 B i v) : ConvexMeasureNs724 B i (u ⊞₂ v) := fun δ =>
  ⟨(core_arithmetic_eq_lem_16966 _ i).convex_measure_eq_lem_6714 (h δ).1 (h' δ).1, by
    rw [convex_measure_eq_lem_500, (core_arithmetic_eq_lem_16966 _ i).convex_measure_eq_lem_5946 (h δ).1 (h' δ).1, convex_measure_eq_lem_500 _ u, convex_measure_eq_lem_500 _ v, (h δ).2, (h' δ).2, add_zero]⟩
theorem ConvexMeasureNs724.smul (h : ConvexMeasureNs724 B i u) (t : ℝ≥0) : ConvexMeasureNs724 B i (t • u) := fun δ =>
  ⟨(core_arithmetic_eq_lem_16966 _ i).convex_measure_eq_lem_3316 (h δ).1 t, by rw [convex_measure_eq_lem_1146, (h δ).2, mul_zero]⟩
theorem convex_measure_ne_lem_78 (B : ConvexMeasureNs1978 X) (γ) (h : j ≠ i) : ConvexMeasureNs724 B i ((B.convex_measure_ne_zero_lem_166 γ).f j) := fun δ =>
  ⟨abs_eq_lem_1456 (B.convex_measure_eq_lem_100 γ δ) i j, core_arithmetic_eq_zero_lem_212 (B.convex_measure_eq_lem_100 γ δ) h⟩
theorem convex_measure_ne_lem (B : ConvexMeasureNs1978 X) (γ) (h : j ≠ i) : ConvexMeasureNs724 B i ((B.convex_measure_ne_zero_lem_166 γ).h j) := fun δ =>
  ⟨abs_eq_zero_lem_112 (B.convex_measure_eq_lem_100 γ δ) i j, core_arithmetic_eq_zero_lem_578 (B.convex_measure_eq_lem_100 γ δ) h⟩
theorem convex_measure_eq_zero_lem_868 (B : ConvexMeasureNs1978 X) (γ γ') (h : j ≠ i) : ConvexMeasureNs724 B i (B.core_arithmetic_eq_of_matrix_lem_476 γ γ' j) :=
  (convex_measure_ne_lem_78 B γ h).box (convex_measure_ne_lem B γ' h)
theorem ConvexMeasureNs724.core_arithmetic_eq_of_matrix_lem_476 (h : ConvexMeasureNs724 B i u) (γ γ') :
    FilteredRingGrading.WittSubspacePointsNs4 (B.core_arithmetic_eq_of_matrix_lem_476 γ γ' i) (B.core_arithmetic_eq_of_matrix_lem_476 γ' γ i) u ∧ tensorLiouvilleDef_126 u (B.core_arithmetic_eq_of_matrix_lem_476 γ γ' i) = 0 := by
  have ge : ∀ δ δ', 0 ≤ tensorLiouvilleDef_126 u (B.core_arithmetic_eq_of_matrix_lem_476 δ δ' i) := fun δ δ' => by
    simpa only [(h δ).2, h.convex_measure_eq_zero_lem_512 δ', add_zero, ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476] using convex_measure_le_lem_3684 u ((B.convex_measure_ne_zero_lem_166 δ).f i) ((B.convex_measure_ne_zero_lem_166 δ').h i)
  have le := (B.convex_measure_eq_lem_3202 γ γ' i).convex_measure_iff_lem_230 u
  exact ⟨(B.convex_measure_eq_lem_3202 γ γ' i).matrix_linear_prop_lem_2440 (add_nonneg (ge _ _) (ge _ _)), by linarith [ge γ γ', ge γ' γ]⟩
theorem convex_measure_le_lem_1916 (B : ConvexMeasureNs1978 X) (γ : ConvexMeasureNs884 (p := p)) (i : ℕ) :
    (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.convex_measure_ne_zero_lem_166 γ).h i = B.core_arithmetic_eq_of_matrix_lem_476 γ.primePrimeDef_36 γ.primeDef_106 i := by
  have hs := (B.smul ((p + 1) / 2) γ (γ.smul ((p + 1) / 2)) fun _ => rfl).H (convex_measure_eq_lem_5268 i)
  rw [ConvexMeasureNs34.h, ← convex_measure_eq_lem_880, ← hs]
  refine convex_measure_eq_lem_3930 (D := B.convex_measure_ne_zero_lem_166 (γ.primePrimeDef_2.convexMeasureDef_20 γ.primePrimeDef_36)) (B.add _ _ _ fun μ => ?_) (B.add _ _ _ fun μ => ?_) i
  · exact (add_tsub_cancel_of_le (tsub_le_self : γ.primePrimeDef_36.1 μ ≤ γ.primePrimeDef_2.1 μ)).symm
  · change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
theorem convex_measure_eq_lem_1376 (B : ConvexMeasureNs1978 X) (γ γ') : a.convexMeasureDef_370 (primeDef_232 p 0 1) (B.core_arithmetic_eq_of_matrix_lem_476 γ γ' 1) = B.core_arithmetic_eq_of_matrix_lem_476 γ γ' 0 := by
  rw [ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476, convex_measure_eq_lem_1886, prop_fld_178 _ _ _ (matrix_linear_ne_zero_lem 1), prop_fld_2368 _ _ _ (convex_measure_eq_lem_5268 1), convex_measure_eq_lem_7374,
    show _ ∘ₗ _ = _ from convex_measure_ne_zero_lem_182 0 1 1, Equiv.swap_apply_right, ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs818
