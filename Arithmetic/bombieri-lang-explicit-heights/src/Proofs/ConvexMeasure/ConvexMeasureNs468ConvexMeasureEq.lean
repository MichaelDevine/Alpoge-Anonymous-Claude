module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs860
import Proofs.ConvexMeasure.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open ConvexMeasureNs34 ConvexMeasureNs1874

theorem convex_measure_eq_lem_7644 {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (d : ConvexMeasureNs552 a b) {x x' z : M.F}
    (h : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x')) (hz : FilteredRingGrading.WittSubspacePointsNs4 x x' z) (t : ℝ≥0) :
    d.convexMeasureDef_370 (z ⊞₂ t • x) = d.convexMeasureDef_370 z ⊞₂ t • d.convexMeasureDef_370 x := by
  simp only [ConvexMeasureNs552.convexMeasureDef_370]
  rw [convex_measure_eq_lem_5672, convex_measure_eq_lem_6384]
  rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, (convex_measure_eq_lem_402 d.toConvexMeasureNs2184 h hz).2.1]

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure CoreArithmeticNs2200 (σ : ConvexMeasureNs860 K p) (l : ℝ≥0) (Φ : TensorLiouvilleUltraNs (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  val_fld_1826 : IsPrimeAbsZmodEqZeroPred p σ.B.m l
  matrixLinearDef_486 : σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486 = σ.B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0
  sumProdDef_16 : σ.S.d.convexMeasureDef_370 u = σ.B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primePrimeDef_36 (ConvexMeasureNs884.const l).primeDef_106 0
  fixed : ∀ g, σ.S.src.a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) u = u
  abs_le_lem_984 : σ.X.IsMatrixLinearEqPred1266 0 u
def convexMeasureDef_676 {σ : ConvexMeasureNs860 K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F := u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

set_option linter.unusedSectionVars false
namespace CoreArithmeticNs2200
variable {σ : ConvexMeasureNs860 K p} {l : ℝ≥0} {Φ : TensorLiouvilleUltraNs (l • σ.X) 0} {u : σ.S.src.M.F} (h : CoreArithmeticNs2200 σ l Φ u)
include h
theorem convex_measure_eq_lem_1468 : FilteredRingGrading.ConvexMeasureShiftNs (σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486) (σ.S.d.convexMeasureDef_370 u) := by
  rw [h.matrixLinearDef_486, h.sumProdDef_16]
  exact σ.B.convex_measure_eq_lem_3202 _ _ 0
theorem convex_measure_eq_lem_1068 : (l • σ.X).IsMatrixLinearEqPred1266 0 u := (core_arithmetic_eq_lem_16966 σ.X 0).convex_measure_eq_lem_2440 h.abs_le_lem_984 l
omit h in
theorem convex_measure_eq_lem_1688 (Φ : TensorLiouvilleUltraNs (l • σ.X) 0) : (l • σ.X).IsMatrixLinearEqPred1266 0 Φ.matrixLinearDef_486 :=
  (core_arithmetic_eq_lem_16966 _ 0).convex_measure_eq_lem_6714 (TensorLiouvilleUltraNs.ConvexMeasureNs1696.convex_measure_ne_zero_lem_6 Φ Φ.abs_le_lem_984).1 ((core_arithmetic_eq_lem_16966 _ 0).convex_measure_eq_lem_3316 (core_arithmetic_eq_lem_16966 _ 0).convex_measure_eq_lem_1652 _)
theorem convex_measure_eq_lem_216 (g : MatrixLinearNs2728 p) : σ.S.src.a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (convexMeasureDef_676 l u) = convexMeasureDef_676 l u := by
  rw [convexMeasureDef_676, convex_measure_eq_lem_1886, ConvexMeasureNs1874.convex_measure_eq_lem_5700, h.fixed, convex_measure_eq_lem_6948]
theorem convex_measure_eq_lem_608 : FilteredRingGrading.ConvexMeasureShiftNs (σ.S.d.convexMeasureDef_370 Φ.b) (σ.S.d.convexMeasureDef_370 (convexMeasureDef_676 l u)) := by
  have o : FilteredRingGrading.ConvexMeasureShiftNs (σ.S.d.convexMeasureDef_370 ((l • σ.X).f 0)) (σ.S.d.convexMeasureDef_370 ((l • σ.X).h 0)) := (σ.convex_measure_eq_lem_6258 l).matrix_linear_le_lem_378.polynomial_rings_prop_lem_2038
  rw [← Φ.convex_measure_eq_lem_2782, convexMeasureDef_676, convex_measure_eq_lem_7644 _ o (convex_measure_eq_lem_1688 Φ), convex_measure_eq_lem_7644 _ o.symm h.convex_measure_eq_lem_1068.symm]
  exact (o.smul _).box h.convex_measure_eq_lem_1468 (o.convex_measure_eq_lem_2440 (convex_measure_eq_lem_402 _ o (convex_measure_eq_lem_1688 Φ)).1 _)
    (o.convex_measure_eq_lem_2440 (convex_measure_eq_lem_402 _ o h.convex_measure_eq_lem_1068).1 _)
theorem convex_measure_eq_lem_5360 : FilteredRingGrading.ConvexMeasureShiftNs Φ.b (convexMeasureDef_676 l u) := convex_measure_eq_lem_2786 σ.S.d.toConvexMeasureNs2184 h.convex_measure_eq_lem_608
theorem convex_measure_eq_lem_7562 (δ : ConvexMeasureNs884) : FilteredRingGrading.WittSubspacePointsNs4 (σ.S.d.convexMeasureDef_370 Φ.b) (σ.S.d.convexMeasureDef_370 (convexMeasureDef_676 l u)) ((σ.B.convex_measure_ne_zero_lem_166 δ).f 1) := by
  have o := core_arithmetic_eq_lem_16966 (σ.B.convex_measure_ne_zero_lem_166 δ) 1
  have matrix_linear_le_lem_378 := (σ.convex_measure_eq_lem_6258 l).matrix_linear_le_lem_378
  have kf : ∀ γ, (σ.B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 1 ((σ.B.convex_measure_ne_zero_lem_166 γ).f 0) := fun γ =>
    (σ.B.convex_measure_eq_lem_100 γ δ).matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 1) (by simp) (matrix_linear_ne_zero_lem 0) (.inl (by simp))
  have val_fld_1420 : ∀ γ, (σ.B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 1 ((σ.B.convex_measure_ne_zero_lem_166 γ).h 0) := fun γ => (σ.B.convex_measure_eq_lem_100 γ δ).convex_measure_prop_lem_574 _ zero_ne_one
  refine (convex_measure_prop_lem_638 h.convex_measure_eq_lem_608 o ?_ ?_).1
  · rw [← Φ.convex_measure_eq_lem_2782, convex_measure_eq_lem_7644 _ matrix_linear_le_lem_378.polynomial_rings_prop_lem_2038 (convex_measure_eq_lem_1688 Φ), h.matrixLinearDef_486, ← matrix_linear_le_lem_378.1]
    exact o.convex_measure_eq_lem_6714 (o.convex_measure_eq_lem_6714 (kf _) (val_fld_1420 _)) (o.convex_measure_eq_lem_3316 (kf _) _)
  · rw [convexMeasureDef_676, convex_measure_eq_lem_7644 _ matrix_linear_le_lem_378.polynomial_rings_prop_lem_2038.symm h.convex_measure_eq_lem_1068.symm, h.sumProdDef_16, ← matrix_linear_le_lem_378.2]
    exact o.convex_measure_eq_lem_6714 (o.convex_measure_eq_lem_6714 (kf _) (val_fld_1420 _)) (o.convex_measure_eq_lem_3316 (val_fld_1420 _) _)
theorem convex_measure_prop_lem_916 {G : ConvexMeasureNs34 σ.S.src.a} (hc : ConvexMeasureNs92 σ.X G) (hG : Φ.ConvexMeasureNs1696 G 0) (hu : G.IsMatrixLinearEqPred1266 1 u) :
    FilteredRingGrading.WittSubspacePointsNs4 Φ.b (convexMeasureDef_676 l u) (G.f 1) ∧ FilteredRingGrading.WittSubspacePointsNs4 Φ.b (convexMeasureDef_676 l u) (G.h 1) := by
  have hc' : ConvexMeasureNs92 (l • σ.X) G := by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using hc.smul l 1
  have o := core_arithmetic_eq_lem_16966 G 1
  exact convex_measure_prop_lem_638 h.convex_measure_eq_lem_5360 o (Φ.convex_measure_prop_lem_1568 hc' (hG 2 le_rfl) 0).1
    (o.convex_measure_eq_lem_6714 hu (o.convex_measure_eq_lem_3316 (hc'.convex_measure_prop_lem_574 G zero_ne_one) _))
theorem convex_measure_le_lem_1870 {z : σ.S.src.M.F} (hf : tensorLiouvilleDef_126 z ((l • σ.X).f 0) = 0) (hh : tensorLiouvilleDef_126 z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ tensorLiouvilleDef_126 z Φ.matrixLinearDef_486) (h₂ : 0 ≤ tensorLiouvilleDef_126 z u) : FilteredRingGrading.WittSubspacePointsNs4 Φ.b (convexMeasureDef_676 l u) z ∧ 0 ≤ tensorLiouvilleDef_126 z (convexMeasureDef_676 l u) := by
  have h₃ := convex_measure_le_lem_3684 z Φ.matrixLinearDef_486 ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have h₄ := convex_measure_le_lem_3684 z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [Φ.convex_measure_eq_lem_2782, convex_measure_eq_lem_5064, hf, mul_zero, add_zero] at h₃
  rw [convex_measure_eq_lem_5064, hh, mul_zero, add_zero] at h₄
  exact ⟨h.convex_measure_eq_lem_5360.matrix_linear_prop_lem_2440 (add_nonneg (h₁.trans h₃) (h₂.trans h₄)), h₂.trans h₄⟩

theorem convex_measure_prop_lem_1104 {T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)} (E : Ext (σ.S.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) T)
    {c : ConvexMeasureNs552 (σ.S.src.a.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) T.src.a} (hc : ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 Φ.b (E.i.convexMeasureDef_370 (convexMeasureDef_676 l u)))
    (hd : ∀ x, tensorLiouvilleDef_126 (σ.S.d.convexMeasureDef_370 x) (σ.S.d.convexMeasureDef_370 Φ.b) ≤ tensorLiouvilleDef_126 x Φ.b →
      FilteredRingGrading.WittSubspacePointsNs4 (σ.S.d.convexMeasureDef_370 Φ.b) (σ.S.d.convexMeasureDef_370 (convexMeasureDef_676 l u)) (σ.S.d.convexMeasureDef_370 x) → T.d.convexMeasureDef_370 (c.convexMeasureDef_370 x) = E.i'.convexMeasureDef_370 (σ.S.d.convexMeasureDef_370 x)) :
    T.d.convexMeasureDef_370 (c.convexMeasureDef_370 Φ.H₀ ⊞₂ E.i.convexMeasureDef_370 (convexMeasureDef_676 l u)) = E.i'.convexMeasureDef_370 ((σ.B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 1) := by
  obtain ⟨-, split, prod, -⟩ := σ.convex_measure_prop_lem_290 h.val_fld_1826 Φ
  have o := h.convex_measure_eq_lem_608
  have polynomialRingsDef_192 := h.convex_measure_eq_lem_7562 (ConvexMeasureNs884.const l).primePrimeDef_2
  have polynomialRingsDef_150 : FilteredRingGrading.WittSubspacePointsNs4 (σ.S.d.convexMeasureDef_370 Φ.b) (σ.S.d.convexMeasureDef_370 (convexMeasureDef_676 l u)) (σ.S.d.convexMeasureDef_370 Φ.H₀) :=
    split ▸ o.convex_measure_eq_lem_6714 o.convex_measure_eq_lem_3640 polynomialRingsDef_192
  have e₁ := hd _ prod.le polynomialRingsDef_150
  have e₂ : T.d.convexMeasureDef_370 (E.i.convexMeasureDef_370 (convexMeasureDef_676 l u)) = E.i'.convexMeasureDef_370 (σ.S.d.convexMeasureDef_370 (convexMeasureDef_676 l u)) := E.comm _
  have core_arithmetic_ne_zero_lem_468 : tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 (c.convexMeasureDef_370 Φ.H₀)) (T.d.convexMeasureDef_370 (E.i.convexMeasureDef_370 (convexMeasureDef_676 l u))) = tensorLiouvilleDef_126 (c.convexMeasureDef_370 Φ.H₀) (E.i.convexMeasureDef_370 (convexMeasureDef_676 l u)) := by
    rw [e₁, e₂, ConvexMeasureNs142.convexMeasureDef_370, ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_2520, o.core_arithmetic_eq_lem_22350 polynomialRingsDef_150, prod]
    exact ((hc.matrix_linear_eq_lem_3368.core_arithmetic_eq_lem_22350 (hc.polynomial_rings_prop_lem_2038 _)).trans (congrArg _ (hc.integral_eq_lem_164 _))).symm
  refine (convex_measure_eq_lem_5672 T.d.toConvexMeasureNs2184 core_arithmetic_ne_zero_lem_468.le).trans ?_
  change T.d.convexMeasureDef_370 _ ⊞₂ T.d.convexMeasureDef_370 _ = _
  rw [e₁, e₂, ConvexMeasureNs142.convexMeasureDef_370, ConvexMeasureNs142.convexMeasureDef_370, ← convex_measure_eq_lem_1150, split, convex_measure_eq_lem_5090 (σ.S.d.convexMeasureDef_370 Φ.b), o.convex_measure_eq_lem_4070 polynomialRingsDef_192]
  rfl

theorem convex_measure_exists_lem_126 : ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext (σ.S.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) T) (Q : MatrixLinearNs2836 T.src.a),
    (∀ v ≠ 0, T.d.convexMeasureDef_370 (Q.F v) = E.i'.convexMeasureDef_370 ((σ.B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).F (zmodDef_72 matrixLinearDef_636 v))) ∧
    (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (Q.F (e p 0)) ^ 2 ≤ zmodDef_400 (fun s => Q.F (absZmodDef_34 s)) ^ 2 ∧
    (∀ G, ConvexMeasureNs92 σ.X G → Φ.ConvexMeasureNs1696 G 0 → G.IsMatrixLinearEqPred1266 1 u → Q.ConvexMeasureNs1696 ((G.tensor_liouville_le_lem_2 matrixLinearDef_636).convexMeasureDef_358 E.i)) ∧
    ∀ z, tensorLiouvilleDef_126 z ((l • σ.X).f 0) = 0 → tensorLiouvilleDef_126 z ((l • σ.X).h 0) = 0 → 0 ≤ tensorLiouvilleDef_126 z Φ.H₀ → 0 ≤ tensorLiouvilleDef_126 z Φ.matrixLinearDef_486 → 0 ≤ tensorLiouvilleDef_126 z u →
      0 ≤ tensorLiouvilleDef_126 (E.i.convexMeasureDef_370 z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, statement_type_bridge, hd⟩ :=
    convex_measure_exists_lem_406 (σ.S.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) Φ.b (convexMeasureDef_676 l u) h.convex_measure_eq_lem_608 Φ.convex_measure_eq_lem_6812 h.convex_measure_eq_lem_216
  obtain ⟨Q, hQ, -, star, -, hG⟩ := Φ.convex_measure_exists_lem_126 σ.S.src.one (σ.convex_measure_prop_lem_290 h.val_fld_1826 Φ).1.le c hc fun g => by
    rw [← E.i.convex_measure_eq_lem_6662, ConvexMeasureNs1594.convex_measure_eq_lem_7254, h.convex_measure_eq_lem_216]
  refine ⟨T, E, Q, fun v core_arithmetic_eq_lem_15176 => ?_, star, fun G hc' hK hu => ?_, fun z hf hh h₀ h₁ h₂ => ?_⟩
  · obtain ⟨g, rfl⟩ := artin_galois_eq_lem_5160 core_arithmetic_eq_lem_15176
    rw [← Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), T.d.convex_measure_eq_lem_6662, hQ, h.convex_measure_prop_lem_1104 E hc hd, ← E.i'.convex_measure_eq_lem_6662, ConvexMeasureNs1594.convex_measure_eq_lem_7254, convex_measure_eq_lem_4360 _ g 0]
  · obtain ⟨G', matrix_linear_le_lem_378, abs_le_lem_984⟩ := hG G hK
    obtain ⟨kf, val_fld_1420⟩ := h.convex_measure_prop_lem_916 hc' hK hu
    have coreArithmeticDef_570 : c.convexMeasureDef_370 ((G.tensor_liouville_le_lem_2 matrixLinearDef_636).f 0) = E.i.convexMeasureDef_370 ((G.tensor_liouville_le_lem_2 matrixLinearDef_636).f 0) := statement_type_bridge _ (by rwa [convex_measure_eq_lem_6442])
    have artin_galois_eq_lem_8148 : c.convexMeasureDef_370 ((G.tensor_liouville_le_lem_2 matrixLinearDef_636).h 0) = E.i.convexMeasureDef_370 ((G.tensor_liouville_le_lem_2 matrixLinearDef_636).h 0) := statement_type_bridge _ (by rwa [convex_measure_eq_lem_1110])
    rwa [MatrixLinearNs2836.ConvexMeasureNs1696, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, matrix_linear_le_lem_378.1, matrix_linear_le_lem_378.2, coreArithmeticDef_570, artin_galois_eq_lem_8148] at abs_le_lem_984
  · obtain ⟨matrix_le_lem_204, h₃⟩ := h.convex_measure_le_lem_1870 hf hh h₁ h₂
    rw [hQ]
    refine le_trans (add_nonneg ?_ ?_) (convex_measure_le_lem_3684 _ _ _)
    · rw [← statement_type_bridge z matrix_le_lem_204]
      exact h₀.trans (convex_measure_le_lem_2206 c.toConvexMeasureNs2184 _ _)
    · rwa [ConvexMeasureNs142.convexMeasureDef_370, ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_2520]
end CoreArithmeticNs2200

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
