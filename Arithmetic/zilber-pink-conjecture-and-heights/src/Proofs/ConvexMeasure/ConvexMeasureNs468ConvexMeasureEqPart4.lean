module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs860Part2
import Proofs.MatrixLinear.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open ConvexMeasureNs34 ConvexMeasureNs1874

theorem convex_measure_eq_lem_7644 {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (d : ConvexMeasureNs552 a b)
    {x x' z : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x')) (hz : FilteredRingGrading.WittSubspacePointsNs4 x x' z) (t : ℝ≥0) :
    d.convexMeasureDef_370 (z ⊞₂ t • x) = d.convexMeasureDef_370 z ⊞₂ t • d.convexMeasureDef_370 x := by
  have hk := convex_measure_eq_lem_402 d.toConvexMeasureNs2184 h hz
  have hle : tensorLiouvilleDef_126 (d.convexMeasureDef_370 z) (d.convexMeasureDef_370 (t • x)) ≤ tensorLiouvilleDef_126 z (t • x) := by
    rw [ConvexMeasureNs552.convexMeasureDef_370, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, hk.2.1]
  rw [ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_5672 d.toConvexMeasureNs2184 hle, convex_measure_eq_lem_6384]
  rfl

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure CoreArithmeticNs2200 (σ : ConvexMeasureNs860 K p) (l : ℝ≥0) (Φ : TensorLiouvilleUltraNs (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  val_fld_1826 : IsPrimeAbsZmodEqZeroPred p σ.B.m l
  matrixLinearDef_486 : σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486 = σ.B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primeDef_106 (ConvexMeasureNs884.const l).primePrimeDef_36 0
  sumProdDef_16 : σ.S.d.convexMeasureDef_370 u = σ.B.core_arithmetic_eq_of_matrix_lem_476 (ConvexMeasureNs884.const l).primePrimeDef_36 (ConvexMeasureNs884.const l).primeDef_106 0
  fixed : ∀ g, σ.S.src.a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) u = u
  abs_le_lem_984 : σ.X.IsMatrixLinearEqPred1266 0 u
def convexMeasureDef_676 {σ : ConvexMeasureNs860 K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F :=
  u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

namespace CoreArithmeticNs2200
variable {σ : ConvexMeasureNs860 K p} {l : ℝ≥0} {Φ : TensorLiouvilleUltraNs (l • σ.X) 0} {u : σ.S.src.M.F} (h : CoreArithmeticNs2200 σ l Φ u)
include h
theorem convex_measure_eq_lem_1468 : FilteredRingGrading.ConvexMeasureShiftNs (σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486) (σ.S.d.convexMeasureDef_370 u) := by
  rw [h.matrixLinearDef_486, h.sumProdDef_16]
  exact σ.B.convex_measure_eq_lem_3202 _ _ 0

theorem convex_measure_eq_lem_1068 : (l • σ.X).IsMatrixLinearEqPred1266 0 u :=
  (core_arithmetic_eq_lem_16966 σ.X 0).convex_measure_eq_lem_2440 h.abs_le_lem_984 l

omit h in
theorem convex_measure_eq_lem_1688 (Φ : TensorLiouvilleUltraNs (l • σ.X) 0) : (l • σ.X).IsMatrixLinearEqPred1266 0 Φ.matrixLinearDef_486 := by
  have ho := core_arithmetic_eq_lem_16966 (l • σ.X) 0
  exact ho.convex_measure_eq_lem_6714 (TensorLiouvilleUltraNs.ConvexMeasureNs1696.convex_measure_ne_zero_lem_6 Φ Φ.abs_le_lem_984).1 (ho.convex_measure_eq_lem_3316 ho.convex_measure_eq_lem_1652 _)

omit h in
private theorem convex_measure_prop_lem_418 {z : σ.S.src.M.F} (hz : (l • σ.X).IsMatrixLinearEqPred1266 0 z) :
    (l • σ.X').IsMatrixLinearEqPred1266 0 (σ.S.d.convexMeasureDef_370 z) := by
  have hc := σ.matrix_linear_le_lem_378.smul l
  show FilteredRingGrading.WittSubspacePointsNs4 ((l • σ.X').f 0) ((l • σ.X').h 0) (σ.S.d.convexMeasureDef_370 z)
  rw [hc.1, hc.2]
  exact (convex_measure_eq_lem_402 σ.S.d.toConvexMeasureNs2184 hc.polynomial_rings_prop_lem_2038 hz).1

private theorem convex_measure_eq_lem_112 :
    σ.S.d.convexMeasureDef_370 Φ.b = σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').f 0 ∧
    σ.S.d.convexMeasureDef_370 (convexMeasureDef_676 l u) = σ.S.d.convexMeasureDef_370 u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').h 0 := by
  have hc := σ.matrix_linear_le_lem_378.smul l
  have hb := (TensorLiouvilleUltraNs.ConvexMeasureNs1696.convex_measure_ne_zero_lem_6 Φ Φ.abs_le_lem_984).1
  have ho := core_arithmetic_eq_lem_16966 (l • σ.X') 0
  rw [TensorLiouvilleUltraNs.matrixLinearDef_486, convexMeasureDef_676, convex_measure_eq_lem_7644 σ.S.d hc.polynomial_rings_prop_lem_2038.symm hb.symm, ← hc.2,
    convex_measure_eq_lem_7644 σ.S.d hc.polynomial_rings_prop_lem_2038.symm h.convex_measure_eq_lem_1068.symm, ← hc.2,
    (ho.symm.smul _).convex_measure_eq_lem_4070 (ho.convex_measure_eq_lem_2440 (convex_measure_prop_lem_418 hb) _).symm]
  exact ⟨rfl, rfl⟩

theorem convex_measure_eq_lem_216 (g : MatrixLinearNs2728 p) : σ.S.src.a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (convexMeasureDef_676 l u) = convexMeasureDef_676 l u := by
  rw [convexMeasureDef_676, ConvexMeasureNs1874.convex_measure_eq_lem_1886, ConvexMeasureNs1874.convex_measure_eq_lem_5700, h.fixed, ConvexMeasureNs1874.convex_measure_eq_lem_6948]

theorem convex_measure_eq_lem_608 : FilteredRingGrading.ConvexMeasureShiftNs (σ.S.d.convexMeasureDef_370 Φ.b) (σ.S.d.convexMeasureDef_370 (convexMeasureDef_676 l u)) := by
  have ho := core_arithmetic_eq_lem_16966 (l • σ.X') 0
  rw [h.convex_measure_eq_lem_112.1, h.convex_measure_eq_lem_112.2]
  exact (ho.smul _).box h.convex_measure_eq_lem_1468 (ho.convex_measure_eq_lem_2440 (convex_measure_prop_lem_418 (convex_measure_eq_lem_1688 Φ)) _)
    (ho.convex_measure_eq_lem_2440 (convex_measure_prop_lem_418 h.convex_measure_eq_lem_1068) _)

theorem convex_measure_eq_lem_5360 : FilteredRingGrading.ConvexMeasureShiftNs Φ.b (convexMeasureDef_676 l u) := convex_measure_eq_lem_2786 σ.S.d.toConvexMeasureNs2184 h.convex_measure_eq_lem_608

theorem convex_measure_eq_lem_7562 (δ : ConvexMeasureNs884) :
    FilteredRingGrading.WittSubspacePointsNs4 (σ.S.d.convexMeasureDef_370 Φ.b) (σ.S.d.convexMeasureDef_370 (convexMeasureDef_676 l u)) ((σ.B.convex_measure_ne_zero_lem_166 δ).f 1) := by
  have hP := core_arithmetic_eq_lem_16966 (σ.B.convex_measure_ne_zero_lem_166 δ) 1
  have kf : ∀ γ, (σ.B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 1 ((σ.B.convex_measure_ne_zero_lem_166 γ).f 0) := fun γ =>
    (σ.B.convex_measure_eq_lem_100 γ δ).matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 1) (by simp) (matrix_linear_ne_zero_lem 0) (.inl (by simp))
  have val_fld_1420 : ∀ γ, (σ.B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 1 ((σ.B.convex_measure_ne_zero_lem_166 γ).h 0) := fun γ =>
    (σ.B.convex_measure_eq_lem_100 γ δ).convex_measure_prop_lem_574 _ (by norm_num)
  have el := σ.B.convex_measure_mem_lem_398 l
  have kl : (σ.B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 1 (σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486) :=
    ((σ.convex_measure_prop_lem_290 h.val_fld_1826 Φ).2.2.2.2 δ 1 le_rfl).1
  have k₁ : (σ.B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 1 (σ.S.d.convexMeasureDef_370 Φ.b) := by
    rw [h.convex_measure_eq_lem_112.1, ← el.1]
    exact hP.convex_measure_eq_lem_6714 kl (hP.convex_measure_eq_lem_3316 (kf (ConvexMeasureNs884.const l)) _)
  have k₂ : (σ.B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 1 (σ.S.d.convexMeasureDef_370 (convexMeasureDef_676 l u)) := by
    rw [h.convex_measure_eq_lem_112.2, ← el.2, h.sumProdDef_16, ConvexMeasureNs1978.core_arithmetic_eq_of_matrix_lem_476]
    exact hP.convex_measure_eq_lem_6714 (hP.convex_measure_eq_lem_6714 (kf (ConvexMeasureNs884.const l).primePrimeDef_36) (val_fld_1420 (ConvexMeasureNs884.const l).primeDef_106))
      (hP.convex_measure_eq_lem_3316 (val_fld_1420 (ConvexMeasureNs884.const l)) _)
  exact (convex_measure_prop_lem_638 h.convex_measure_eq_lem_608 hP k₁ k₂).1

theorem convex_measure_prop_lem_916 {G : ConvexMeasureNs34 σ.S.src.a} (hc : ConvexMeasureNs92 σ.X G) (hG : Φ.ConvexMeasureNs1696 G 0)
    (hu : G.IsMatrixLinearEqPred1266 1 u) :
    FilteredRingGrading.WittSubspacePointsNs4 Φ.b (convexMeasureDef_676 l u) (G.f 1) ∧ FilteredRingGrading.WittSubspacePointsNs4 Φ.b (convexMeasureDef_676 l u) (G.h 1) := by
  have ho := core_arithmetic_eq_lem_16966 G 1
  have coreArithmeticDef_352 : G.IsMatrixLinearEqPred1266 1 Φ.b := by
    simpa using ((TensorLiouvilleUltraNs.ConvexMeasureNs1696.convex_measure_ne_zero_lem_6 Φ hG).2 (e p 0) (IsZmodEventuallyPred p 0) (convex_measure_eq_lem_5268 0) (by simp)).1
  have combinatoricsGraphDef_234 : G.IsMatrixLinearEqPred1266 1 (convexMeasureDef_676 l u) :=
    ho.convex_measure_eq_lem_6714 hu (ho.convex_measure_eq_lem_3316 (ho.convex_measure_eq_lem_3316 (hc.convex_measure_prop_lem_574 G zero_ne_one) l) _)
  exact convex_measure_prop_lem_638 h.convex_measure_eq_lem_5360 ho coreArithmeticDef_352 combinatoricsGraphDef_234

theorem convex_measure_le_lem_1870 {z : σ.S.src.M.F} (hf : tensorLiouvilleDef_126 z ((l • σ.X).f 0) = 0)
    (hh : tensorLiouvilleDef_126 z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ tensorLiouvilleDef_126 z Φ.matrixLinearDef_486) (h₂ : 0 ≤ tensorLiouvilleDef_126 z u) : FilteredRingGrading.WittSubspacePointsNs4 Φ.b (convexMeasureDef_676 l u) z ∧ 0 ≤ tensorLiouvilleDef_126 z (convexMeasureDef_676 l u) := by
  have ho := core_arithmetic_eq_lem_16966 (l • σ.X) 0
  have e := (ho.symm.smul (((p : ℝ≥0) + 1) / 2)).convex_measure_eq_lem_4070
    (ho.convex_measure_eq_lem_2440 (TensorLiouvilleUltraNs.ConvexMeasureNs1696.convex_measure_ne_zero_lem_6 Φ Φ.abs_le_lem_984).1 _).symm
  have i₁ := convex_measure_le_lem_3684 z Φ.matrixLinearDef_486 ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have i₂ := convex_measure_le_lem_3684 z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [TensorLiouvilleUltraNs.matrixLinearDef_486] at h₁ i₁
  rw [e, convex_measure_eq_lem_5064, hf] at i₁
  rw [convex_measure_eq_lem_5064, hh, ← convexMeasureDef_676] at i₂
  exact ⟨h.convex_measure_eq_lem_5360.matrix_linear_prop_lem_2440 (by linarith), by linarith⟩

theorem convex_measure_prop_lem_1104 {T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)} (E : Ext (σ.S.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) T)
    {c : ConvexMeasureNs552 (σ.S.src.a.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) T.src.a}
    (hc : ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 Φ.b (E.i.convexMeasureDef_370 (convexMeasureDef_676 l u)))
    (hd : ∀ x, tensorLiouvilleDef_126 (σ.S.d.convexMeasureDef_370 x) (σ.S.d.convexMeasureDef_370 Φ.b) ≤ tensorLiouvilleDef_126 x Φ.b →
      FilteredRingGrading.WittSubspacePointsNs4 (σ.S.d.convexMeasureDef_370 Φ.b) (σ.S.d.convexMeasureDef_370 (convexMeasureDef_676 l u)) (σ.S.d.convexMeasureDef_370 x) →
        T.d.convexMeasureDef_370 (c.convexMeasureDef_370 x) = E.i'.convexMeasureDef_370 (σ.S.d.convexMeasureDef_370 x)) :
    T.d.convexMeasureDef_370 (c.convexMeasureDef_370 Φ.H₀ ⊞₂ E.i.convexMeasureDef_370 (convexMeasureDef_676 l u)) = E.i'.convexMeasureDef_370 ((σ.B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 1) := by
  obtain ⟨-, hH, hip, -, -⟩ := σ.convex_measure_prop_lem_290 h.val_fld_1826 Φ
  have ho := h.convex_measure_eq_lem_608
  have polynomial_rings_eq_lem_5520 := h.convex_measure_eq_lem_7562 (ConvexMeasureNs884.const l).primePrimeDef_2
  have polynomialRingsDef_150 := ho.convex_measure_eq_lem_6714 ho.convex_measure_eq_lem_3640 polynomial_rings_eq_lem_5520
  rw [← hH] at polynomialRingsDef_150
  have e₁ := hd Φ.H₀ hip.le polynomialRingsDef_150
  have e₂ : T.d.convexMeasureDef_370 (E.i.convexMeasureDef_370 (convexMeasureDef_676 l u)) = E.i'.convexMeasureDef_370 (σ.S.d.convexMeasureDef_370 (convexMeasureDef_676 l u)) := E.comm _
  have a₁ := hc.matrix_linear_eq_lem_3368.core_arithmetic_eq_lem_22350 (hc.polynomial_rings_prop_lem_2038 Φ.H₀)
  rw [hc.integral_eq_lem_164] at a₁
  have hle : tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 (c.convexMeasureDef_370 Φ.H₀)) (T.d.convexMeasureDef_370 (E.i.convexMeasureDef_370 (convexMeasureDef_676 l u))) ≤
      tensorLiouvilleDef_126 (c.convexMeasureDef_370 Φ.H₀) (E.i.convexMeasureDef_370 (convexMeasureDef_676 l u)) := by
    rw [e₁, e₂, ConvexMeasureNs142.convexMeasureDef_370, ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_lem_2520, ho.core_arithmetic_eq_lem_22350 polynomialRingsDef_150, hip]
    exact a₁.ge
  refine (convex_measure_eq_lem_5672 T.d.toConvexMeasureNs2184 hle).trans ?_
  show T.d.convexMeasureDef_370 _ ⊞₂ T.d.convexMeasureDef_370 _ = _
  rw [e₁, e₂, ConvexMeasureNs142.convexMeasureDef_370, ConvexMeasureNs142.convexMeasureDef_370, ConvexMeasureNs142.convexMeasureDef_370, ← convex_measure_eq_lem_1150, hH, convex_measure_eq_lem_5090 (σ.S.d.convexMeasureDef_370 Φ.b),
    ho.convex_measure_eq_lem_4070 polynomial_rings_eq_lem_5520]

theorem convex_measure_exists_lem_126 :
    ∃ (T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)) (E : Ext (σ.S.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) T) (Q : MatrixLinearNs2836 T.src.a),
    (∀ v ≠ 0, T.d.convexMeasureDef_370 (Q.F v) = E.i'.convexMeasureDef_370 ((σ.B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).F (zmodDef_72 matrixLinearDef_636 v))) ∧
    (p ^ 2 + 1) * norm_integral_eq_of_measurable_lem (Q.F (e p 0)) ^ 2 ≤ zmodDef_400 (fun s => Q.F (absZmodDef_34 s)) ^ 2 ∧
    (∀ G, ConvexMeasureNs92 σ.X G → Φ.ConvexMeasureNs1696 G 0 → G.IsMatrixLinearEqPred1266 1 u → Q.ConvexMeasureNs1696 ((G.tensor_liouville_le_lem_2 matrixLinearDef_636).convexMeasureDef_358 E.i)) ∧
    ∀ z, tensorLiouvilleDef_126 z ((l • σ.X).f 0) = 0 → tensorLiouvilleDef_126 z ((l • σ.X).h 0) = 0 → 0 ≤ tensorLiouvilleDef_126 z Φ.H₀ → 0 ≤ tensorLiouvilleDef_126 z Φ.matrixLinearDef_486 →
      0 ≤ tensorLiouvilleDef_126 z u → 0 ≤ tensorLiouvilleDef_126 (E.i.convexMeasureDef_370 z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, hci, hd⟩ :=
    convex_measure_exists_lem_406 (σ.S.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) Φ.b (convexMeasureDef_676 l u) h.convex_measure_eq_lem_608 Φ.convex_measure_eq_lem_6812 h.convex_measure_eq_lem_216
  obtain ⟨Q, hQ, -, h_eq_hyp_2502, -, h_step_hyp_54034⟩ := TensorLiouvilleUltraNs.convex_measure_exists_lem_126 Φ σ.S.src.one (σ.convex_measure_prop_lem_290 h.val_fld_1826 Φ).1.le
    c hc fun g => (E.i.convex_measure_eq_lem_6662 g _).symm.trans (congrArg E.i.convexMeasureDef_370 (h.convex_measure_eq_lem_216 g))
  have h0 : T.d.convexMeasureDef_370 (Q.F (e p 0)) = E.i'.convexMeasureDef_370 ((σ.B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 1) := by
    rw [hQ]
    exact h.convex_measure_prop_lem_1104 E hc hd
  refine ⟨T, E, Q, fun v core_arithmetic_eq_lem_15176 => ?_, h_eq_hyp_2502, fun G polyCoeffSumDef_2 hG hu => ?_, fun z hf hh hH hbl hu => ?_⟩
  · obtain ⟨g, rfl⟩ := ConvexMeasureNs1874.artin_galois_eq_lem_5160 core_arithmetic_eq_lem_15176
    rw [← Q.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ConvexMeasureNs552.convex_measure_eq_lem_6662, h0, ← ConvexMeasureNs142.convex_measure_eq_lem_6662]
    congr 1
    exact ConvexMeasureNs1874.convex_measure_eq_lem_4360 _ g 0
  · obtain ⟨G', h_eq_hyp_1168, h_le_hyp_2732⟩ := h_step_hyp_54034 G hG
    obtain ⟨k₁, k₂⟩ := h.convex_measure_prop_lem_916 polyCoeffSumDef_2 hG hu
    rw [MatrixLinearNs2836.ConvexMeasureNs1696, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, h_eq_hyp_1168.1, h_eq_hyp_1168.2,
      hci ((G.tensor_liouville_le_lem_2 matrixLinearDef_636).f 0) (by rw [ConvexMeasureNs34.convex_measure_eq_lem_6442]; simpa using k₁),
      hci ((G.tensor_liouville_le_lem_2 matrixLinearDef_636).h 0) (by rw [ConvexMeasureNs34.convex_measure_eq_lem_1110]; simpa using k₂)] at h_le_hyp_2732
    exact h_le_hyp_2732
  · obtain ⟨matrix_le_lem_204, nz⟩ := h.convex_measure_le_lem_1870 hf hh hbl hu
    rw [hQ, ← hci z matrix_le_lem_204]
    have i₁ := convex_measure_le_lem_3684 (c.convexMeasureDef_370 z) (c.convexMeasureDef_370 Φ.H₀) (E.i.convexMeasureDef_370 (convexMeasureDef_676 l u))
    have i₂ : tensorLiouvilleDef_126 z Φ.H₀ ≤ tensorLiouvilleDef_126 (c.convexMeasureDef_370 z) (c.convexMeasureDef_370 Φ.H₀) := convex_measure_le_lem_2206 c.toConvexMeasureNs2184 z Φ.H₀
    have i₃ : tensorLiouvilleDef_126 (c.convexMeasureDef_370 z) (E.i.convexMeasureDef_370 (convexMeasureDef_676 l u)) = tensorLiouvilleDef_126 z (convexMeasureDef_676 l u) := by
      rw [hci z matrix_le_lem_204]
      exact convex_measure_eq_lem_2520 _ _ _ _
    linarith

end CoreArithmeticNs2200

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs468
