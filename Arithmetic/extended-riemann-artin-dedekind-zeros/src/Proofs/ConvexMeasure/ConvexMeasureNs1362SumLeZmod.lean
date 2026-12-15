module
public import Proofs.ConvexMeasure.ConvexMeasureNs1362ContMeasurableLe
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs402ConvexMeasure1502
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegralZmod
public import Proofs.ConvexMeasure.ConeSumLeZmod
import Proofs.CoreArithmetic.ConvexMeasureNs688ConeAbsLe1556Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1362

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

private theorem sum_le_of_zmod_lem_16 (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F)
    (s : OnePoint (ZMod p)) (u : W.M.F) : ∑ v ∈ N, tensorLiouvilleDef_126 (z v) u ≤ tensorLiouvilleDef_126 (zmodDef_6 p N z s) u := by
  have h := sum_le_lem_424 p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))
    (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) u
  rw [Finset.sum_map] at h
  simpa only [ConvexMeasureFrameNs.zmod_mem_lem_34, zmodDef_6] using h

private theorem convex_measure_eq_lem_6976 {PolynomialRingsNs1632 : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 PolynomialRingsNs1632 b) (h_step_hyp_15138 : PolynomialRingsNs1632 ≤ n) :
    AnalyticZeroFree.ConvexMeasureNs1910 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (h_step_hyp_15138.trans hm)⟩

private theorem convex_measure_eq_lem_2894 (a : ℝ≥0) (lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (((a • coreArithmeticDef_1914 r b c) i j μ + (a • coreArithmeticDef_1914 r b c) (Fin.rev i) j μ : ℝ≥0) : ℝ) *
        (convexMeasureDef_502 r (a : ℝ) lo b c B i j μ : ℝ) =
      2 / 3 * ((convexMeasureDef_502 r (a : ℝ) lo b c B i j μ : ℝ) * (convexMeasureDef_502 r (a : ℝ) lo b c B i j μ : ℝ)) := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  have core_arithmetic_eq_lem_15176 : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
  simp only [convexMeasureDef_502, coreArithmeticDef_1914, Pi.smul_apply, smul_eq_mul, core_arithmetic_eq_lem_15176]
  by_cases h : μ ∈ convexMeasureDef_88 (a : ℝ) lo B
  · rw [Set.indicator_of_mem h, Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hi]
    ring
  · simp [Set.indicator_of_notMem h]

private theorem convex_measure_eq_lem_5986 {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : IsConvexMeasureEqPred56 n (a • coreArithmeticDef_1914 r b c)) (hK : IsConvexMeasureEqPred56 n (convexMeasureDef_502 r (a : ℝ) lo b c B)) (i : Fin (r + 1)) :
    AnalyticZeroFree.Cone.matrixMatrixDef_4 p n ((a • coreArithmeticDef_1914 r b c) i) (convexMeasureDef_502 r (a : ℝ) lo b c B i) +
        AnalyticZeroFree.Cone.matrixMatrixDef_4 p n ((a • coreArithmeticDef_1914 r b c) (Fin.rev i)) (convexMeasureDef_502 r (a : ℝ) lo b c B i) =
      2 / 3 * AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (convexMeasureDef_502 r (a : ℝ) lo b c B i) (convexMeasureDef_502 r (a : ℝ) lo b c B i) := by
  rw [← AnalyticZeroFree.convex_measure_eq_lem_3774 (hA i) (hA (Fin.rev i)) (hK i)]
  unfold AnalyticZeroFree.Cone.matrixMatrixDef_4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [Set.indicator_of_mem hμ]
    exact convex_measure_eq_lem_2894 a lo b c B i j μ
  · simp [Set.indicator_of_notMem hμ]

private theorem convex_measure_eq_lem_4628 {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : IsConvexMeasureEqPred56 n (a • coreArithmeticDef_1914 r b c)) (hK : IsConvexMeasureEqPred56 n (convexMeasureDef_502 r (a : ℝ) lo b c B)) :
    3 * primeSumPrimeDef p n (a • coreArithmeticDef_1914 r b c) (convexMeasureDef_502 r (a : ℝ) lo b c B) =
      primeSumPrimeDef p n (convexMeasureDef_502 r (a : ℝ) lo b c B) (convexMeasureDef_502 r (a : ℝ) lo b c B) := by
  unfold primeSumPrimeDef
  have h_step_hyp_32032 : ∑ i, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n ((a • coreArithmeticDef_1914 r b c) (Fin.rev i)) (convexMeasureDef_502 r (a : ℝ) lo b c B i) =
      ∑ i, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n ((a • coreArithmeticDef_1914 r b c) i) (convexMeasureDef_502 r (a : ℝ) lo b c B i) :=
    Equiv.sum_comp Fin.revPerm fun i => AnalyticZeroFree.Cone.matrixMatrixDef_4 p n ((a • coreArithmeticDef_1914 r b c) i) (convexMeasureDef_502 r (a : ℝ) lo b c B i)
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => convex_measure_eq_lem_5986 (p := p) hA hK i
  rw [Finset.sum_add_distrib, h_step_hyp_32032, ← Finset.mul_sum] at hsum
  linarith

theorem convex_measure_le_of_card_zmod_lem_4 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : ConvexMeasureStruct52 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → Node2)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {Δ : Type} {Z' : towerBound → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (h_eq_hyp_5036 : Indep Z Z') {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) (s : Node2) :
    norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s) ^ 2 ≤
      tensorLiouvilleDef_126 (zmodDef_202 S L r N ℓ y Z s) (IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s) := by
  have hK : IsConvexMeasureEqPred56 n (convexMeasureDef_502 r L.a L.lo L.b L.c B) := convex_measure_prop_of_measurable_lem_52 L hB.1
  have hA : IsConvexMeasureEqPred56 n (L.a • coreArithmeticDef_1914 r L.b L.c) :=
    ConvexMeasureNs402.convex_measure_prop_lem_1502 L.a (convex_measure_eq_lem_6976 L.val_fld_794 L.prop_fld_1900) (convex_measure_eq_lem_6976 L.val_fld_3512 L.prop_fld_1900)
  have hu : ∀ v, IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s = IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z (ℓ v) :=
    fun v => (convex_measure_eq_lem_7518 S hK (fun _ => rfl) IsConvexMeasureExistsPred82 s).trans (convex_measure_eq_lem_7518 S hK (fun _ => rfl) IsConvexMeasureExistsPred82 (ℓ v)).symm
  have h_abs_hyp_36 : ∀ v ∈ N, primeSumPrimeDef p n (L.a • coreArithmeticDef_1914 r L.b L.c) (convexMeasureDef_502 r L.a L.lo L.b L.c B) ≤
      tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n (L.a • coreArithmeticDef_1914 r L.b L.c) Z (ℓ v) ⊞₂ y v) (IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s) := by
    intro v core_arithmetic_eq_lem_15176
    have h0 : tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s) (y v) = 0 :=
      convex_measure_eq_zero_lem_192 h_eq_hyp_5036 (abs_eq_lem_548 S hK IsConvexMeasureExistsPred82 s) (abs_eq_lem_228 S hK IsConvexMeasureExistsPred82 s) (hy v core_arithmetic_eq_lem_15176)
    have hg : tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s) (IsAbsZmodPropPred8 S n (L.a • coreArithmeticDef_1914 r L.b L.c) Z (ℓ v)) =
        primeSumPrimeDef p n (L.a • coreArithmeticDef_1914 r L.b L.c) (convexMeasureDef_502 r L.a L.lo L.b L.c B) := by
      rw [convex_measure_eq_lem_500, hu v]
      exact convex_measure_eq_lem_1360 S hA hK IsConvexMeasureExistsPred82 (ℓ v)
    have hb := convex_measure_le_lem_3684 (IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s) (IsAbsZmodPropPred8 S n (L.a • coreArithmeticDef_1914 r L.b L.c) Z (ℓ v)) (y v)
    rw [convex_measure_eq_lem_500]
    linarith
  have hsum := sum_le_of_zmod_lem_16 N (fun v => IsAbsZmodPropPred8 S n (L.a • coreArithmeticDef_1914 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.IsSubmoduleIffPred p)
    (IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s)
  have hle := Finset.sum_le_sum h_abs_hyp_36
  rw [Finset.sum_const, hN, nsmul_eq_mul] at hle
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (convexMeasureDef_502 r L.a L.lo L.b L.c B) Z s) ^ 2 =
      primeSumPrimeDef p n (convexMeasureDef_502 r L.a L.lo L.b L.c B) (convexMeasureDef_502 r L.a L.lo L.b L.c B) := by
    rw [← convex_measure_eq_zero_lem_266]
    exact convex_measure_eq_lem_1360 S hK hK IsConvexMeasureExistsPred82 s
  have h3 := convex_measure_eq_lem_4628 (p := p) hA hK
  have hL : zmodDef_202 S L r N ℓ y Z s =
      zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S n (L.a • coreArithmeticDef_1914 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.IsSubmoduleIffPred p) := rfl
  rw [hL, h_step_hyp_16176]
  push_cast at hle
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1362
