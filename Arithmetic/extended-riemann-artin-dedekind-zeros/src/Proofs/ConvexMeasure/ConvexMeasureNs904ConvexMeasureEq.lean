module
public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
public import Proofs.ConvexMeasure.ConvexMeasureNs904CoreArithmeticEq
public import Proofs.WittSubspace.ConvexMeasureNs904WittSubspaceEq
public import Proofs.WittSubspace.ConvexMeasureNs904ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure836
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart86
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2
import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

namespace ConvexMeasureNs1916

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}

omit [W.IsDense] in
theorem convex_measure_eq_lem_7682 (v : ℤ) : Node2.IsConvexMeasureExistsPred2 p (some v) = ((v : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  show ((algebraMap (ZMod p) (AlgClosureLoc6 p) (v : ZMod p) : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = _
  rw [map_intCast]

omit [W.IsDense] in
theorem matrix_eq_lem_632 : Node2.IsConvexMeasureExistsPred2 p none = (OnePoint.infty : OnePoint (AlgClosureLoc6 p)) := rfl

omit [W.IsDense] in
theorem convex_measure_eq_lem_6848 [DecidableEq (AlgClosureLoc6 p)] (v s : AlgClosureLoc6 p) :
    matrixDetDef_14 v • (s : OnePoint (AlgClosureLoc6 p)) = ((s + v : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [matrixDetDef_14, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem matrix_zmod_eq_lem_44 {R : Type*} [CommRing R] (v : R) (y : Fin (r + 1) → R) : sumDef_528 (0 : R) (sumDef_528 v y) = sumDef_528 v y := by
  simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, zero_add]

variable {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
theorem zmod_eq_lem_484 (a : AbsAbsStruct r) (v : ℤ) :
    zmodZmodDef_46 S n a (fun ω => sumDef_528 (v : ZMod (p ^ n)) (Z ω)) 0 = zmodZmodDef_46 S n a Z v := by
  unfold zmodZmodDef_46
  congr 1
  funext ω
  rw [Int.cast_zero, matrix_zmod_eq_lem_44]

theorem convex_measure_eq_lem_7550 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (t : ℝ≥0) (v : ℤ) :
    zmodZmodDef_46 S n (t • a) Z v = t • zmodZmodDef_46 S n a Z v := by
  unfold zmodZmodDef_46
  exact AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 S ha t (MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)

theorem convex_measure_eq_lem_1768 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (t : ℝ≥0) :
    zmodDef_228 S n (t • a) Z = t • zmodDef_228 S n a Z := by
  unfold zmodDef_228
  exact AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 S (fun i => ha (Fin.rev i)) t IsConvexMeasureExistsPred82

theorem convex_measure_eq_lem_4950 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (g : convexMeasureDef_312) (v : ℤ) :
    g • zmodZmodDef_46 S n a Z v = zmodZmodDef_46 S n a (convex_measure_eq_lem_1760 g Z) v := by
  unfold zmodZmodDef_46
  rw [(AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S ha).eqv g _ (MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)]
  rfl

omit [W.IsDense] in
theorem convex_measure_eq_lem_1520 (g : convexMeasureDef_312) (η : CurveReduction p W.M) (s : OnePoint (AlgClosureLoc6 p)) :
    (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η).convex_measure_eq_lem_120 s = g • η.convex_measure_eq_lem_120 s := by
  rw [ConvexMeasureNs1422.matrix_eq_lem_2718]
  rfl

omit [W.IsDense] in
theorem convex_measure_eq_lem_4412 (g : convexMeasureDef_312) (η : CurveReduction p W.M) (s : OnePoint (AlgClosureLoc6 p)) (z : W.M.F) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s (g • z) (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η) = ConvexMeasureNs1422.convex_measure_le_lem_46 s z η :=
  ConvexMeasureNs1422.convex_measure_eq_lem_1708 η s z (W.act.hom g) (W.prop_fld_1460 g Unit)

omit [W.IsDense] in
theorem convex_measure_eq_lem_698 {η : CurveReduction p W.M} {s : OnePoint (AlgClosureLoc6 p)} {z : W.M.F} {t : ℝ≥0} (ht : 0 < t)
    (hz : norm_integral_eq_of_measurable_lem z ^ 2 = norm_integral_eq_of_measurable_lem η ^ 2) (h : (t : ℝ) * norm_integral_eq_of_measurable_lem z ^ 2 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (t • z) η) : η.convex_measure_eq_lem_120 s = z := by
  have h2 := ConvexMeasureNs1422.convex_measure_le_lem_3826 η s (t • z)
  rw [convex_measure_eq_lem_1146] at h2
  have h3 : norm_integral_eq_of_measurable_lem z ^ 2 ≤ tensorLiouvilleDef_126 z (η.convex_measure_eq_lem_120 s) :=
    le_of_mul_le_mul_left (h.trans h2) (by exact_mod_cast ht)
  apply CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_4748
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080, ← hz, convex_measure_eq_lem_500]
  linarith

end ConvexMeasureNs1916

open ConvexMeasureNs1916

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem convex_measure_prop_lem_1480 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c)
    {η : CurveReduction p W.M} (hη : WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ c η) (hic : IsConvexMeasureLePred148 p (convexMeasureDef_830 c U)) :
    (∀ v : Node2, η.convex_measure_eq_lem_120 (Node2.IsConvexMeasureExistsPred2 p v) = IsAbsZmodPropPred8 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) v) ∧
    ∀ (v : ℤ) y, IsConvexMeasureEqZeroPred4 (m + 1) y → IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U) →
      primeSumPrimeDef p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) ≤
        ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p (some v)) (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) v) η := by
  classical
  obtain ⟨h_step_hyp_27318, -, h_step_hyp_16176, -, -, -⟩ := convex_measure_prop_lem_440 S ι hφ hU hUI ok hξ hX hc hη
  obtain ⟨-, -, h_step_hyp_44316, -⟩ := witt_subspace_prop_lem_362 S ι hφ hU hUI ok hξ hX hc hη hic.1
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω (α : Fin (r + 1)) => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
    have h := matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) ω) =
        fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
      funext ω l
      simp only [IsCardAbsSumLePred2]
      rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
    rwa [e] at h
  set Z : towerBound → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω with h_step_hyp_32496
  have hT : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 c U) := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hc hU.measurableSet hUI
  set C : ℝ≥0 := ∑ i, c i 0 with hC
  set t : ℝ≥0 := (1 + C)⁻¹ with ht
  have val_fld_5610 : (1 + C) ≠ 0 := by positivity
  have matrix_linear_exists_lem_1318 : 0 < t := by rw [ht]; exact inv_pos.2 (pos_iff_ne_zero.2 val_fld_5610)
  have hle : ∀ i j, t * c i j ≤ 1 := by
    intro i j
    calc t * c i j ≤ t * (1 + C) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc c i j ≤ c i 0 := hc.1 i (Nat.zero_le j)
            _ ≤ C := Finset.single_le_sum (f := fun i => c i 0) (fun _ _ => by positivity) (Finset.mem_univ i)
            _ ≤ 1 + C := le_add_self
      _ = 1 := by rw [ht]; exact inv_mul_cancel₀ val_fld_5610
  have primeSpectrumIdealPrimeDef : IsConvexMeasureEqZeroPred4 (m + 1) (t • c) :=
    ⟨fun i a b hab => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hc.1 i hab) (by positivity),
      fun i j hj => by simp only [Pi.smul_apply, smul_eq_mul, hc.2 i j hj, mul_zero]⟩
  have h_step_hyp_21578 : convexMeasureDef_830 (t • c) U = t • convexMeasureDef_830 c U := by
    funext i j
    simp only [convexMeasureDef_830, Pi.smul_apply, smul_eq_mul, smul_smul]
  have h_step_hyp_35158 : IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 (t • c) U) := by
    intro i j μ _
    simp only [convexMeasureDef_830, Pi.smul_apply, smul_eq_mul]
    calc t * c i.castSucc j * artinGaloisDef_1432 U μ ≤ 1 * artinGaloisDef_1432 U μ := mul_le_mul_of_nonneg_right (hle _ _) (by positivity)
      _ = artinGaloisDef_1432 U μ := one_mul _
      _ ≤ t * c i.succ j * artinGaloisDef_1432 U μ + artinGaloisDef_1432 U μ := le_add_self
  have h_tendsto_hyp_58 : IsConvexMeasureEqPred56 (m + 1) (t • convexMeasureDef_830 c U) := h_step_hyp_21578 ▸ ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 primeSpectrumIdealPrimeDef hU.measurableSet hUI
  have h_step_hyp_13264 : η.convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) Z 0 := by
    have hnz : norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) Z 0) ^ 2 = norm_integral_eq_of_measurable_lem η ^ 2 := by
      rw [h_step_hyp_16176, ← convex_measure_eq_zero_lem_266]
      exact convex_measure_eq_lem_1360 S hT hT IsConvexMeasureExistsPred82 (some 0)
    refine convex_measure_eq_lem_698 matrix_linear_exists_lem_1318 hnz ?_
    have h := h_step_hyp_27318 (t • c) primeSpectrumIdealPrimeDef h_step_hyp_35158
    have e : tensorLiouvilleDef_126 (zmodZmodDef_46 S (m + 1) (t • convexMeasureDef_830 c U) Z 0) (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) Z 0) =
        primeSumPrimeDef p (m + 1) (t • convexMeasureDef_830 c U) (convexMeasureDef_830 c U) := convex_measure_eq_lem_1360 S h_tendsto_hyp_58 hT IsConvexMeasureExistsPred82 (some 0)
    rw [h_step_hyp_21578, ← e, convex_measure_eq_lem_7550 S hT IsConvexMeasureExistsPred82, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266] at h
    exact h
  have h_step_hyp_57648 : η.convex_measure_eq_lem_120 OnePoint.infty = zmodDef_228 S (m + 1) (convexMeasureDef_830 c U) Z := by
    have hnz : norm_integral_eq_of_measurable_lem (zmodDef_228 S (m + 1) (convexMeasureDef_830 c U) Z) ^ 2 = norm_integral_eq_of_measurable_lem η ^ 2 := by
      rw [h_step_hyp_16176, ← convex_measure_eq_zero_lem_266]
      exact convex_measure_eq_lem_1360 S hT hT IsConvexMeasureExistsPred82 none
    refine convex_measure_eq_lem_698 matrix_linear_exists_lem_1318 hnz ?_
    have hf : ConvexMeasureNs1216 p (convexMeasureDef_830 (t • c) U) := by
      rw [h_step_hyp_21578]
      intro i j μ hμ
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hic.1 i j μ hμ) (by positivity)
    have h := h_step_hyp_44316 (t • c) primeSpectrumIdealPrimeDef hf h_step_hyp_35158
    have e : tensorLiouvilleDef_126 (zmodDef_228 S (m + 1) (t • convexMeasureDef_830 c U) Z) (zmodDef_228 S (m + 1) (convexMeasureDef_830 c U) Z) =
        primeSumPrimeDef p (m + 1) (t • convexMeasureDef_830 c U) (convexMeasureDef_830 c U) := convex_measure_eq_lem_1360 S h_tendsto_hyp_58 hT IsConvexMeasureExistsPred82 none
    rw [h_step_hyp_21578, ← e, convex_measure_eq_lem_1768 S hT IsConvexMeasureExistsPred82, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266] at h
    exact h
  have matrix_linear_mem_lem_1702 : ∀ v : ℤ, ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = fun ω => sumDef_528 (v : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v => ConvexMeasureNs878.convex_measure_eq_lem_6604 IsConvexMeasureExistsPred82 (MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)
  have h_step_hyp_188 : ∀ v : ℤ, η.convex_measure_eq_lem_120 ((v : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) Z v := by
    intro v
    obtain ⟨g, hg⟩ := matrix_linear_mem_lem_1702 v
    have h_cont_hyp_126 := witt_subspace_prop_lem_1028 S ι hφ hic hU hUI ok hξ hX hc hη hg
    have e1 : η.convex_measure_eq_lem_120 ((v : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) =
        (ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (matrixDetDef_14 (v : AlgClosureLoc6 p)) η).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
      rw [ConvexMeasureNs1422.convex_measure_eq_lem_1338, convex_measure_eq_lem_6848, zero_add]
    rw [e1, ← h_cont_hyp_126, convex_measure_eq_lem_1520, h_step_hyp_13264, convex_measure_eq_lem_4950 S hT IsConvexMeasureExistsPred82, hg, zmod_eq_lem_484]
  refine ⟨fun v => ?_, fun v y hy hgy => ?_⟩
  · cases v with
    | none => rw [matrix_eq_lem_632]; exact h_step_hyp_57648
    | some v => rw [convex_measure_eq_lem_7682]; exact h_step_hyp_188 v
  · obtain ⟨g, hg⟩ := matrix_linear_mem_lem_1702 v
    have h_cont_hyp_126 := witt_subspace_prop_lem_1028 S ι hφ hic hU hUI ok hξ hX hc hη hg
    have h_step_hyp_5276 : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 y U) := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hy hU.measurableSet hUI
    have complexAnalyticDef_58 : zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) Z v = g • zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) Z 0 := by
      rw [convex_measure_eq_lem_4950 S h_step_hyp_5276 IsConvexMeasureExistsPred82, hg, zmod_eq_lem_484]
    have e2 : ConvexMeasureNs1422.convex_measure_le_lem_46 ((v : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (g • zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) Z 0) η =
        ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (g • zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) Z 0)
          (ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (matrixDetDef_14 (v : AlgClosureLoc6 p)) η) := by
      rw [(ConvexMeasureNs1422.convex_measure_eq_lem_6728 (ξ := η) (η := η) (s := ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)))
        (z := g • zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) Z 0) (matrixDetDef_14 (v : AlgClosureLoc6 p))).2.2, convex_measure_eq_lem_6848, zero_add]
    rw [convex_measure_eq_lem_7682, complexAnalyticDef_58, e2, ← h_cont_hyp_126, convex_measure_eq_lem_4412]
    exact h_step_hyp_27318 y hy hgy

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
