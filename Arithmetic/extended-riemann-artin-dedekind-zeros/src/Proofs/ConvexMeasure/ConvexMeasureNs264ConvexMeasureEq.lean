module
public import Proofs.ConvexMeasure.ConvexMeasureNs264PrimeZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188Zmod382
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasure1488
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2132ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs682MeasurableExists6
public import Proofs.ConvexMeasure.ConvexMeasureNs1284ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs2396SuppEq50Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650DerivNormEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → Node2}

private theorem convex_measure_eq_lem_5270 (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (t • γ) = t • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 γ := by
  funext j μ
  simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.smul_apply]
  split_ifs <;> simp

private theorem convex_measure_eq_lem_6308 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S 1 (fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) =
      S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
  have hcg : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by
    simpa using AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_mem_lem_494 (p := p) hUI (1 : ℝ≥0)
  rw [MatrixLinearNs2396.supp_eq_lem_50, S.matrix_linear_exists_lem_846 h_step_hyp_7150.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120.deriv_norm_eq_zero_of_supp_lem
  refine congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun l => ?_)
  rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  exact (AnalyticZeroFree.Cone.convex_measure_eq_of_measurable_lem_34 S (AnalyticZeroFree.ConvexMeasureNs1286.measurable_le_lem_24 hUo.measurableSet)
    ⟨p, AnalyticZeroFree.Cone.ConvexMeasureNs2132.artin_galois_le_of_val_lem hW hUI⟩ le_rfl
    (MatrixLinearNs2396.matrix_linear_eq_lem_8334 (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p 0))) hcg)

private theorem convex_measure_eq_lem_3494 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    {T : AbsAbsStruct r} (a b : ℝ≥0)
    (hT : T = a • convexMeasureDef_56 r 1 (artinGaloisDef_1432 U) + fun _ => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (b • artinGaloisDef_1432 U)) (u : Node2) :
    IsAbsZmodPropPred8 S 1 T (zmodDef_382 ι r) u =
      a • IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) u ⊞₂ b • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
  have hst : AnalyticZeroFree.ConvexMeasureNs1910 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) :=
    AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_prop_of_measurable_lem_18 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (zmodDef_382 (p := p) ι r) := ConvexMeasureNs560.convex_measure_eq_lem_6850
  have hUT : IsConvexMeasureEqPred56 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) := ConvexMeasureNs560.convex_measure_prop_lem_216 hW hUo hUI
  have hC : IsConvexMeasureEqPred56 1 (fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) := fun _ => hst
  have h_step_hyp_25766 : IsConvexMeasureEqPred56 1 (a • convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) := fun i => AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 a (hUT i)
  have hb : (fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (b • artinGaloisDef_1432 U)) =
      b • fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U) := by
    funext i
    rw [convex_measure_eq_lem_5270]
    rfl
  have h_step_hyp_6868 : IsConvexMeasureEqPred56 1 (b • fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) :=
    fun i => AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 b (hC i)
  rw [hT, hb, convex_measure_eq_lem_5826 S h_step_hyp_25766 h_step_hyp_6868 IsConvexMeasureExistsPred82, convex_measure_eq_lem_6202 S hUT a IsConvexMeasureExistsPred82, convex_measure_eq_lem_6202 S hC b IsConvexMeasureExistsPred82,
    convex_measure_eq_lem_7518 S hC (fun _ => rfl) IsConvexMeasureExistsPred82, convex_measure_eq_lem_6308 S hW hUo hUI h_step_hyp_7150]

theorem convex_measure_eq_of_zmod_lem_476 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0)
    {x : OnePoint (ZMod p) → W.M.F} (hx : ∀ v ∈ N, IsConvexMeasureEqPred28 (zmodDef_292 S U lam ι r ℓ) (x v))
    (hxl : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) (x v))
    (s : OnePoint (ZMod p)) :
    zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (a v • artinGaloisDef_1432 U)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (b v • artinGaloisDef_1432 U)))
        (zmodDef_382 ι r) (ℓ v) ⊞₂ x v) s =
      IsAbsZmodPropPred8 S 1 (convexMeasureDef_104 r U (zmodZmodDef_106 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (zmodDef_382 ι r) (ℓ (zmodZmodDef_230 N a s)) ⊞₂
        zmodDef_6 p N x s := by
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) :=
    (S.matrix_linear_prop_lem_890 h_step_hyp_7150 0 (r + 1)).1
  have h_step_hyp_50910 : S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) ⊞₂ S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1) = 0 := h_eq_hyp_3362
  have h_step_hyp_28710 : S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1) ⊞₂ S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) = 0 := by
    rw [CoreArithmeticNs2318.convex_measure_eq_lem_5090]; exact h_step_hyp_50910
  have hP : ∀ u : Node2, CoreArithmeticNs3666.ConvexMeasureNs1122 (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1))
      (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) u) := fun u =>
    (ConvexMeasureNs878.convex_measure_eq_lem_526 h_eq_hyp_3362.symm (ConvexMeasureNs560.convex_measure_prop_lem_776 S hW hUo hUI h_step_hyp_7150 (r := r) (ι := ι) u)).symm
  have matrix_linear_exists_lem_288 : ∀ u : Node2, CoreArithmeticNs3666.ConvexMeasureNs1122 (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1))
      (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) :=
    fun u => ConvexMeasureNs1122.box h_step_hyp_50910 (hP u) ((convex_measure_eq_lem_1828 h_step_hyp_28710).symm.smul _)
  have hUT : ∀ u : Node2, IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) u =
      (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) ⊞₂
        ((r : ℝ≥0) / 2) • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) :=
    fun u => (ConvexMeasureNs1122.witt_subspace_prop_lem_2 (convex_measure_eq_zero_lem_706 h_step_hyp_28710 _) ((hP u).symm.abs_eq_lem_10 _)).symm
  have hxp : ∀ v ∈ N, CoreArithmeticNs3666.ConvexMeasureNs1122 (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) (x v) :=
    fun v core_arithmetic_eq_lem_15176 => (ConvexMeasureNs878.convex_measure_eq_lem_526 h_eq_hyp_3362.symm (hxl v core_arithmetic_eq_lem_15176)).symm
  have hmul : ∀ (t c : ℝ≥0) (u : Node2),
      t • IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) u ⊞₂ c • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) =
        t • (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) ⊞₂
          (t * ((r : ℝ≥0) / 2) + c) • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
    intro t c u
    conv_lhs => rw [hUT u]
    rw [CoreArithmeticNs2318.convex_measure_eq_lem_5054, smul_smul, CoreArithmeticNs2318.core_arithmetic_eq_lem_19598]
  have hA : ∀ v ∈ N,
      IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (a v • artinGaloisDef_1432 U)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (b v • artinGaloisDef_1432 U))) (zmodDef_382 ι r) (ℓ v) ⊞₂
          x v =
        (a v • (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ v) ⊞₂ ((r : ℝ≥0) / 2) • S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) ⊞₂
          x v) ⊞₂ (a v * ((r : ℝ≥0) / 2) + b v) • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
    intro v core_arithmetic_eq_lem_15176
    rw [convex_measure_eq_lem_3494 S hW hUo hUI h_step_hyp_7150 (T := primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (a v • artinGaloisDef_1432 U)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (b v • artinGaloisDef_1432 U)))
      (a v) (b v) ?_ (ℓ v), hmul]
    · exact ConvexMeasureFrameNs.matrix_linear_eq_lem_1116 h_eq_hyp_3362 ((matrix_linear_exists_lem_288 _).smul _) (hxp v core_arithmetic_eq_lem_15176) _
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [primeZmodDef, convexMeasureDef_56, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  have h_eq_hyp_6180 : zmodDef_6 p N (fun v => a v • (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ v) ⊞₂
        ((r : ℝ≥0) / 2) • S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) ⊞₂ x v) s =
      zmodZmodDef_106 N a • (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ (zmodZmodDef_230 N a s)) ⊞₂
        ((r : ℝ≥0) / 2) • S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) ⊞₂ zmodDef_6 p N x s := by
    have h := convex_measure_eq_of_zmod_lem_234 p W.mass (convex_measure_prop_lem_1798 S hW hUo hUI h_step_hyp_7150 hℓ) N
      (fun u => x (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) u)) (fun v core_arithmetic_eq_lem_15176 => by simpa using hx v core_arithmetic_eq_lem_15176) a
      (fun u => a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) u)) (fun v _ => by simp) s
    unfold zmodDef_6
    simp only [zmodDef_292, ConvexMeasureFrameNs.zmod_mem_lem_34] at h
    exact h
  have hle : zmodZmodDef_106 N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
    calc zmodZmodDef_106 N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by
          gcongr
          exact sum_le_lem_710 N a
      _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by
          rw [Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self
  have hT : IsAbsZmodPropPred8 S 1 (convexMeasureDef_104 r U (zmodZmodDef_106 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (zmodDef_382 ι r)
      (ℓ (zmodZmodDef_230 N a s)) =
        zmodZmodDef_106 N a • (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ (zmodZmodDef_230 N a s)) ⊞₂
          ((r : ℝ≥0) / 2) • S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) ⊞₂
        (∑ v ∈ N, (a v * ((r : ℝ≥0) / 2) + b v)) • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
    rw [convex_measure_eq_lem_3494 S hW hUo hUI h_step_hyp_7150 (T := convexMeasureDef_104 r U (zmodZmodDef_106 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2)))
      (zmodZmodDef_106 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) - zmodZmodDef_106 N a * (r : ℝ≥0) / 2) ?_ _, hmul]
    · congr 2
      have e : zmodZmodDef_106 N a * ((r : ℝ≥0) / 2) = zmodZmodDef_106 N a * (r : ℝ≥0) / 2 := by ring
      rw [e, add_tsub_cancel_of_le hle]
      exact Finset.sum_congr rfl fun v _ => by ring
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [convexMeasureDef_104, convexMeasureDef_56, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      ring
  rw [ConvexMeasureFrameNs.convex_measure_eq_lem_7684 N s hA,
    AnalyticZeroFree.Cone.ConvexMeasureNs1284.sum_mem_of_zmod_lem h_eq_hyp_3362 (fun v core_arithmetic_eq_lem_15176 => ConvexMeasureNs1122.box h_step_hyp_50910 ((matrix_linear_exists_lem_288 _).smul _) (hxp v core_arithmetic_eq_lem_15176))
      (fun v => a v * ((r : ℝ≥0) / 2) + b v) s, h_eq_hyp_6180, hT,
    ConvexMeasureFrameNs.matrix_linear_eq_lem_1116 h_eq_hyp_3362 ((matrix_linear_exists_lem_288 _).smul _) (ConvexMeasureFrameNs.convex_measure_prop_lem_1720 N s h_eq_hyp_3362 hxp) _]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
