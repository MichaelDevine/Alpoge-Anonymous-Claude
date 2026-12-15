module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs188Zmod174
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasure1488
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart5
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasure728
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}

def zmodDef_382 (ι : ℕ ↪ ℕ) (r : ℕ) : towerBound → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p 0) ω

def zmodDef_292 (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (ℓ : OnePoint (ZMod p) → Node2)
    (s : OnePoint (AlgClosureLoc6 p)) : W.M.F :=
  IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) s)) ⊞₂
    ((r : ℝ≥0) / 2) • S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → Node2}

omit [W.IsDense] in
theorem zmod_eq_lem_590 : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  simp [linear_recurrence_le_lem]

omit [W.IsDense] in
theorem zmod_eq_lem_232 : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  simp [linear_recurrence_le_lem]

omit [W.IsDense] in
theorem zmod_eq_lem_388 : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl

omit [W.IsDense] in
theorem convex_measure_prop_of_zmod_lem_300 (s : OnePoint (ZMod p)) :
    zmodDef_292 S U lam ι r ℓ (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) = ConvexMeasureNs560.IsConvexMeasureExistsPred2 S U lam ι r (ℓ s) := by
  unfold zmodDef_292
  rw [Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective s]
  rfl

theorem convex_measure_prop_lem_1798 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) : ConvexMeasureNs512 p (zmodDef_292 S U lam ι r ℓ) := by
  classical
  have hb := ConvexMeasureNs560.convex_measure_prop_lem_216 (r := r) hW hUo hUI
  refine ⟨fun s s' h => ?_, fun s => ?_⟩
  · rw [convex_measure_prop_of_zmod_lem_300, convex_measure_prop_of_zmod_lem_300]
    exact ConvexMeasureNs560.convex_measure_prop_lem_1558 S hW hUo hUI h_step_hyp_7150 (by rw [hℓ, hℓ]; exact h)
  · have hN : ({((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), OnePoint.infty} :
          Finset (OnePoint (AlgClosureLoc6 p))) =
        ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
          Finset (OnePoint (ZMod p))).map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) := by
      simp [Finset.map_insert, zmod_eq_lem_590, zmod_eq_lem_232, zmod_eq_lem_388]
    rw [hN, convex_measure_prop_of_zmod_lem_300]
    rw [convex_measure_eq_zero_lem_892 (p := p) (z := zmodDef_292 S U lam ι r ℓ)
      (z' := fun w => ConvexMeasureNs560.IsConvexMeasureExistsPred2 S U lam ι r (ℓ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) w)))
      (h := fun w hw => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hw
        rw [convex_measure_prop_of_zmod_lem_300, Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective v])]
    have h_eq_hyp_3362 := (S.matrix_linear_prop_lem_890 (ι := ι) h_step_hyp_7150 0 (r + 1)).1.symm
    have e := sum_mem_lem_820 (p := p)
      (N := ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p))
      (z := fun w => IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (ConvexMeasureNs560.val_iff_lem_8 ι r) (ℓ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) w)))
      (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) h_eq_hyp_3362 (fun w _ => ConvexMeasureNs560.convex_measure_prop_lem_776 S hW hUo hUI h_step_hyp_7150 _)
      (fun _ => (r : ℝ≥0) / 2)
    refine e.trans ?_
    have matrix_linear_le_lem_662 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
    have h0 : ((0 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h1 : ((1 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h2 := convex_measure_prop_of_zmod_lem_46 S hW le_rfl (ConvexMeasureNs560.convex_measure_eq_lem_6850 (ι := ι)) hUo hUI h_step_hyp_7150 hb ConvexMeasureNs560.convex_measure_eq_lem_5950
      ConvexMeasureNs560.convex_measure_eq_lem_5482 ConvexMeasureNs560.convex_measure_eq_zero_lem_1066 matrix_linear_le_lem_662 h0 h1 ℓ hℓ s
    have core_arithmetic_prop_lem_1342 : zmodDef_174 S U (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (ConvexMeasureNs560.val_iff_lem_8 ι r) ((0 : ZMod p) : OnePoint (ZMod p))
        ((1 : ZMod p) : OnePoint (ZMod p)) ℓ = fun v => IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (ConvexMeasureNs560.val_iff_lem_8 ι r) (ℓ v) := by
      funext v; unfold zmodDef_174; split_ifs <;> rfl
    rw [core_arithmetic_prop_lem_1342] at h2
    have hc : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp
    show zmodDef_6 p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
      (fun v => IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (ConvexMeasureNs560.val_iff_lem_8 ι r) (ℓ v)) s ⊞₂ _ = _
    rw [h2, Finset.card_singleton, Nat.cast_one, one_smul]
    simp only [Finset.sum_const, Finset.card_map, hc, nsmul_eq_mul, Nat.cast_ofNat]
    exact ConvexMeasureNs560.convex_measure_mem_lem_274 S hW hUo hUI h_step_hyp_7150 _

theorem convex_measure_prop_of_zmod_lem_152 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_292 S U lam ι r ℓ (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)) ^ 2 = (∑ i, rho r i ^ 2) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  rw [convex_measure_prop_of_zmod_lem_300]
  exact ConvexMeasureNs560.sum_eq_lem_268 S hW hUo hUI h_step_hyp_7150 _

theorem convex_measure_prop_of_zmod_lem_142 (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {y : W.M.F}
    (hk : ∀ u v : OnePoint (ZMod p), u ≠ v →
      FilteredRingGrading.WittSubspacePointsNs4 (ConvexMeasureNs560.IsConvexMeasureExistsPred2 S U lam ι r (ℓ u)) (ConvexMeasureNs560.IsConvexMeasureExistsPred2 S U lam ι r (ℓ v)) y) :
    IsConvexMeasureEqPred28 (zmodDef_292 S U lam ι r ℓ) y := by
  unfold IsConvexMeasureEqPred28
  rw [← zmod_eq_lem_590, ← zmod_eq_lem_232, ← zmod_eq_lem_388, convex_measure_prop_of_zmod_lem_300, convex_measure_prop_of_zmod_lem_300, convex_measure_prop_of_zmod_lem_300]
  exact ⟨hk _ _ (by simp), hk _ _ (by simp), hk _ _ (by simp)⟩

theorem convex_measure_prop_lem_666 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0)
    (v : Node2) : IsConvexMeasureEqPred28 (zmodDef_292 S U lam ι r ℓ) (IsAbsZmodPropPred8 S 1 a (zmodDef_382 ι r) v) :=
  convex_measure_prop_of_zmod_lem_142 S hℓ fun u w h =>
    ConvexMeasureNs560.convex_measure_prop_lem_728 S hW hUo hUI h_step_hyp_7150 (by rw [hℓ, hℓ]; exact h) ha haU v

theorem convex_measure_prop_lem_54 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {y : W.M.F} (hy : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).MatrixLinearNs2764 W y) :
    IsConvexMeasureEqPred28 (zmodDef_292 S U lam ι r ℓ) y :=
  convex_measure_prop_of_zmod_lem_142 S hℓ fun u w h =>
    ConvexMeasureNs560.convex_measure_prop_of_zmod_lem_20 S hW hUo hUI h_step_hyp_7150 (by rw [hℓ, hℓ]; exact h) hy

end ArtinDedekindLSeries.ConvexMeasureNs188
