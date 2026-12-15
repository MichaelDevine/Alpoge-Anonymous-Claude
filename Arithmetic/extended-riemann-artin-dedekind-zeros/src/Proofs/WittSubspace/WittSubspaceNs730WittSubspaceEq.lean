module
public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure836
public import Proofs.MatrixLinear.MatrixLinearNs1158MatrixAbsZmod
public import Proofs.MatrixLinear.MatrixLinearNs1956MatrixZmodLe
import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2
import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegralZmod

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.WittSubspaceNs730
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem witt_subspace_eq_lem_2792 : MatrixLinearNs1134 fun ω (α : Fin (r + 1)) => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
  have h := matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) ω) =
      fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [IsCardAbsSumLePred2]
    rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  rwa [e] at h

omit [NeZero p] in
private theorem witt_subspace_eventually_lem_16 {P : OnePoint (AlgClosureLoc6 p) → Prop}
    (h : ∀ s : (AlgClosureLoc6 p)ˣ, (s : AlgClosureLoc6 p) ≠ 1 → P ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))} :
    Set (OnePoint (AlgClosureLoc6 p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

private theorem witt_subspace_lt_lem_84 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) =
      convexMeasureDef_830 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [convexMeasureDef_830, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem witt_subspace_lt_lem_8 (k : Fin (r + 1) → ℕ) (n : ℕ) :
    IsConvexMeasureEqZeroPred4 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem witt_subspace_eq_lem_2090 (n : ℕ) (U : Set ℝ) :
    IsConvexMeasureLePred114 p (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

private theorem witt_subspace_eq_lem_1004 {n : ℕ} {a b b' : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hb : IsConvexMeasureEqPred56 n b)
    (hb' : IsConvexMeasureEqPred56 n b') : primeSumPrimeDef p n (b + b') a = primeSumPrimeDef p n b a + primeSumPrimeDef p n b' a := by
  unfold primeSumPrimeDef
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => AnalyticZeroFree.convex_measure_eq_lem_3774 (hb i) (hb' i) (ha i)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_36 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c)
    {η : CurveReduction p W.M} (hη : WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ c η) :
    ∀ y, IsConvexMeasureEqZeroPred4 (m + 1) y → IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U) →
      primeSumPrimeDef p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) ≤
        ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0) η := by
  classical
  intro y hy hgy
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω (α : Fin (r + 1)) => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := witt_subspace_eq_lem_2792 ι
  have h_step_hyp_16730 : MeasurableSet U := hU.measurableSet
  have hk : IsConvexMeasureEqZeroPred4 (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := witt_subspace_lt_lem_8 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have h_mem_hyp_4128 : (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) = convexMeasureDef_830 (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U := witt_subspace_lt_lem_84 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hy2 : IsConvexMeasureEqZeroPred4 (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := by
    refine ⟨fun i => (hy.1 i).add (hk.1 i), fun i j hj => ?_⟩
    simp [hy.2 i j hj, not_lt.2 hj]
  have hsum : convexMeasureDef_830 (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U = (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) := by
    rw [h_mem_hyp_4128]
    funext i j μ
    simp only [convexMeasureDef_830, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [add_mul]
  have h_step_hyp_5276 : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 y U) := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hy h_step_hyp_16730 hUI
  have h_mem_hyp_1064 : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 c U) := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hc h_step_hyp_16730 hUI
  have hTi : IsConvexMeasureEqPred56 (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) := by
    rw [h_mem_hyp_4128]
    exact ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hk h_step_hyp_16730 hUI
  have hTs : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) := by
    rw [← hsum]
    exact ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hy2 h_step_hyp_16730 hUI
  have h_step_hyp_3338 : IsConvexMeasureLePred114 p (convexMeasureDef_830 (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U) := by
    intro i j μ hμ
    have hg := hgy i j μ hμ
    simp only [convexMeasureDef_830, Pi.smul_apply, smul_eq_mul] at hg ⊢
    split_ifs with hj
    · rw [← NNReal.coe_le_coe] at hg ⊢
      push_cast [Fin.coe_castSucc, Fin.val_succ] at hg ⊢
      nlinarith [hg]
    · simp [hy.2 _ j (not_lt.1 hj)]
  have h_eq_hyp_6850 : IsConvexMeasureLePred114 p (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) := by
    rw [← hsum]
    exact h_step_hyp_3338
  have h_step_hyp_6938 : zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 =
      zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 ⊞₂ zmodZmodDef_46 S (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 :=
    convex_measure_eq_lem_5826 S h_step_hyp_5276 hTi IsConvexMeasureExistsPred82 (some 0)
  have h_tot_deg_le_hyp_42 := (witt_subspace_prop_lem_154 S ι hφ (r := r) hU hUI ok hX).1
  have h_witt_le_hyp := MatrixLinearNs1158.matrix_linear_prop_lem_2566 S ι hφ hU hUI ok hX hy
  have h_mem_hyp_2608 : (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up ⊞₂ zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 =
      zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 := by
    have hcan := (IsWittSubspaceEventuallyPred2 hφ (X := X) r).matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_4070 h_witt_le_hyp.symm
    rw [h_step_hyp_6938, ← h_tot_deg_le_hyp_42, convex_measure_eq_lem_5090]
    exact hcan
  have h_step_hyp_20544 : ∀ s : (AlgClosureLoc6 p)ˣ, (s : AlgClosureLoc6 p) ≠ 1 →
      tensorLiouvilleDef_126 (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0) (η.convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) =
        primeSumPrimeDef p (m + 1) (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) (convexMeasureDef_830 c U) := by
    intro s hs
    rw [hη.fib s hs, ← hsum]
    exact MatrixLinearNs252.matrix_linear_eq_lem_12214 S hU hUI ok hξ hc hy2 h_step_hyp_3338 IsConvexMeasureExistsPred82
      (s.isUnit.map (WittVector.teichmuller p)) 0
  have hlim := ConvexMeasureNs1422.tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0)) η
  simp only [ConvexMeasureNs1422.convex_measure_eq_lem_5472] at hlim
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in Filter.cofinite,
      tensorLiouvilleDef_126 (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0) (η.convex_measure_eq_lem_120 t) = primeSumPrimeDef p (m + 1) (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) (convexMeasureDef_830 c U) :=
    witt_subspace_eventually_lem_16 h_step_hyp_20544
  have h_eq_hyp_7716 : tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0)) η = primeSumPrimeDef p (m + 1) (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) (convexMeasureDef_830 c U) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s h => h.symm))
  have hdn : tensorLiouvilleDef_126 (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2 (wittSubspaceDef_294 (U := U) (m := m) S ι c) = primeSumPrimeDef p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (convexMeasureDef_830 c U) := by
    rw [h_tot_deg_le_hyp_42, wittSubspaceDef_294, ← convex_measure_eq_lem_2354 S hTi (witt_subspace_eq_lem_2090 (m + 1) U) IsConvexMeasureExistsPred82 1]
    exact convex_measure_eq_lem_1360 S hTi h_mem_hyp_1064 IsConvexMeasureExistsPred82 (some 1)
  have h_step_hyp_16518 := witt_subspace_eq_lem_1004 (p := p) h_mem_hyp_1064 h_step_hyp_5276 hTi
  have prod_prop_lem := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 η ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up
    (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U + (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0)
  rw [h_mem_hyp_2608, hη.combinatorics_graph_prop_of_mvpoly_poly_lem_36, h_eq_hyp_7716, hdn, h_step_hyp_16518] at prod_prop_lem
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.WittSubspaceNs730
