module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConvexMeasureNs1192MatrixPrimeAbs
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLtPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650DerivNormEqPart2
public import Proofs.CoreArithmetic.MatrixLinearNs1650AbsEq1126Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650AbsPart2

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1536
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p m : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_1652 (v : IsSubmoduleIffPred42 p m) : PlacedTensorLiouville.MatrixLinearNs1650.mvpolyPolyDef_42 v (m + 1) = coreArithmeticDef_62 v := by
  unfold PlacedTensorLiouville.MatrixLinearNs1650.mvpolyPolyDef_42
  simp

omit [Fact p.Prime] in
theorem submodule_le_lem_56 (v : IsSubmoduleIffPred42 p m) : PlacedTensorLiouville.MatrixLinearNs1650.mvpolyPolyDef_42 v 0 = ⊥ := by
  unfold PlacedTensorLiouville.MatrixLinearNs1650.mvpolyPolyDef_42
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

omit [Fact p.Prime] in
theorem matrix_linear_lt_lem_90 (l : ℕ) : MatrixLinearNs30 (1 : MatrixLinearNs806 p m) (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold prod_eq_lem_8
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [MatrixLinearNs580.matrix_linear_ne_zero_lem_858, matrix_linear_eq_lem_1652]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, MatrixLinearNs580.matrix_linear_ne_zero_lem_858, matrix_linear_eq_lem_1652]
    · simp [h, submodule_le_lem_56]

theorem matrix_abs_ne_zero_lem {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : sumDef_528 (0 : R) Z = Z := by
  funext i
  simp only [sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem convex_measure_eq_zero_lem_1076 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (z : X) : tensorLiouvilleDef_126 z (0 : X) = 0 := by
  simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem]

theorem matrix_linear_eq_of_sum_lem {r : ℕ} (b : Fin (r + 1) → ℕ) (l : ℕ) :
    (∑ i : Fin (r + 1), Finsupp.single (i : ℕ) (b i : ℤ)) l =
      ∑ i : Fin (r + 1), if (i : ℕ) = l then (b i : ℤ) else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem convex_measure_eq_lem_2378 {R : Type} [CommRing R] {M N : ConvexMeasureNs826.{0} R} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (h : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) {σ : Type} (s : Finset σ)
    (u : σ → M.F) : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun l => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (u l) := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => simp [ConvexMeasureNs826.convex_measure_eq_zero_lem_734]
  | cons l L ih => simp [ConvexMeasureNs826.convex_measure_eq_lem_1150, ih]

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1536

namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

theorem sum_eq_lem_462 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (b : Fin (r + 1) → ℕ) :
    zmodZmodDef_46 S (m + 1) (fun i => b i • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (fun ω α => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) 0 =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ))).up := by
  classical
  have hpf : CombinatoricsGraphNs812 p (artinGaloisDef_1432 U) := ok.pf
  have h_step_hyp_13302 := S.abs_eq_lem_1126 ok (ι := ι) (1 : MatrixLinearNs806 p m)
  have hmem : ∀ (c : ℝ≥0) (l : ℕ), c • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) ∈
      {y | Cone (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι '' {N | MatrixLinearNs30 (1 : MatrixLinearNs806 p m) N}) y} := fun c l =>
    Cone.smul c (Cone.gen ⟨_, MatrixLinearNs1536.matrix_linear_lt_lem_90 l, rfl⟩)
  have h_step_hyp_9594 : ∀ α : Fin (r + 1), AnalyticZeroFree.primeZmodDef_20 S (m + 1) (b α • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))
      (fun ω => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) = ((b α : ℕ) : ℝ≥0) • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m)) := by
    intro α
    have hE : MatrixLinearNs1134 (fun ω => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) := matrix_linear_eq_lem_8334
    have htop : S.G (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((b α • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) m -
        (b α • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (m + 1))) (m + 1) (m + 1) (fun ω => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) =
        ((b α : ℕ) : ℝ≥0) • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m)) := by
      have e1 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((b α • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) m -
          (b α • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (m + 1)) = ((b α : ℕ) : ℝ≥0) • artinGaloisDef_1432 U := by
        funext μ
        by_cases hμ : μ ∈ U
        · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Set.indicator_of_mem (hUI hμ), nsmul_eq_mul]
        · have h0 : artinGaloisDef_1432 U μ = 0 := Set.indicator_of_notMem hμ _
          simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Set.indicator_apply, h0]
      rw [e1, S.matrix_linear_eq_lem_7334 hpf _ le_rfl hE, ← S.matrix_linear_eq_lem_13140 hpf matrix_linear_eq_lem_12532 le_rfl, MatrixLinearNs1536.matrix_linear_eq_lem_1652,
        S.matrix_linear_eq_lem_7706 (Submodule.fg_span_singleton _)]
    unfold AnalyticZeroFree.primeZmodDef_20
    rw [h_step_hyp_13302.convex_measure_eq_lem_1656 (a := m) (Finset.self_mem_range_succ m) (by rw [htop]; exact hmem _ _)
      (fun j hj hjm => ?_)]
    · exact htop
    · have hj' : j < m := by
        have := Finset.mem_range.1 hj
        omega
      have e0 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((b α • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) j -
          (b α • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (j + 1)) = (0 : ℝ≥0) • artinGaloisDef_1432 U := by
        funext μ
        simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hj', hj'.le, show j + 1 < m + 1 by omega]
      rw [e0, S.matrix_linear_eq_lem_7334 hpf _ (by omega) hE, CoreArithmeticNs3666.zero_smul']
  have hL : zmodZmodDef_46 S (m + 1) (fun i => b i • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))
      (fun ω α => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) 0 =
      core_arithmetic_prop_lem_1546 Finset.univ fun α : Fin (r + 1) => ((b α : ℕ) : ℝ≥0) • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m)) := by
    unfold zmodZmodDef_46 AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
    simp only [Int.cast_zero, MatrixLinearNs1536.matrix_abs_ne_zero_lem]
    exact congrArg _ (funext h_step_hyp_9594)
  set k : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ) with h_step_hyp_5224
  have hk : ∀ l, 0 ≤ k l := by
    intro l
    rw [h_step_hyp_5224, MatrixLinearNs1536.matrix_linear_eq_of_sum_lem]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hR : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 k).up =
      core_arithmetic_prop_lem_1546 k.support fun l => ((k l).toNat : ℝ≥0) • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := by
    rw [supp_eq_lem_8 X hk, MatrixLinearNs1536.convex_measure_eq_lem_2378]
    refine convex_measure_eq_lem_5068 fun l _ => ?_
    rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, hX _ (Or.inl (Submodule.fg_span_singleton _))]
  rw [hL, hR]
  refine h_step_hyp_13302.ext (h_step_hyp_13302.core_arithmetic_mem_lem_430 fun α _ => hmem _ _) (h_step_hyp_13302.core_arithmetic_mem_lem_430 fun l _ => hmem _ _) fun z hz => ?_
  rw [h_step_hyp_13302.abs_sum_le_lem_160 hz fun α _ => hmem _ _, h_step_hyp_13302.abs_sum_le_lem_160 hz fun l _ => hmem _ _]
  have hkv : ∀ l, k l = if h : l < r + 1 then (b ⟨l, h⟩ : ℤ) else 0 := by
    intro l
    rw [h_step_hyp_5224, MatrixLinearNs1536.matrix_linear_eq_of_sum_lem]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨l, h⟩]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro e
        exact hi (Fin.ext e)
      · simp
    · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have hsub : k.support ⊆ Finset.range (r + 1) := by
    intro l hl
    rw [Finsupp.mem_support_iff, hkv] at hl
    rw [Finset.mem_range]
    by_contra h
    exact hl (dif_neg h)
  rw [Finset.sum_subset hsub ?_, Finset.sum_range]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [hkv, dif_pos α.isLt]
    simp
  · intro l _ hl
    rw [Finsupp.notMem_support_iff.1 hl]
    simp [CoreArithmeticNs3666.zero_smul', MatrixLinearNs1536.convex_measure_eq_zero_lem_1076]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
