module
public import Proofs.WittSubspace.ConvexMeasureNs188CardAbsSum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1158
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

section CoreArithmeticNs2976

variable {p : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

private theorem matrix_abs_zmod_eq_lem {R : Type*} [CommRing R] (r : ℕ) : matrixDef_820 r (0 : R) = 1 := by
  ext i l
  simp only [matrixDef_820, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp
  · rcases lt_or_gt_of_ne (fun e : (l : ℕ) = i => h (Fin.ext e.symm)) with hl | hl
    · simp [Nat.choose_eq_zero_of_lt hl]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]

private theorem combinatorics_graph_eq_lem_4196 {n r : ℕ} (x : Fin (r + 1) → ZMod (p ^ n)) :
    sumDef_528 ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [sumDef_528, matrix_abs_zmod_eq_lem]

private theorem matrix_linear_ne_lem_44 (r : ℕ) (l : Fin (r + 1)) : sumDef_224 r (l : ℕ) = l := by
  unfold sumDef_224
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem matrix_linear_mem_lem_1240 (r m : ℕ) (α : Fin (r + 1)) :
    (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ∈ suppAbsDef p m (-sumDef_224 r) (-(α : ℤ)) := by
  unfold suppAbsDef
  simp only [convexMeasureDef_40]
  refine Finsupp.single_mem_supported _ _ ?_
  show (-sumDef_224 r) (α : ℕ) = -(α : ℤ)
  rw [Finsupp.neg_apply, matrix_linear_ne_lem_44]

private theorem matrix_linear_prop_lem_1236 (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    WittSubspaceNs908 (-sumDef_224 r) (mvpolyPolyDef_42 (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => mvpolyPolyDef_42 (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) i ⊓ suppAbsDef p m _ d)
    (-(α : ℤ)))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (matrix_linear_mem_lem_1240 r m α)))

private theorem matrix_linear_eq_lem_12532 (m : ℕ) (a : ℕ) : IsPrimeIffPred22 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p m) := by
  rw [matrix_linear_iff_lem_298]
  intro h
  have h1 := congrArg (fun b => b a) h
  simp [zmodZmodDef_66, convexMeasureDef_40, zmodZmodDef_58] at h1

private theorem matrix_linear_prop_lem_1312 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : ConvexMeasureCellNs8 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.WittSubspacePointsNs4 (u α)) : N.WittSubspacePointsNs4 (core_arithmetic_prop_lem_1546 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.WittSubspacePointsNs4 (u α)) → N.WittSubspacePointsNs4 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 0
    | cons a l ih =>
      intro hl
      exact N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem matrix_linear_eq_lem_13416 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (u i) := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => simp [ConvexMeasureNs826.convex_measure_eq_zero_lem_734]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ConvexMeasureNs826.convex_measure_eq_lem_1150, ih]

private theorem matrix_linear_eq_lem_9838 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_830 c U α j - convexMeasureDef_830 c U α (j + 1)) = (c α j - c α (j + 1)) • artinGaloisDef_1432 U := by
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, convexMeasureDef_830, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432, hμ]

end CoreArithmeticNs2976

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

theorem matrix_linear_prop_lem_2566 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsConvexMeasureEqZeroPred4 (m + 1) y) :
    FilteredRingGrading.WittSubspacePointsNs4 (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2
      (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0) := by
  classical
  have hγ : CombinatoricsGraphNs812 p (artinGaloisDef_1432 U) := convex_measure_eq_of_measurable_lem_10 hU.measurableSet hUI
  have h_witt_le_hyp : (X.core_arithmetic_le_lem_114 (-sumDef_224 r)).WittSubspacePointsNs4 (core_arithmetic_prop_lem_1546 Finset.univ fun α : Fin (r + 1) =>
      core_arithmetic_prop_lem_1546 (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) (j + 1))) :=
    matrix_linear_prop_lem_1312 _ _ _ fun α _ => matrix_linear_prop_lem_1312 _ _ _ fun j _ =>
      (X.core_arithmetic_le_lem_114 _).matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 (X.sum_mem_lem_1840 (.inl (submodule_eq_lem_286 _ _)) (matrix_linear_prop_lem_1236 r m α (j + 1))) _
  have h_step_hyp_6472 : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (core_arithmetic_prop_lem_1546 Finset.univ fun α : Fin (r + 1) =>
      core_arithmetic_prop_lem_1546 (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) (j + 1))) =
      zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0 := by
    rw [matrix_linear_eq_lem_13416]
    unfold zmodZmodDef_46 AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
    congr 1
    funext α
    rw [matrix_linear_eq_lem_13416]
    unfold AnalyticZeroFree.primeZmodDef_20 core_arithmetic_prop_lem_1546
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (mvpolyPolyDef_42 (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : IsPrimeIffPred22 (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) := matrix_linear_eq_lem_12532 m _
    have hE : (fun ω => sumDef_528 ((0 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => IsCardAbsSumLePred2 ι r l ω) α) =
        polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) := by
      funext ω
      rw [combinatorics_graph_eq_lem_4196]
      rfl
    rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, hX (mvpolyPolyDef_42 (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) (j + 1)) (Or.inl hN), S.matrix_linear_eq_lem_7706 hN, S.matrix_linear_eq_lem_13140 hγ hu hj',
      matrix_linear_eq_lem_9838 hUI, ← S.matrix_linear_eq_lem_7334 hγ _ hj' (matrix_linear_eq_lem_4522 (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm
  rw [← h_step_hyp_6472]
  exact (MatrixLinearNs370.convex_measure_prop_lem_716 φ (hφ Unit)).2 h_witt_le_hyp

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1158
