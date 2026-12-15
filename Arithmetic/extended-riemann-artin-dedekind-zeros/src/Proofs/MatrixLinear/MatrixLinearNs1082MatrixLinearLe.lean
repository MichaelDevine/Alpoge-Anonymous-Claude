module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConvexMeasureNs1192MatrixPrimeAbs

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192.MatrixLinearNs1082
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

section h_step_hyp_31940

variable {p : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

private theorem matrix_linear_le_lem_312 (N : ConvexMeasureCellNs8 Ω) : N.WittSubspacePointsNs4 0 := (N.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 0).2 (by simp)

private theorem matrix_linear_prop_lem_708 {N : ConvexMeasureCellNs8 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.WittSubspaceNs26 p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.WittSubspaceNs26 p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_le_lem_2492 (N := N) (p := p) (D := D) (matrix_linear_le_lem_312 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 ha, FilteredRingGrading.convex_measure_eq_lem_7182 ha, e]
    exact h1

private theorem matrix_linear_eq_lem_3878 {N : ConvexMeasureCellNs8 Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : ConvexMeasureCellNs4 N p y) (a : ℝ≥0) :
    ConvexMeasureCellNs4 N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => matrix_linear_prop_lem_708 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

private theorem matrix_linear_eq_lem_9476 {N : ConvexMeasureCellNs8 Ω} {σ : Type} (s : Finset σ) (u : σ → Ω.F)
    (hu : ∀ i, ConvexMeasureCellNs4 N p fun _ (_ : Unit) => u i) : ConvexMeasureCellNs4 N p fun _ (_ : Unit) => core_arithmetic_prop_lem_1546 s u := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => exact ConvexMeasureCellNs4.convex_measure_le_lem_2492 fun _ _ => matrix_linear_le_lem_312 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hu i).box ih

private theorem matrix_linear_eq_lem_5082 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (u i) := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => simp [ConvexMeasureNs826.convex_measure_eq_zero_lem_734]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ConvexMeasureNs826.convex_measure_eq_lem_1150, ih]

private theorem sum_mem_of_zmod_lem_46 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : towerBound) :
    MatrixLinearNs370.sum_eq_lem_32 q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * MatrixLinearNs370.sum_eq_lem_32 q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MatrixLinearNs370.sum_eq_lem_32]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, MatrixLinearNs370.zmod_eq_lem_1160, MatrixLinearNs370.norm_eq_lem_112]
    simp only [ih]

private def sumZmodDef_4 (p r m : ℕ) (α : Fin (r + 1)) : IsSubmoduleIffPred42 p m :=
  ∑ l : Fin (r + 1), matrixDef_820 r (1 : ZMod (p ^ (m + 1))) α l • (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m)

private theorem matrix_linear_ne_lem_36 (r m : ℕ) (α : Fin (r + 1)) : sumZmodDef_4 p r m α (α : ℕ) = 1 := by
  unfold sumZmodDef_4
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [matrixDef_820, convexMeasureDef_40]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [convexMeasureDef_40, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem matrix_linear_eq_lem_1726 (r m : ℕ) (α : Fin (r + 1)) : IsPrimeIffPred22 (sumZmodDef_4 p r m α) := by
  rw [matrix_linear_iff_lem_298]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [zmodZmodDef_66, Finsupp.mapRange_apply, matrix_linear_ne_lem_36, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [zmodZmodDef_58] at h1

private theorem zmod_eq_lem_338 (ι : ℕ ↪ ℕ) (r m : ℕ) (α : Fin (r + 1)) :
    (fun ω => sumDef_528 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m) ω) α) =
      polynomial_rings_iff_lem_218 ι (sumZmodDef_4 p r m α) := by
  funext ω
  simp only [polynomial_rings_iff_lem_218, sumZmodDef_4, sum_mem_of_zmod_lem_46, sumDef_528, Matrix.mulVec, dotProduct, Int.cast_one]

private theorem matrix_linear_eq_lem_11830 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_830 c U α j - convexMeasureDef_830 c U α (j + 1)) = (c α j - c α (j + 1)) • artinGaloisDef_1432 U := by
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, convexMeasureDef_830, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432, hμ]


private theorem matrix_linear_prop_lem_728 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : ConvexMeasureCellNs8 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.WittSubspacePointsNs4 (u α)) : N.WittSubspacePointsNs4 (core_arithmetic_prop_lem_1546 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.WittSubspacePointsNs4 (u α)) → N.WittSubspacePointsNs4 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 0
    | cons a l ih =>
      intro hl
      exact N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private def sumDef_568 (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem matrix_linear_ne_lem_60 (r : ℕ) (l : Fin (r + 1)) : sumDef_568 r (l : ℕ) = r := by
  unfold sumDef_568
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem submodule_supp_mem_lem_2 (r m : ℕ) (α : Fin (r + 1)) : sumZmodDef_4 p r m α ∈ suppAbsDef p m (sumDef_568 r) (r : ℤ) := by
  unfold sumZmodDef_4 suppAbsDef
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (matrix_linear_ne_lem_60 r l)

private theorem matrix_linear_prop_lem_2468 (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    WittSubspaceNs908 (sumDef_568 r) (mvpolyPolyDef_42 (sumZmodDef_4 p r m α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => mvpolyPolyDef_42 (sumZmodDef_4 p r m α) i ⊓ suppAbsDef p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (submodule_supp_mem_lem_2 r m α)))

end h_step_hyp_31940

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

theorem sum_eq_lem_2108 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) :
    ∃ y : Ω.F, (X.core_arithmetic_le_lem_114 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).WittSubspacePointsNs4 y ∧
      artin_galois_eq_lem_1890 hφ y = zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) 1 := by
  classical
  have hγ : CombinatoricsGraphNs812 p (artinGaloisDef_1432 U) := convex_measure_eq_of_measurable_lem_10 hU.measurableSet hUI
  refine ⟨core_arithmetic_prop_lem_1546 Finset.univ fun α : Fin (r + 1) => core_arithmetic_prop_lem_1546 (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (mvpolyPolyDef_42 (sumZmodDef_4 p r m α) (j + 1)), ?_, ?_⟩
  · exact matrix_linear_prop_lem_728 _ _ _ fun α _ => matrix_linear_prop_lem_728 _ _ _ fun j _ =>
      (X.core_arithmetic_le_lem_114 _).matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 (X.sum_mem_lem_1840 (.inl (submodule_eq_lem_286 _ _)) (matrix_linear_prop_lem_2468 r m α (j + 1))) _
  · show ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) _ = _
    rw [matrix_linear_eq_lem_5082]
    unfold zmodZmodDef_46 AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
    congr 1
    funext α
    rw [matrix_linear_eq_lem_5082]
    unfold AnalyticZeroFree.primeZmodDef_20 core_arithmetic_prop_lem_1546
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (mvpolyPolyDef_42 (sumZmodDef_4 p r m α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : IsPrimeIffPred22 (sumZmodDef_4 p r m α) := matrix_linear_eq_lem_1726 r m α
    have hE := zmod_eq_lem_338 (p := p) ι r m α
    rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, hX (mvpolyPolyDef_42 (sumZmodDef_4 p r m α) (j + 1)) (Or.inl hN), S.matrix_linear_eq_lem_7706 hN, S.matrix_linear_eq_lem_13140 hγ hu hj',
      matrix_linear_eq_lem_11830 hUI, ← S.matrix_linear_eq_lem_7334 hγ _ hj' (matrix_linear_eq_lem_4522 (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192.MatrixLinearNs1082
