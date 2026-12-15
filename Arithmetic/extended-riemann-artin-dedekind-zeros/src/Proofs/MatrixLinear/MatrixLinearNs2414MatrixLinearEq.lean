module
public import Proofs.WittSubspace.ConvexMeasureNs188CardAbsSum
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs1650DerivNormEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLtPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmeticEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85
public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureExistsPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureNs2114Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.MatrixLinearNs2208.MatrixLinearNs2414
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

theorem matrix_linear_eq_lem_5734 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {σ : Type} {s : Finset σ} {u v : σ → M.F}
    (h : ∀ i ∈ s, u i = v i) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s v := by
  unfold core_arithmetic_prop_lem_1546
  rw [List.map_congr_left (fun i hi => h i (Finset.mem_toList.1 hi))]

theorem matrix_linear_eq_lem_2304 {K : Type} [Field K] {M M' : ConvexMeasureNs826.{0} K} {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ)
    {σ : Type} (s : Finset σ) (u : σ → M.F) : artin_galois_eq_lem_1890 h (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => artin_galois_eq_lem_1890 h (u i) := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => exact ConvexMeasureNs826.convex_measure_eq_zero_lem_734 _ _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (ConvexMeasureNs826.convex_measure_eq_lem_1150 _ _ _ _).trans (congrArg (artin_galois_eq_lem_1890 h (u i) ⊞₂ ·) ih)

variable {p : ℕ} [Fact p.Prime]

theorem matrix_linear_le_lem_2138 {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : ConvexMeasureCellNs8 Ω) : N.WittSubspacePointsNs4 0 := (N.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 0).2 (by simp)

theorem matrix_linear_prop_lem_274 {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.WittSubspaceNs26 p D c y) (hc : 0 ≤ c)
    (a : ℝ≥0) : N.WittSubspaceNs26 p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_le_lem_2492 (N := N) (p := p) (D := D) (matrix_linear_le_lem_2138 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 ha, FilteredRingGrading.convex_measure_eq_lem_7182 ha, e]
    exact h1

theorem matrix_linear_eq_lem_13312 {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 Ω} {y : Ω.F} (h : ConvexMeasureCellNs4 N p fun _ (_ : Unit) => y) (a : ℝ≥0) :
    ConvexMeasureCellNs4 N p fun _ (_ : Unit) => a • y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => matrix_linear_prop_lem_274 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem matrix_linear_eq_lem_4910 {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 Ω} {σ : Type} (s : Finset σ) {u : σ → Ω.F}
    (h : ∀ i, ConvexMeasureCellNs4 N p fun _ (_ : Unit) => u i) : ConvexMeasureCellNs4 N p fun _ (_ : Unit) => core_arithmetic_prop_lem_1546 s u := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => exact ConvexMeasureCellNs4.convex_measure_le_lem_2492 fun _ _ => matrix_linear_le_lem_2138 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (h i).box ih

theorem matrix_linear_eq_lem_6760 {M M' : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 M} {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) {y : M.F}
    (hy : ConvexMeasureCellNs4 N p fun _ (_ : Unit) => y) : ConvexMeasureCellNs4 (N.map h) p fun _ (_ : Unit) => artin_galois_eq_lem_1890 h y := by
  obtain ⟨c, hc⟩ := hy
  exact ⟨c, hc.mono fun D hD i => (ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_iff_lem_4 h).2 (hD i)⟩

def sumZmodDef_22 {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : IsSubmoduleIffPred42 p m :=
  ∑ l : Fin (r + 1), (((l : ℕ).choose (i : ℕ) : ℕ) : ZMod (p ^ (m + 1))) • (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)

theorem zmod_eq_lem_704 {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : (sumZmodDef_22 (p := p) (m := m) r i) i = 1 := by
  simp [sumZmodDef_22, Finsupp.finset_sum_apply, Finsupp.single_apply, Fin.val_inj]

theorem zmod_eq_lem_64 {m : ℕ} (ι : ℕ ↪ ℕ) (r : ℕ) (i : Fin (r + 1)) :
    (fun ω => sumDef_528 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => IsCardAbsSumLePred2 (p := p) (m := m) ι r β ω) i) =
      polynomial_rings_iff_lem_218 ι (sumZmodDef_22 (p := p) (m := m) r i) := by
  funext ω
  rw [sumZmodDef_22, polynomial_rings_iff_lem_218, MatrixLinearNs2036.sum_mem_lem_1086]
  simp [sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct, IsCardAbsSumLePred2, PlacedTensorLiouville.MatrixLinearNs370.matrix_linear_prop_of_mvpoly_poly_lem_16]

theorem matrix_linear_eq_lem_12990 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (i : Fin (r + 1)) (k : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_830 c U i k - convexMeasureDef_830 c U i (k + 1)) = (c i k - c i (k + 1)) • PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U := by
  funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, convexMeasureDef_830, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have hU : μ ∉ U := fun h => hμ (hUI h)
    simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ, PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432, hU]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.MatrixLinearNs2208.MatrixLinearNs2414

namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.MatrixLinearNs2208
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem matrix_linear_prop_lem_2438 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) :
    ConvexMeasureCellNs4 (IsWittSubspaceEventuallyPred2 hφ (X := X) r) p fun _ (_ : Unit) => zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 1 := by
  classical
  have hcell : ∀ α : Fin (r + 1), ∀ k ∈ Finset.range (m + 1),
      S.G (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_830 c U α k - convexMeasureDef_830 c U α (k + 1))) (m + 1) (k + 1)
          (fun ω => sumDef_528 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => IsCardAbsSumLePred2 ι r β ω) α) =
        artin_galois_eq_lem_1890 hφ ((c α k - c α (k + 1)) • X.ζ (mvpolyPolyDef_42 (MatrixLinearNs2414.sumZmodDef_22 (p := p) (m := m) r α) (k + 1))) := by
    intro α k hk
    have hk' : k + 1 ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
    have hu : IsPrimeIffPred22 (MatrixLinearNs2414.sumZmodDef_22 (p := p) (m := m) r α) := zmod_eq_lem_702 (MatrixLinearNs2414.zmod_eq_lem_704 r α)
    have hfg : (mvpolyPolyDef_42 (MatrixLinearNs2414.sumZmodDef_22 (p := p) (m := m) r α) (k + 1)).FG := Submodule.fg_span_singleton _
    rw [MatrixLinearNs2414.matrix_linear_eq_lem_12990 hUI, MatrixLinearNs2414.zmod_eq_lem_64]
    show _ = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) _
    rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, hX _ (Or.inl hfg), S.matrix_linear_eq_lem_7706 hfg, S.matrix_linear_eq_lem_13140 ok.pf hu hk',
      S.matrix_linear_eq_lem_7334 ok.pf _ hk' (matrix_linear_eq_lem_4522 (ι := ι) hu)]
  have key : zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 1 =
      artin_galois_eq_lem_1890 hφ (core_arithmetic_prop_lem_1546 Finset.univ fun α : Fin (r + 1) => core_arithmetic_prop_lem_1546 (Finset.range (m + 1)) fun k =>
        (c α k - c α (k + 1)) • X.ζ (mvpolyPolyDef_42 (MatrixLinearNs2414.sumZmodDef_22 (p := p) (m := m) r α) (k + 1))) := by
    rw [MatrixLinearNs2414.matrix_linear_eq_lem_2304, zmodZmodDef_46, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
    refine MatrixLinearNs2414.matrix_linear_eq_lem_5734 fun α _ => ?_
    rw [MatrixLinearNs2414.matrix_linear_eq_lem_2304, AnalyticZeroFree.primeZmodDef_20]
    exact MatrixLinearNs2414.matrix_linear_eq_lem_5734 (hcell α)
  rw [key]
  exact MatrixLinearNs2414.matrix_linear_eq_lem_6760 (N := X.core_arithmetic_le_lem_114 (-sumDef_224 r)) hφ
    (MatrixLinearNs2414.matrix_linear_eq_lem_4910 _ fun α => MatrixLinearNs2414.matrix_linear_eq_lem_4910 _ fun k => MatrixLinearNs2414.matrix_linear_eq_lem_13312 (ArtinDedekindLSeries.ConvexMeasureNs188.convex_measure_eq_lem_4570 X _ _ _) _)

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.MatrixLinearNs2208

end
