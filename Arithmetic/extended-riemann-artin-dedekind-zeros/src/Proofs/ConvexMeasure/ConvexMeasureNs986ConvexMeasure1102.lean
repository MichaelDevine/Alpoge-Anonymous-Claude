module

public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
public import Proofs.MatrixLinear.MatrixLinearNs1536MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1468ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs1158MatrixAbsZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure836
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466.ConvexMeasureNs1034.ConvexMeasureNs986
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904

namespace ConvexMeasureNs1484

section ConvexMeasureNs1754

variable {p : ℕ} [Fact p.Prime]

private theorem convex_measure_prop_lem_1102 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : ConvexMeasureCellNs8 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.WittSubspacePointsNs4 (u α)) : N.WittSubspacePointsNs4 (core_arithmetic_prop_lem_1546 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.WittSubspacePointsNs4 (u α)) → N.WittSubspacePointsNs4 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 0
    | cons a l ih =>
      intro hl
      exact N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem convex_measure_eq_lem_7130 {Ω M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)
    {σ : Type} (s : Finset σ) (u : σ → Ω.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (u i) := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => simp [ConvexMeasureNs826.convex_measure_eq_zero_lem_734]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ConvexMeasureNs826.convex_measure_eq_lem_1150, ih]

private theorem sum_mem_of_zmod_lem_38 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : towerBound) :
    MatrixLinearNs370.sum_eq_lem_32 q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * MatrixLinearNs370.sum_eq_lem_32 q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MatrixLinearNs370.sum_eq_lem_32]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, MatrixLinearNs370.zmod_eq_lem_1160, MatrixLinearNs370.norm_eq_lem_112]
    simp only [ih]

private def sumZmodZmodDef_10 (p r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) : IsSubmoduleIffPred42 p m :=
  ∑ l : Fin (r + 1), matrixDef_820 r s α l • (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m)

private theorem convex_measure_eq_of_zmod_lem_420 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    sumZmodZmodDef_10 p r m s α (α : ℕ) = 1 := by
  unfold sumZmodZmodDef_10
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [matrixDef_820, convexMeasureDef_40]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [convexMeasureDef_40, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem convex_measure_prop_of_zmod_lem_62 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    IsPrimeIffPred22 (sumZmodZmodDef_10 p r m s α) := by
  rw [matrix_linear_iff_lem_298]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [zmodZmodDef_66, Finsupp.mapRange_apply, convex_measure_eq_of_zmod_lem_420, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [zmodZmodDef_58] at h1

private theorem zmod_eq_lem_202 (ι : ℕ ↪ ℕ) (r m : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => sumDef_528 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m) ω) α) =
      polynomial_rings_iff_lem_218 ι (sumZmodZmodDef_10 p r m (v : ZMod (p ^ (m + 1))) α) := by
  funext ω
  simp only [polynomial_rings_iff_lem_218, sumZmodZmodDef_10, sum_mem_of_zmod_lem_38, sumDef_528, Matrix.mulVec, dotProduct]

private theorem convex_measure_eq_lem_7122 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_830 c U α j - convexMeasureDef_830 c U α (j + 1)) = (c α j - c α (j + 1)) • artinGaloisDef_1432 U := by
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, convexMeasureDef_830, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432, hμ]

private def sumDef_128 (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem convex_measure_ne_lem_32 (r : ℕ) (l : Fin (r + 1)) : sumDef_128 r (l : ℕ) = r := by
  unfold sumDef_128
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem convex_measure_mem_of_zmod_lem_22 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    sumZmodZmodDef_10 p r m s α ∈ suppAbsDef p m (sumDef_128 r) (r : ℤ) := by
  unfold sumZmodZmodDef_10 suppAbsDef
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (convex_measure_ne_lem_32 r l)

private theorem convex_measure_prop_of_zmod_lem_262 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) (i : ℕ) :
    WittSubspaceNs908 (sumDef_128 r) (mvpolyPolyDef_42 (sumZmodZmodDef_10 p r m s α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => mvpolyPolyDef_42 (sumZmodZmodDef_10 p r m s α) i ⊓ suppAbsDef p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (convex_measure_mem_of_zmod_lem_22 r m s α)))

theorem matrix_ne_lem_16 {R : Type*} [CommRing R] (r : ℕ) : matrixDef_820 r (0 : R) = 1 := by
  ext i l
  simp only [matrixDef_820, Matrix.one_apply]
  by_cases h : i = l
  · subst h
    simp
  · rw [if_neg h]
    have coeff_ne_zero_of_val_lem : (i : ℕ) ≠ l := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hl | hl
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hl), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt hl]
      simp

theorem convex_measure_eq_of_zmod_lem_80 {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ} (a : AbsAbsStruct r)
    (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) : zmodZmodDef_46 S n a Z 0 = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a Z := by
  simp only [zmodZmodDef_46, sumDef_528, Int.cast_zero, matrix_ne_lem_16, Matrix.one_mulVec]

theorem convex_measure_eq_of_zmod_lem_652 {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0)
    (U : Set ℝ) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) :
    zmodDef_228 S n (convexMeasureDef_830 y U) Z = zmodZmodDef_46 S n (convexMeasureDef_830 (fun i => y (Fin.rev i)) U) Z 0 := by
  rw [convex_measure_eq_of_zmod_lem_80]
  rfl

end ConvexMeasureNs1754

theorem convex_measure_lt_lem_26 {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) =
      convexMeasureDef_830 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [convexMeasureDef_830, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem convex_measure_lt_lem_156 {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) :
    IsConvexMeasureEqZeroPred4 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem convex_measure_prop_lem_1120 {r n : ℕ} {c d : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 n c) (hd : IsConvexMeasureEqZeroPred4 n d) :
    IsConvexMeasureEqZeroPred4 n (c + d) :=
  ⟨fun i => (hc.1 i).add (hd.1 i), fun i j hj => by simp [hc.2 i j hj, hd.2 i j hj]⟩

theorem convex_measure_lt_lem_24 {r : ℕ} (c d : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : convexMeasureDef_830 (c + d) U = convexMeasureDef_830 c U + convexMeasureDef_830 d U := by
  funext i j
  simp [convexMeasureDef_830, add_smul]

theorem convex_measure_lt_lem_36 {r : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    convexMeasureDef_830 (fun i j => if j < n then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U +
             (convexMeasureDef_830 y U + convexMeasureDef_830 (fun i j => if j < n then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) =
      convexMeasureDef_830 y U + convexMeasureDef_830 (fun _ j => if j < n then ((r : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have hri : (((r - (i : ℕ) : ℕ)) : ℝ≥0) + ((i : ℕ) : ℝ≥0) = (r : ℝ≥0) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  simp only [convexMeasureDef_830, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← hri]
    ring
  · simp

end ConvexMeasureNs1484

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

namespace ConvexMeasureNs1484

theorem core_arithmetic_eq_lem_14764 : MatrixLinearNs1134 (fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω) := by
  have h := matrix_linear_eq_of_zmod_lem_106 (p := p) (m := m) (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
  simpa [IsCardAbsSumLePred2, MatrixLinearNs370.matrix_linear_exists_lem] using h

theorem sum_eq_lem_1502 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    ∃ y : Ω.F, (X.core_arithmetic_le_lem_114 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).WittSubspacePointsNs4 y ∧
      artin_galois_eq_lem_1890 hφ y = zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) v := by
  classical
  have hγ : CombinatoricsGraphNs812 p (artinGaloisDef_1432 U) := convex_measure_eq_of_measurable_lem_10 hU.measurableSet hUI
  refine ⟨core_arithmetic_prop_lem_1546 Finset.univ fun α : Fin (r + 1) => core_arithmetic_prop_lem_1546 (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (mvpolyPolyDef_42 (sumZmodZmodDef_10 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)), ?_, ?_⟩
  · exact convex_measure_prop_lem_1102 _ _ _ fun α _ => convex_measure_prop_lem_1102 _ _ _ fun j _ =>
      (X.core_arithmetic_le_lem_114 _).matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 (X.sum_mem_lem_1840 (.inl (submodule_eq_lem_286 _ _)) (convex_measure_prop_of_zmod_lem_262 r m _ α (j + 1))) _
  · show ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) _ = _
    rw [convex_measure_eq_lem_7130]
    unfold zmodZmodDef_46 AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
    congr 1
    funext α
    rw [convex_measure_eq_lem_7130]
    unfold AnalyticZeroFree.primeZmodDef_20 core_arithmetic_prop_lem_1546
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (mvpolyPolyDef_42 (sumZmodZmodDef_10 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : IsPrimeIffPred22 (sumZmodZmodDef_10 p r m (v : ZMod (p ^ (m + 1))) α) := convex_measure_prop_of_zmod_lem_62 r m _ α
    have hE := zmod_eq_lem_202 (p := p) ι r m v α
    rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, hX (mvpolyPolyDef_42 (sumZmodZmodDef_10 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)) (Or.inl hN), S.matrix_linear_eq_lem_7706 hN,
      S.matrix_linear_eq_lem_13140 hγ hu hj', convex_measure_eq_lem_7122 hUI, ← S.matrix_linear_eq_lem_7334 hγ _ hj' (matrix_linear_eq_lem_4522 (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

theorem convex_measure_eq_lem_7154 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    FilteredRingGrading.WittSubspacePointsNs4 (zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0)
      (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • sumDef_132 r))).up)
      (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) v) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have h_mem_hyp_3372 : zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact ConvexMeasureNs1192.sum_eq_lem_462 S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • sumDef_132 r))).up =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).deriv_norm_integral_le_lem_2 := by
    rw [sumDef_132, X.matrix_linear_eq_lem_6400]
    rfl
  obtain ⟨y, hy, hyΦ⟩ := sum_eq_lem_1502 S ι hφ (c := c) hU hUI hX v
  have matrix_linear_exists_lem_288 : zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) v = artin_galois_eq_lem_1890 hφ y := hyΦ.symm
  rw [h_mem_hyp_3372, hneg, matrix_linear_exists_lem_288]
  exact (MatrixLinearNs370.convex_measure_prop_lem_716 φ (hφ Unit)).2 hy

end ConvexMeasureNs1484

theorem convex_measure_eq_lem_1728 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsConvexMeasureEqZeroPred4 (m + 1) y) (hfy : ConvexMeasureNs1216 p (convexMeasureDef_830 y U)) :
    zmodDef_228 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) =
        (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2 ⊞₂
          ((zmodDef_228 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) ⊞₂
              zmodZmodDef_46 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0) ⊞₂
            (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • sumDef_132 r))).up)) ∧
      (IsWittSubspaceEventuallyPred2 hφ (X := X) r).WittSubspacePointsNs4
        ((zmodDef_228 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) ⊞₂
            zmodZmodDef_46 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0) ⊞₂
          (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • sumDef_132 r))).up)) := by
  classical
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω) := ConvexMeasureNs1484.core_arithmetic_eq_lem_14764 ι
  have h_step_hyp_16730 : MeasurableSet U := hU.measurableSet
  have hyr : IsConvexMeasureEqZeroPred4 (m + 1) (fun i => y (Fin.rev i)) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have hu := ConvexMeasureNs1484.convex_measure_lt_lem_156 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1)
  have hd := ConvexMeasureNs1484.convex_measure_lt_lem_156 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have core_arithmetic_eq_lem_15176 := ConvexMeasureNs1484.convex_measure_lt_lem_156 (fun _ : Fin (r + 1) => r) (m + 1)
  have hUT : convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U) =
      convexMeasureDef_830 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U :=
    ConvexMeasureNs1484.convex_measure_lt_lem_26 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) U
  have h_mem_hyp_3372 : artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U) = convexMeasureDef_830 (fun _ j => if j < m + 1 then ((r : ℕ) : ℝ≥0) else 0) U :=
    ConvexMeasureNs1484.convex_measure_lt_lem_26 (fun _ : Fin (r + 1) => r) (m + 1) U
  have h_step_hyp_27566 : (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) =
      convexMeasureDef_830 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U :=
    ConvexMeasureNs1484.convex_measure_lt_lem_26 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hdn : (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2 =
      zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 := by
    rw [(witt_subspace_prop_lem_154 S ι hφ hU hUI ok hX).1, h_step_hyp_27566]
  have h_eq_hyp_6854 := ConvexMeasureNs1468.convex_measure_eq_lem_1626 S ι hφ (r := r) hU hUI ok hX
  have mvpolyPolyDef_312 := ConvexMeasureNs1484.convex_measure_eq_lem_7154 S ι hφ (r := r) (c := fun i => y (Fin.rev i)) hU hUI ok hX 0
  have h_step_hyp_25160 := ConvexMeasureNs1484.convex_measure_eq_lem_7154 S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) hU hUI ok hX 0
  have coreArithmeticDef_2922 := ConvexMeasureNs1484.convex_measure_eq_lem_7154 S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) hU hUI ok hX 0
  have artinGaloisDef_682 := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hyr h_step_hyp_16730 hUI
  have h_mem_hyp_1832 := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hu h_step_hyp_16730 hUI
  have coreArithmeticDef_2268 := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hd h_step_hyp_16730 hUI
  have tV := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 core_arithmetic_eq_lem_15176 h_step_hyp_16730 hUI
  have h_step_hyp_8134 : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 (fun i => y (Fin.rev i)) U +
      convexMeasureDef_830 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) := by
    rw [← ConvexMeasureNs1484.convex_measure_lt_lem_24]
    exact ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 (ConvexMeasureNs1484.convex_measure_prop_lem_1120 hyr hu) h_step_hyp_16730 hUI
  have a1 := convex_measure_eq_lem_5826 S artinGaloisDef_682 h_mem_hyp_1832 IsConvexMeasureExistsPred82 (some 0)
  have a2 := convex_measure_eq_lem_5826 S coreArithmeticDef_2268 h_step_hyp_8134 IsConvexMeasureExistsPred82 (some 0)
  have a3 := convex_measure_eq_lem_5826 S artinGaloisDef_682 tV IsConvexMeasureExistsPred82 (some 0)
  simp only [IsAbsZmodPropPred8] at a1 a2 a3
  have e1 : zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 ⊞₂
        (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 (fun i => y (Fin.rev i)) U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 ⊞₂
          zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U)
            (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0) =
      zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 (fun i => y (Fin.rev i)) U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 ⊞₂
        zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 := by
    rw [← a1, ← a2, ConvexMeasureNs1484.convex_measure_lt_lem_36, h_mem_hyp_3372, a3]
  have kY := MatrixLinearNs1158.matrix_linear_prop_lem_2566 S ι hφ hU hUI ok hX hyr
  have h_step_hyp_27776 := MatrixLinearNs1158.matrix_linear_prop_lem_2566 S ι hφ hU hUI ok hX hu
  have matrix_linear_eventually_lem_148 : FilteredRingGrading.WittSubspacePointsNs4 (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2
      (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • sumDef_132 r))).up) :=
    (MatrixLinearNs370.convex_measure_prop_lem_716 φ (hφ Unit)).2 (X.abs_ne_zero_lem_298 _ _).1
  rw [ConvexMeasureNs1484.convex_measure_eq_of_zmod_lem_652, hUT, hdn]
  refine ⟨?_, (IsWittSubspaceEventuallyPred2 hφ (X := X) r).matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 ((IsWittSubspaceEventuallyPred2 hφ (X := X) r).matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 kY h_step_hyp_27776) matrix_linear_eventually_lem_148⟩
  calc _ = zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 (fun i => y (Fin.rev i)) U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 ⊞₂
          zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 ⊞₂
          ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • sumDef_132 r))).up := (h_eq_hyp_6854.convex_measure_eq_lem_4070 mvpolyPolyDef_312).symm
    _ = _ := by rw [← e1]
    _ = _ := h_eq_hyp_6854.symm.convex_measure_eq_lem_1594 coreArithmeticDef_2922.symm (h_eq_hyp_6854.convex_measure_eq_lem_6714 mvpolyPolyDef_312 h_step_hyp_25160).symm

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466.ConvexMeasureNs1034.ConvexMeasureNs986
