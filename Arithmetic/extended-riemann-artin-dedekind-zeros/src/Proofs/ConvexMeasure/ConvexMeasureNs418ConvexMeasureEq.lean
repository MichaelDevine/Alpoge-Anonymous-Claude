module

public import Proofs.MatrixLinear.MatrixLinearBlocksNsBlocksCoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1794ConvexMeasureLe
public import Proofs.WittSubspace.Frames2PointsWittSubspacePoints
public import Proofs.CoreArithmetic.ConeCoreArithmeticExistsPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs418
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 Matrix ArtinDedekindLSeries.WittSubspaceNs408

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : MatrixZmodStruct10 W (m + 1)} {Z : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem convex_measure_eq_lem_4466 (hξ : IsWittSubspaceEqPred172 S U lam m ξ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (x : WittSubspaceNs46 p) (a) :
    ConvexMeasureConeNs2 (fun ω α => Z α ω) (ξ Z (matrixDef_820 r x) a) := by
  intro g hg
  rw [hξ.2.zmod_eq_lem_226 Z (matrixDef_820 r x) _ g IsConvexMeasureExistsPred82
    (ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem (by rw [poly_matrix_det_eq_lem]; exact isUnit_one))]
  have e : (fun α => convex_measure_eq_lem_1760 g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem convex_measure_le_lem_2318 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (x : WittSubspaceNs46 p) (B : WittSubspaceNs122) {i : Fin (r + 1)}
    (artin_galois_le_lem_3434 : ∀ l, l ≠ i → c l = 0) :
    -sumPrimeDef_8 p (m + 1) (convexMeasureDef_830 c U) ≤ tensorLiouvilleDef_126 (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) (B.mvpoly_poly_eq_lem_14 W) := by
  classical
  set F : towerBound → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => Z α ω with h_step_hyp_33128
  set f := ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) with h_step_hyp_24744
  have hfix : ConvexMeasureConeNs2 F f := convex_measure_eq_lem_4466 S hξ IsConvexMeasureExistsPred82 x _
  obtain ⟨K, hK⟩ := IsConvexMeasureExistsPred82.1.convex_measure_eq_lem_1760 B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := ConvexMeasureNs878.convex_measure_prop_of_disjoint_lem_22 B.g hd
  have hneg : B.mvpoly_poly_eq_lem_14 W = (⟨B.g, K \ B.I⟩ : WittSubspaceNs122).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).mvpoly_poly_eq_lem_14 W :=
    (hsplit.coreArithmeticDef_324 (W := W)).2.2
  have step₁ : tensorLiouvilleDef_126 f ((⟨B.g, K \ B.I⟩ : WittSubspaceNs122).top W) +
      tensorLiouvilleDef_126 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).mvpoly_poly_eq_lem_14 W) ≤ tensorLiouvilleDef_126 f (B.mvpoly_poly_eq_lem_14 W) := by
    rw [hneg]
    exact convex_measure_le_lem_3684 _ _ _
  have hloc : Loc (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 (K \ B.I))) := (convex_measure_eq_lem_7544 _).convex_measure_eq_lem_1760 B.g
  have h_step_hyp_15458 : ConvexMeasureNs956 ((⟨B.g, K \ B.I⟩ : WittSubspaceNs122).top W) := by
    rw [WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem, convex_measure_eq_lem_5350 B.g (convex_measure_eq_lem_7544 _)]
    exact (convex_measure_eq_lem_6708 hloc).convex_measure_eq_lem_7594 hloc
  have step₂ : 0 ≤ tensorLiouvilleDef_126 f ((⟨B.g, K \ B.I⟩ : WittSubspaceNs122).top W) := by
    have h := MatrixLinearBlocksNs.zmod_eq_lem_924 S hU hUI ok hξ hc x
    exact convex_measure_le_lem_1746 h.1 h.2 IsConvexMeasureExistsPred82 h_step_hyp_15458
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).Is (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 (B.I ∪ (K \ B.I)))) := by
    have h₀ : (WittSubspaceNs122.core_arithmetic_le_lem_6 (B.I ∪ (K \ B.I))).Is (IsPrimeLePred116 (B.I ∪ (K \ B.I))) :=
      CombinatoricsGraphNs104.convex_measure_iff_lem_158.2 (convex_measure_iff_lem_304 _)
    simpa [WittSubspaceNs122.move, WittSubspaceNs122.core_arithmetic_le_lem_6] using CombinatoricsGraphNs104.convex_measure_eq_lem_5722 h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : towerBound, IsPrimeLePred116 (B.I ∪ (K \ B.I)) ν = IsPrimeLePred116 (B.I ∪ (K \ B.I)) ν' →
      convex_measure_eq_lem_1760 B.g⁻¹ F ν = convex_measure_eq_lem_1760 B.g⁻¹ F ν' := by
    intro ν ν' hν
    have h_step_hyp_22290 : IsPrimeLePred116 K ν = IsPrimeLePred116 K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← convex_measure_eq_lem_7540 hK ν, ← convex_measure_eq_lem_7540 hK ν', h_step_hyp_22290]
  have h_step_hyp_56540 : IsConvexMeasureEqPred184 F (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = convex_measure_eq_lem_1760 B.g (convex_measure_eq_lem_1760 B.g⁻¹ F) ω := by rw [convex_measure_eq_lem_930]
      _ = convex_measure_eq_lem_1760 B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = convex_measure_eq_lem_1760 B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = convex_measure_eq_lem_1760 B.g (convex_measure_eq_lem_1760 B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [convex_measure_eq_lem_930]
  have h_mem_hyp_1824 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).ArtinGaloisNs2186 f := (hfix.mono h_step_hyp_56540).on hIs.ge
  have h_le_hyp_6930 : tensorLiouvilleDef_126 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).top W) +
      tensorLiouvilleDef_126 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).mvpoly_poly_eq_lem_14 W) = 0 :=
    ((WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := W) _).polynomial_rings_iff_lem_330 _).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 h_mem_hyp_1824)
  have h_le_hyp_776 : MatrixLinearNs1134 (convex_measure_eq_lem_1760 B.g (IsPrimeLePred116 (B.I ∪ (K \ B.I)))) := (discr_measurable_eq_lem _).convex_measure_eq_lem_1760 B.g
  have h_step_hyp_49956 : tensorLiouvilleDef_126 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : WittSubspaceNs122).top W) ≤ sumPrimeDef_8 p (m + 1) (convexMeasureDef_830 c U) := by
    rw [hIs.top, convex_measure_eq_lem_500]
    obtain ⟨k, Y, hind, h₁, h₂⟩ := AnalyticZeroFree.Cone.core_arithmetic_exists_lem_244 h_le_hyp_776 IsConvexMeasureExistsPred82 h_step_hyp_56540
    rw [convex_measure_eq_lem_5488 h₂ h₁]
    exact ConvexMeasureNs1794.convex_measure_le_lem_3204 S hU hUI ok hξ hc IsConvexMeasureExistsPred82 x hind artin_galois_le_lem_3434
  linarith

def convexMeasureDef_694 (s : Finset (Fin (r + 1))) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) → ℕ → ℝ≥0 :=
  fun l k => if l ∈ s then c l k else 0

omit [NeZero p] [W.IsDense] in
theorem convex_measure_lt_lem_366 {n : ℕ} (hc : IsConvexMeasureEqZeroPred4 n c) (s : Finset (Fin (r + 1))) : IsConvexMeasureEqZeroPred4 n (convexMeasureDef_694 s c) := by
  refine ⟨fun l a b hab => ?_, fun l j hj => ?_⟩
  · by_cases h : l ∈ s
    · simpa [convexMeasureDef_694, h] using hc.1 l hab
    · simp [convexMeasureDef_694, h]
  · by_cases h : l ∈ s <;> simp [convexMeasureDef_694, h, hc.2 l j hj]

omit [NeZero p] [W.IsDense] in
theorem convex_measure_eq_lem_1526 {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    convexMeasureDef_4 n (convexMeasureDef_694 (insert j s) c) = convexMeasureDef_4 n (convexMeasureDef_694 {j} c) + convexMeasureDef_4 n (convexMeasureDef_694 s c) := by
  funext q
  simp only [convexMeasureDef_4, convexMeasureDef_694, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : q.1 = j
  · subst h1
    simp [hj]
  · by_cases h2 : q.1 ∈ s <;> simp [h1, h2]

omit [NeZero p] [W.IsDense] in
theorem convex_measure_eq_zero_lem_622 {n : ℕ} : AnalyticZeroFree.Cone.mass_2 p n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  unfold AnalyticZeroFree.Cone.mass_2
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((0 : ℕ → ℝ → ℝ≥0) k) = 0 := by
    funext μ
    simp [AnalyticZeroFree.core_arithmetic_prop_lem_2]
  rw [h]
  simp [primeIntegralPrimeDef_2]

omit [NeZero p] [W.IsDense] in
theorem convex_measure_eq_lem_1954 {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    sumPrimeDef_8 p n (convexMeasureDef_830 (convexMeasureDef_694 (insert j s) c) U) = sumPrimeDef_8 p n (convexMeasureDef_830 (convexMeasureDef_694 {j} c) U) + sumPrimeDef_8 p n (convexMeasureDef_830 (convexMeasureDef_694 s c) U) := by
  unfold sumPrimeDef_8
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l = j
  · subst h1
    have z₁ : convexMeasureDef_830 (convexMeasureDef_694 s c) U l = 0 := by
      funext k μ
      simp [convexMeasureDef_830, convexMeasureDef_694, hj]
    have z₂ : convexMeasureDef_830 (convexMeasureDef_694 (insert l s) c) U l = convexMeasureDef_830 (convexMeasureDef_694 {l} c) U l := by
      funext k μ
      simp [convexMeasureDef_830, convexMeasureDef_694]
    rw [z₁, z₂, convex_measure_eq_zero_lem_622, add_zero]
  · have z₁ : convexMeasureDef_830 (convexMeasureDef_694 {j} c) U l = 0 := by
      funext k μ
      simp [convexMeasureDef_830, convexMeasureDef_694, h1]
    have z₂ : convexMeasureDef_830 (convexMeasureDef_694 (insert j s) c) U l = convexMeasureDef_830 (convexMeasureDef_694 s c) U l := by
      funext k μ
      simp [convexMeasureDef_830, convexMeasureDef_694, h1]
    rw [z₁, z₂, convex_measure_eq_zero_lem_622, zero_add]

theorem convex_measure_le_lem_2932 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (x : WittSubspaceNs46 p) (B : WittSubspaceNs122) :
    -sumPrimeDef_8 p (m + 1) (convexMeasureDef_830 c U) ≤ tensorLiouvilleDef_126 (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) (B.mvpoly_poly_eq_lem_14 W) := by
  have hframe : IsFrame (matrixDef_820 r x) :=
    ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem (by rw [poly_matrix_det_eq_lem]; exact isUnit_one)
  have key : ∀ s : Finset (Fin (r + 1)), -sumPrimeDef_8 p (m + 1) (convexMeasureDef_830 (convexMeasureDef_694 s c) U) ≤
      tensorLiouvilleDef_126 (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) (convexMeasureDef_694 s c))) (B.mvpoly_poly_eq_lem_14 W) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact convex_measure_le_lem_2318 S hU hUI ok hξ (convex_measure_lt_lem_366 hc ∅) IsConvexMeasureExistsPred82 x B (i := 0) fun l _ => by
        funext k
        simp [convexMeasureDef_694]
    | insert j s hj ih =>
      have h1 := convex_measure_le_lem_2318 S hU hUI ok hξ (convex_measure_lt_lem_366 hc {j}) IsConvexMeasureExistsPred82 x B (i := j) fun l hl => by
        funext k
        simp [convexMeasureDef_694, hl]
      have h2 := convex_measure_le_lem_3684 (B.mvpoly_poly_eq_lem_14 W) (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) (convexMeasureDef_694 {j} c)))
        (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) (convexMeasureDef_694 s c)))
      rw [convex_measure_eq_lem_500 (B.mvpoly_poly_eq_lem_14 W), convex_measure_eq_lem_500 (B.mvpoly_poly_eq_lem_14 W), convex_measure_eq_lem_500 (B.mvpoly_poly_eq_lem_14 W)] at h2
      have matrix_linear_le_lem_250 : ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) (convexMeasureDef_694 {j} c) + convexMeasureDef_4 (m + 1) (convexMeasureDef_694 s c)) =
          ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) (convexMeasureDef_694 {j} c)) ⊞₂ ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) (convexMeasureDef_694 s c)) :=
        hξ.2.add Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) (convexMeasureDef_694 {j} c)) (convexMeasureDef_4 (m + 1) (convexMeasureDef_694 s c)) IsConvexMeasureExistsPred82 hframe
      rw [convex_measure_eq_lem_1526 hj, convex_measure_eq_lem_1954 hj, matrix_linear_le_lem_250]
      linarith
  have e : convexMeasureDef_694 Finset.univ c = c := by
    funext l k
    simp [convexMeasureDef_694]
  simpa [e] using key Finset.univ

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs418
