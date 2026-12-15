module

public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.WittSubspace.Frames2PointsWittSubspacePoints
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs2032SumEqZmod
public import Proofs.MatrixLinear.MatrixLinearNs1616MatrixSumEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1224ConvexMeasure1790

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1794
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : MatrixZmodStruct10 W (m + 1)} {Z : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem convex_measure_le_lem_3204 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (x : WittSubspaceNs46 p) {k : ℕ} {Y : towerBound → Fin k}
    (hY : Indep (fun ω α => Z α ω) Y) {i : Fin (r + 1)} (artin_galois_le_lem_3434 : ∀ l, l ≠ i → c l = 0) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω α => Z α ω) Y)) (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) ≤ sumPrimeDef_8 p (m + 1) (convexMeasureDef_830 c U) := by
  classical
  obtain ⟨cp, hcp⟩ : ∃ cp : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cp l = c i := ⟨fun _ => c i, fun _ => rfl⟩
  obtain ⟨cm, abs_eq_lem_1044⟩ : ∃ cm : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cm l = if l = i then 0 else c i :=
    ⟨fun l => if l = i then 0 else c i, fun _ => rfl⟩
  have h_step_hyp_7198 : IsConvexMeasureEqZeroPred4 (m + 1) cp :=
    ⟨fun l => by rw [hcp l]; exact hc.1 i, fun l j hj => by rw [hcp l]; exact hc.2 i j hj⟩
  have h_step_hyp_57036 : IsConvexMeasureEqZeroPred4 (m + 1) cm := by
    refine ⟨fun l => ?_, fun l j hj => ?_⟩
    · rw [abs_eq_lem_1044 l]
      split_ifs
      exacts [antitone_const, hc.1 i]
    · rw [abs_eq_lem_1044 l]
      split_ifs
      exacts [rfl, hc.2 i j hj]
  have h_eq_hyp_534 : convexMeasureDef_4 (m + 1) cp = convexMeasureDef_4 (m + 1) c + convexMeasureDef_4 (m + 1) cm := by
    funext q
    obtain ⟨l, j⟩ := q
    simp only [convexMeasureDef_4, Pi.add_apply, hcp, abs_eq_lem_1044]
    by_cases h : l = i
    · rw [h]; simp
    · simp [h, artin_galois_le_lem_3434 l h]
  have h_step_hyp_22448 : IsFrame (matrixDef_820 r x) :=
    ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem (by rw [poly_matrix_det_eq_lem]; exact isUnit_one)
  have matrix_linear_le_lem_796 : IsFrame (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) :=
    ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem (by rw [det_one]; exact isUnit_one)
  have core_arithmetic_eq_lem_15176 : matrixDef_820 r x i i = 1 := by simp [matrixDef_820]
  obtain ⟨h_coeff_eq_hyp_48, hw'⟩ := MatrixLinearNs1616.matrix_eq_lem_554 S hξ IsConvexMeasureExistsPred82 i (matrixDef_820 r x i) core_arithmetic_eq_lem_15176 (convexMeasureDef_4 (m + 1) cp)
    (fun l j => by simp only [convexMeasureDef_4, hcp])
  have hrows : ∀ w₁ w₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p), IsFrame w₁ → IsFrame w₂ →
      ∀ s : Finset (Fin (r + 1)), (∀ l ∈ s, w₁ l = w₂ l) → ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0,
        (∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ s → a q = 0) → ξ Z w₁ a = ξ Z w₂ a := by
    intro w₁ w₂ h₁ h₂ s hs a ha
    have hoff : ∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ Set.range (Function.Embedding.subtype (· ∈ s)) → a q = 0 :=
      fun q hq => ha q fun hs' => hq ⟨⟨q.1, hs'⟩, rfl⟩
    have e : w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id = w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id := by
      funext l k
      exact congrFun (hs l.1 l.2) k
    have e₁ : ξ Z w₁ a = ξ Z (w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₁ (Function.Embedding.subtype (· ∈ s)) a IsConvexMeasureExistsPred82 h₁ hoff
    have e₂ : ξ Z w₂ a = ξ Z (w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₂ (Function.Embedding.subtype (· ∈ s)) a IsConvexMeasureExistsPred82 h₂ hoff
    rw [e₁, e₂, e]
  have val_fld_2826 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).updateRow i (matrixDef_820 r x i)) (convexMeasureDef_4 (m + 1) c) =
      ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) :=
    hrows _ _ hw' h_step_hyp_22448 {i} (fun l hl => by rw [Finset.mem_singleton.1 hl, updateRow_self]) _ fun q hq => by
      have h := artin_galois_le_lem_3434 q.1 fun h' => hq (Finset.mem_singleton.2 h')
      simp [convexMeasureDef_4, h]
  have val_fld_1674 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).updateRow i (matrixDef_820 r x i)) (convexMeasureDef_4 (m + 1) cm) =
      ξ Z 1 (convexMeasureDef_4 (m + 1) cm) :=
    hrows _ _ hw' matrix_linear_le_lem_796 (Finset.univ.erase i) (fun l hl => updateRow_ne (Finset.ne_of_mem_erase hl)) _ fun q hq => by
      have h : q.1 = i := by
        by_contra h'
        exact hq (Finset.mem_erase.2 ⟨h', Finset.mem_univ _⟩)
      simp [convexMeasureDef_4, abs_eq_lem_1044, h]
  have matrix_linear_le_lem_250 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).updateRow i (matrixDef_820 r x i))
      (convexMeasureDef_4 (m + 1) c + convexMeasureDef_4 (m + 1) cm) =
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).updateRow i (matrixDef_820 r x i)) (convexMeasureDef_4 (m + 1) c) ⊞₂
        ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).updateRow i (matrixDef_820 r x i)) (convexMeasureDef_4 (m + 1) cm) :=
    hξ.2.add Z _ (convexMeasureDef_4 (m + 1) c) (convexMeasureDef_4 (m + 1) cm) IsConvexMeasureExistsPred82 hw'
  have hbase : ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0, ξ Z 1 a = S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) Z a :=
    fun a => hξ.2.base Z a IsConvexMeasureExistsPred82
  have h_step_hyp_15458 : ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) ⊞₂ ξ Z 1 (convexMeasureDef_4 (m + 1) cm) =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S (m + 1) (convexMeasureDef_830 cp U) (fun ω α => Z α ω) := by
    rw [← val_fld_2826, ← val_fld_1674, ← matrix_linear_le_lem_250, ← h_eq_hyp_534, h_coeff_eq_hyp_48, hbase, convex_measure_eq_of_zmod_lem_262 S h_step_hyp_7198 hU hUI IsConvexMeasureExistsPred82]
  have h_step_hyp_18906 : ξ Z 1 (convexMeasureDef_4 (m + 1) cm) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S (m + 1) (convexMeasureDef_830 cm U) (fun ω α => Z α ω) := by
    rw [hbase, convex_measure_eq_of_zmod_lem_262 S h_step_hyp_57036 hU hUI IsConvexMeasureExistsPred82]
  have hmp := ConvexMeasureNs2032.sum_eq_of_zmod_lem_28 S
    (fun l => ConvexMeasureNs1224.convex_measure_prop_lem_1790 h_step_hyp_7198 hU hUI l) IsConvexMeasureExistsPred82 hY
  have hmm := ConvexMeasureNs2032.sum_eq_of_zmod_lem_28 S
    (fun l => ConvexMeasureNs1224.convex_measure_prop_lem_1790 h_step_hyp_57036 hU hUI l) IsConvexMeasureExistsPred82 hY
  have prod_prop_lem := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω α => Z α ω) Y)) (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) (ξ Z 1 (convexMeasureDef_4 (m + 1) cm))
  rw [h_step_hyp_15458, hmp, h_step_hyp_18906, hmm] at prod_prop_lem
  have h_sum_hyp_258 : ∑ l, AnalyticZeroFree.Cone.mass_2 p (m + 1) (convexMeasureDef_830 cp U l) =
      sumPrimeDef_8 p (m + 1) (convexMeasureDef_830 c U) + ∑ l, AnalyticZeroFree.Cone.mass_2 p (m + 1) (convexMeasureDef_830 cm U l) := by
    unfold sumPrimeDef_8
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = i
    · rw [h]
      have h0 : convexMeasureDef_830 cm U i = fun _ _ => 0 := by
        funext j μ
        simp [convexMeasureDef_830, abs_eq_lem_1044]
      have h1 : convexMeasureDef_830 cp U i = convexMeasureDef_830 c U i := by
        funext j μ
        simp [convexMeasureDef_830, hcp]
      rw [h0, h1, ConvexMeasureNs1224.convex_measure_eq_lem_1254, add_zero]
    · have h0 : convexMeasureDef_830 c U l = fun _ _ => 0 := by
        funext j μ
        simp [convexMeasureDef_830, artin_galois_le_lem_3434 l h]
      have h1 : convexMeasureDef_830 cp U l = convexMeasureDef_830 cm U l := by
        funext j μ
        simp [convexMeasureDef_830, hcp, abs_eq_lem_1044, h]
      rw [h0, h1, ConvexMeasureNs1224.convex_measure_eq_lem_1254, zero_add]
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1794
