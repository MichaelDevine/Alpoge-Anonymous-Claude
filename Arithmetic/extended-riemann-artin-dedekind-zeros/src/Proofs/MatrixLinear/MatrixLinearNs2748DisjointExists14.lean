module

public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureLePart2
public import Proofs.WittSubspace.Frames2PointsWittSubspacePoints

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs2748
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ} {ζ : PlacedTensorLiouville.Heights.SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

section ConvexMeasureNs2000

theorem disjoint_exists_lem_14 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) :
    ∃ (g : ℕ → convexMeasureDef_312) (I : ℕ → Finset CombinatoricsGraphNs16), Pairwise (fun i j => Disjoint (I i) (I j)) ∧
      ∀ i, DependsOn (convex_measure_eq_lem_1760 (g i) Z) (I i : Set CombinatoricsGraphNs16) := by
  choose f J matrix_eq_zero_lem_168 h_lin_indep_not_hyp using fun K : Finset CombinatoricsGraphNs16 => CombinatoricsGraphNs104.disjoint_exists_lem_28 IsConvexMeasureExistsPred82 K
  let acc : ℕ → Finset CombinatoricsGraphNs16 := fun k => Nat.rec ∅ (fun _ A => A ∪ J A) k
  refine ⟨fun i => f (acc i), fun i => J (acc i), ?_, fun i => h_lin_indep_not_hyp _⟩
  have hsub : ∀ i j, i < j → J (acc i) ⊆ acc j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      show J (acc i) ⊆ acc j ∪ J (acc j)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact (ih h).trans Finset.subset_union_left
      · subst h
        exact Finset.subset_union_right
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (matrix_eq_zero_lem_168 (acc j)).mono_left (hsub i j h)
  · exact ((matrix_eq_zero_lem_168 (acc i)).mono_left (hsub j i h)).symm

theorem matrix_linear_le_lem_1232 {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ k < N, u k = v k) :
    ∀ K ≤ N, MatrixLinearNs370.abs_eq_zero_lem_246 u K = MatrixLinearNs370.abs_eq_zero_lem_246 v K := by
  intro K hK
  induction K with
  | zero => rfl
  | succ K ih =>
    show MatrixLinearNs370.abs_eq_zero_lem_246 u K ⊞₂ u K = MatrixLinearNs370.abs_eq_zero_lem_246 v K ⊞₂ v K
    rw [ih (by omega), h K (by omega)]

end ConvexMeasureNs2000

theorem matrix_linear_prop_of_matrix_det_lem {ρ : Type} [Fintype ρ] [DecidableEq ρ] (hξ : MatrixSumZmodStruct8 ζ ξ κ) {w : Matrix ι ι (WittSubspaceNs46 p)}
    (hw : IsFrame w) {M : Matrix ρ ρ (WittSubspaceNs46 p)} (hM : IsFrame M) (e : ι ↪ ρ) (L : Matrix ι ρ ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → WittSubspaceNs46 p))
    (Z : ρ → towerBound → ZMod (p ^ n)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (Y : ι → towerBound → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (h_mem_hyp_1758 : MatrixLinearNs1134 fun ω α => Y α ω)
    (b : ρ × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (polynomial_rings_eq_lem_496 : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have h_mem_hyp_862 : MatrixLinearNs1134 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact h_mem_hyp_1758
  have analyticMatrixDef := hξ.pull Z L w a IsConvexMeasureExistsPred82 h_mem_hyp_862 hw
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at analyticMatrixDef
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b IsConvexMeasureExistsPred82 hM polynomial_rings_eq_lem_496, hML, hb, analyticMatrixDef]

theorem matrix_linear_eq_of_matrix_det_lem_74 (hξ : MatrixSumZmodStruct8 ζ ξ κ) {w : Matrix ι ι (WittSubspaceNs46 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0)
    {E : towerBound → ι → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs14 (ξ (fun α ω => E ω α) w a) := by
  have h_step_hyp_40286 : IsFrame w := ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem hw
  obtain ⟨g, I, hdisj, h_lin_indep_not_hyp⟩ := disjoint_exists_lem_14 hE.1
  have h_step_hyp_19802 : ∀ i, g i • ξ (fun α ω => E ω α) w a = ξ (fun α ω => convex_measure_eq_lem_1760 (g i) E ω α) w a := fun i =>
    hξ.zmod_eq_lem_226 (fun α ω => E ω α) w a (g i) hE h_step_hyp_40286
  refine convex_measure_eq_lem_6928 g fun N => ?_
  let MatrixLinearNs2122 : Fin (N + 1) → towerBound → ι → ZMod (p ^ n) := fun i => convex_measure_eq_lem_1760 (g i) E
  have h_mem_hyp_680 : MatrixLinearNs1134 fun ω (i : Fin (N + 1)) => MatrixLinearNs2122 i ω :=
    convex_measure_iff_lem_316.2 ⟨fun i => MatrixLinearNs1134.convex_measure_eq_lem_1760 hE _, CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 (I := fun i : Fin (N + 1) => I i)
      (fun i => h_lin_indep_not_hyp i) fun i j hij => hdisj (Fin.val_injective.ne hij)⟩
  let Y : ι × Fin (N + 1) → towerBound → ZMod (p ^ n) := fun q ω => MatrixLinearNs2122 q.2 ω q.1
  have hY : MatrixLinearNs1134 fun ω q => Y q ω :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_mem_hyp_680
      ⟨fun F q => F q.2 q.1, fun G i α => G (α, i), fun F => rfl, fun G => rfl⟩
  let CoreArithmeticNs632 : Matrix (ι × Fin (N + 1)) (ι × Fin (N + 1)) (WittSubspaceNs46 p) := Matrix.blockDiagonal fun _ => w
  have h_step_hyp_44912 : IsFrame CoreArithmeticNs632 := ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem
    (by rw [Matrix.det_blockDiagonal, Finset.prod_const]; exact hw.pow _)
  let matrixLinearDef_962 : ℕ → (ι × Fin (N + 1)) × Fin n → ℝ≥0 := fun k q => if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ k (hk : k < N + 1), ξ Y CoreArithmeticNs632 (matrixLinearDef_962 k) = g k • ξ (fun α ω => E ω α) w a := by
    intro k hk
    rw [h_step_hyp_19802 k]
    set t : Fin (N + 1) := ⟨k, hk⟩
    refine matrix_linear_prop_of_matrix_det_lem hξ h_step_hyp_40286 h_step_hyp_44912 (Function.Embedding.sectL ι t)
      (Matrix.of fun α q => if q = (α, t) then 1 else 0) ?_ Y hY _ ?_ (MatrixLinearNs1134.convex_measure_eq_lem_1760 hE (g k)) (matrixLinearDef_962 k) a ?_
      fun q => if_pos rfl
    · refine Matrix.ext fun α q => ?_
      obtain ⟨β, j⟩ := q
      by_cases h : t = j
      · subst h
        simp [CoreArithmeticNs632, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
      · simp [CoreArithmeticNs632, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, h, Ne.symm h]
    · intro α ω
      simp [Y, MatrixLinearNs2122, t, Matrix.of_apply]
    · rintro ⟨⟨β, j⟩, l⟩ h
      show (if (j : ℕ) = k then a (β, l) else 0) = 0
      rw [if_neg]
      intro hj
      exact h ⟨β, Prod.ext rfl (Fin.ext hj.symm)⟩
  have witt_subspace_eq_zero_lem_174 : ξ Y CoreArithmeticNs632 0 = 0 := by
    have h0 := hξ.smul Y CoreArithmeticNs632 0 0 hY h_step_hyp_44912
    rw [zero_smul, CoreArithmeticNs3666.zero_smul'] at h0
    exact h0
  have hsum : ∀ K, ξ Y CoreArithmeticNs632 (∑ k ∈ Finset.range K, matrixLinearDef_962 k) = MatrixLinearNs370.abs_eq_zero_lem_246 (fun k => ξ Y CoreArithmeticNs632 (matrixLinearDef_962 k)) K := by
    intro K
    induction K with
    | zero => rw [Finset.sum_range_zero, witt_subspace_eq_zero_lem_174]; rfl
    | succ K ih =>
      rw [Finset.sum_range_succ, hξ.add Y CoreArithmeticNs632 _ _ hY h_step_hyp_44912, ih]
      rfl
  have h_step_hyp_7524 : tensorLiouvilleDef_126 (ξ Y CoreArithmeticNs632 (∑ k ∈ Finset.range N, matrixLinearDef_962 k)) (ξ Y CoreArithmeticNs632 (matrixLinearDef_962 N)) = 0 := by
    rw [hξ.gram Y CoreArithmeticNs632 _ _ hY h_step_hyp_44912]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => ?_
    simp only [Heights.matrixMatrixDef_4]
    split_ifs with h
    · by_cases hN : (q'.1.2 : ℕ) = N
      · have h0 : (∑ k ∈ Finset.range N, matrixLinearDef_962 k) q = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun k hk => ?_
          show (if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0) = 0
          rw [if_neg]
          rw [h, hN]
          exact (Finset.mem_range.1 hk).ne'
        rw [h0]
        simp
      · have h0 : matrixLinearDef_962 N q' = 0 := if_neg hN
        rw [h0]
        simp
    · simp
  have hL : MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => g i • ξ (fun α ω => E ω α) w a) N =
      ξ Y CoreArithmeticNs632 (∑ k ∈ Finset.range N, matrixLinearDef_962 k) := by
    rw [hsum N]
    exact matrix_linear_le_lem_1232 (N := N) (fun k hk => (matrix_linear_eq_of_mvpoly_poly_lem_12 k (by omega)).symm) N le_rfl
  rw [hL, ← matrix_linear_eq_of_mvpoly_poly_lem_12 N (Nat.lt_succ_self N)]
  exact h_step_hyp_7524

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs2748
