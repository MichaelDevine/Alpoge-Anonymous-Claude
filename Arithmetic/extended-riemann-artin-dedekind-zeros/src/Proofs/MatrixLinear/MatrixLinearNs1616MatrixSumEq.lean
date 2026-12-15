module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart4
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.WittSubspace.Frames2PointsWittSubspacePoints

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1616
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)

variable {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : MatrixZmodStruct10 W (m + 1)} {Z : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1))}

theorem matrix_sum_eq_lem_74 (u : Fin (r + 1) → WittSubspaceNs46 p) :
    ∑ k, u k • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) k = u := by
  funext l
  simp [Finset.sum_apply, Matrix.one_apply]

theorem matrix_prop_lem_38 (i : Fin (r + 1)) (u : Fin (r + 1) → WittSubspaceNs46 p) (hu : u i = 1) :
    IsFrame ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).updateRow i u) := by
  apply ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) i u
  rw [matrix_sum_eq_lem_74] at h
  rw [h, hu, Matrix.det_one, one_smul]
  exact isUnit_one

theorem matrix_eq_lem_554 (hξ : IsWittSubspaceEqPred172 S U lam m ξ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (i : Fin (r + 1))
    (v : Fin (r + 1) → WittSubspaceNs46 p) (core_arithmetic_eq_lem_15176 : v i = 1) (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0)
    (ha : ∀ l j, a (l, j) = a (i, j)) :
    ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).updateRow i v) a = ξ Z 1 a ∧
      IsFrame ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).updateRow i v) := by
  have key : ∀ s : Finset (Fin (r + 1)), i ∉ s →
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) γ)) a = ξ Z 1 a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [Matrix.updateRow_eq_self]
    | @insert γ s hγs ih =>
      intro hi
      have h_eq_hyp_1808 : γ ≠ i := fun h => hi (h ▸ Finset.mem_insert_self γ s)
      have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      obtain ⟨M, hM⟩ : ∃ M, M = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) γ) := ⟨_, rfl⟩
      have hframe : IsFrame M := by
        rw [hM]
        refine matrix_prop_lem_38 i _ ?_
        simp [Finset.sum_apply, Matrix.one_apply, his]
      have h_step_hyp_24042 : (fun j => a (γ, j)) = fun j => a (i, j) := funext (ha γ)
      have h_coeff_eq_hyp_48 := hξ.2.wittSubspaceDef_454 Z M a i γ 0 (v γ) h_eq_hyp_1808.symm IsConvexMeasureExistsPred82 hframe (fun m => by simp only [h_step_hyp_24042, add_zero, le_refl])
      have h_eq_hyp_8270 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) i + ∑ x ∈ insert γ s, v x • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) x) =
          M.updateRow i (M i + ((p : WittSubspaceNs46 p) ^ 0 * v γ) • M γ) := by
        rw [hM, Matrix.updateRow_idem, Matrix.updateRow_self, Matrix.updateRow_ne h_eq_hyp_1808,
          Finset.sum_insert hγs, pow_zero, one_mul]
        congr 1
        abel
      have h2 : ξ Z M a = ξ Z 1 a := by
        rw [hM]
        exact ih his
      rw [h_eq_hyp_8270]
      exact h_coeff_eq_hyp_48.trans h2
  have hv' : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) i + ∑ γ ∈ Finset.univ.erase i, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) γ = v := by
    conv_rhs => rw [← matrix_sum_eq_lem_74 v]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), core_arithmetic_eq_lem_15176, one_smul]
  refine ⟨?_, matrix_prop_lem_38 i v core_arithmetic_eq_lem_15176⟩
  rw [← hv']
  exact key _ (by simp)

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1616
