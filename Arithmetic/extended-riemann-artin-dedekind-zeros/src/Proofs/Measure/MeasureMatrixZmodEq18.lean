module
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureMatrixZmodEq12
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.WittVector.WittMatrixDet24

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs32
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)

variable {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : matrixZmodNnrealDef_2 W (m + 1)} {Z : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1))}

theorem matrix_sum_eq_lem_10 (u : Fin (r + 1) → AuxNs265 p) :
    ∑ k, u k • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) k = u := by
  funext l
  simp [Finset.sum_apply, Matrix.one_apply]

theorem matrix_lem_79 (i : Fin (r + 1)) (u : Fin (r + 1) → AuxNs265 p) (hu : u i = 1) :
    AuxNs564 ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).updateRow i u) := by
  apply aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) i u
  rw [matrix_sum_eq_lem_10] at h
  rw [h, hu, Matrix.det_one, one_smul]
  exact isUnit_one

theorem matrix_eq_of_nnreal_lem (hξ : auxDef_1628 S U lam m ξ) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (i : Fin (r + 1))
    (v : Fin (r + 1) → AuxNs265 p) (aux_sym_6589 : v i = 1) (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0)
    (ha : ∀ l j, a (l, j) = a (i, j)) :
    ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).updateRow i v) a = ξ Z 1 a ∧
      AuxNs564 ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).updateRow i v) := by
  have key : ∀ s : Finset (Fin (r + 1)), i ∉ s →
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) γ)) a = ξ Z 1 a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [Matrix.updateRow_eq_self]
    | @insert γ s hγs ih =>
      intro hi
      have h_step_10321 : γ ≠ i := fun h => hi (h ▸ Finset.mem_insert_self γ s)
      have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      obtain ⟨M, hM⟩ : ∃ M, M = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) γ) := ⟨_, rfl⟩
      have hframe : AuxNs564 M := by
        rw [hM]
        refine matrix_lem_79 i _ ?_
        simp [Finset.sum_apply, Matrix.one_apply, his]
      have h_step_21305 : (fun j => a (γ, j)) = fun j => a (i, j) := funext (ha γ)
      have h_step_45126 := hξ.2.aux_sym_4519 Z M a i γ 0 (v γ) h_step_10321.symm aux_sym_5944 hframe (fun m => by simp only [h_step_21305, add_zero, le_refl])
      have h_step_47478 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) i + ∑ x ∈ insert γ s, v x • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) x) =
          M.updateRow i (M i + ((p : AuxNs265 p) ^ 0 * v γ) • M γ) := by
        rw [hM, Matrix.updateRow_idem, Matrix.updateRow_self, Matrix.updateRow_ne h_step_10321,
          Finset.sum_insert hγs, pow_zero, one_mul]
        congr 1
        abel
      have h2 : ξ Z M a = ξ Z 1 a := by
        rw [hM]
        exact ih his
      rw [h_step_47478]
      exact h_step_45126.trans h2
  have hv' : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) i + ∑ γ ∈ Finset.univ.erase i, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p)) γ = v := by
    conv_rhs => rw [← matrix_sum_eq_lem_10 v]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), aux_sym_6589, one_smul]
  refine ⟨?_, matrix_lem_79 i v aux_sym_6589⟩
  rw [← hv']
  exact key _ (by simp)

end aux_sym_10207.AuxNs829.MeasureMatrixNs32
