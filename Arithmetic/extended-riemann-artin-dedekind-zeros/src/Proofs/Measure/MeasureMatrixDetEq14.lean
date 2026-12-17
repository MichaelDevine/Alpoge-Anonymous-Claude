module
public import Proofs.Measure.MeasureMatrixZmodEqZero
public import Proofs.Measure.MeasureMatrixZmodEq12
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.WittVector.WittMatrixDet24
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs4647
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : matrixZmodNnrealDef_2 W (m + 1)} {Z : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem eq_of_matrix_lem_875 {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (s : R) (w : Matrix ι ι R) :
    transvection a b s * w = w.updateRow a (w a + s • w b) := by
  ext k l
  by_cases hk : k = a
  · subst hk
    simp [Matrix.updateRow_self, Matrix.transvection_mul_apply_same]
  · rw [Matrix.updateRow_ne hk]
    exact Matrix.transvection_mul_apply_of_ne (i := a) (j := b) k l hk s w

private theorem aux_eq_lem_10323 {n : ℕ} {d : Fin (r + 1) → ℕ → ℝ≥0} (hd : nnrealDef_51 n d) (i : Fin (r + 1)) (j : ℕ) :
    aux_sym_4249.AuxNs1028.aux_sym_5807 (fun k : Fin n => aux_decl_62 n d (i, k)) j = d i j := by
  rw [← finset_sum_le_of_nnreal_lem_3 hd i j, Finset.sum_filter]
  rfl

private theorem eq_of_nnreal_lem_519 (hξ : auxDef_1628 S U lam m ξ) {d : Fin (r + 1) → ℕ → ℝ≥0}
    (hd : nnrealDef_51 (m + 1) d) (hrd : ∀ (i : Fin r) (j : ℕ), d i.castSucc j ≤ d i.succ j)
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (x : AuxNs265 p) :
    ξ Z 1 (aux_decl_62 (m + 1) d) = ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) d) := by
  have hQ := of_matrix_lem_291 r
    (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p) =>
      IsUnit M.det → ξ Z (M * matrixDef_314 r x) (aux_decl_62 (m + 1) d) = ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) d))
    (fun _ => by rw [Matrix.one_mul])
    (fun M i s ih aux_sym_6395 => by
      have aux_sym_8036 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
      have h_step_53173 : IsUnit M.det := by
        rwa [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ aux_sym_8036, one_mul] at aux_sym_6395
      have hfr : AuxNs564 (M * matrixDef_314 r x) :=
        aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2
          (by rw [Matrix.det_mul, det_eq_lem_36, mul_one]; exact h_step_53173)
      have hs := hξ.2.aux_sym_4519 Z (M * matrixDef_314 r x) (aux_decl_62 (m + 1) d) i.castSucc i.succ 0 s aux_sym_8036 aux_sym_5944 hfr
        (fun j => by rw [Nat.add_zero, aux_eq_lem_10323 hd, aux_eq_lem_10323 hd]; exact hrd i j)
      rw [pow_zero, one_mul] at hs
      rw [Matrix.mul_assoc, eq_of_matrix_lem_875]
      exact hs.trans (ih h_step_53173)) (-x)
  have h := hQ (by rw [det_eq_lem_36]; exact isUnit_one)
  rw [aux_eq_lem_11843, neg_add_cancel, aux_eq_lem_9915] at h
  exact h

private theorem of_nnreal_lem_48 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hξ : auxDef_1628 S U lam m ξ) (hc : nnrealDef_51 (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : nnrealDef_51 (m + 1) y) (hyf : ∀ (i : Fin r) (j : ℕ), y i.succ j ≤ y i.castSucc j)
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (x : AuxNs265 p) :
    aux_sym_6129 (zmodDef_173 S (m + 1) (aux_sym_10075 y U) (fun ω α => Z α ω)) (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) =
      primeDef_70 p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) := by
  classical
  have hyr : nnrealDef_51 (m + 1) (y ∘ Fin.rev) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have h_step_12771 : ∀ (i : Fin r) (j : ℕ), (y ∘ Fin.rev) i.castSucc j ≤ (y ∘ Fin.rev) i.succ j := by
    intro i j
    simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    exact hyf (Fin.rev i) j
  have aux_sym_2202 : zmodDef_173 S (m + 1) (aux_sym_10075 y U) (fun ω α => Z α ω) = ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) (y ∘ Fin.rev)) := by
    change aux_sym_9833.Cone.aux_decl_413 S (m + 1) (aux_sym_10075 (y ∘ Fin.rev) U) (fun ω α => Z α ω) = _
    rw [eq_of_zmod_nnreal_lem_42 S hyr hU hUI aux_sym_5944, ← hξ.2.base Z _ aux_sym_5944]
    exact eq_of_nnreal_lem_519 S hξ hyr h_step_12771 aux_sym_5944 x
  rw [aux_sym_2202, of_nnreal_lem_52 S hU hUI ok hξ hyr hc aux_sym_5944 x]
  unfold primeDef_70 primeSumDef
  have h := Equiv.sum_comp Fin.revPerm fun i => aux_sym_9833.Cone.aux_decl_156 p (m + 1) (aux_sym_10075 y U i) (aux_sym_10075 c U (Fin.rev i))
  simp only [Fin.revPerm_apply, Fin.rev_rev] at h
  exact h

theorem of_nnreal_lem_492 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hξ : auxDef_1628 S U lam m ξ) (hc : nnrealDef_51 (m + 1) c) (hfc : AuxNs3837 p (aux_sym_10075 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : nnrealDef_51 (m + 1) y) (hfy : AuxNs3837 p (aux_sym_10075 y U)) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (x : AuxNs265 p) :
    aux_sym_6129 (zmodDef_173 S (m + 1) (aux_sym_10075 y U) (fun ω α => Z α ω)) (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) =
      primeDef_70 p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) := by
  by_cases hg : ∃ μ ∈ aux_decl_165 p, aux_sym_4249.AuxNs4096.aux_sym_9676 U μ ≠ 0
  · obtain ⟨μ, hμ, h_step_16997⟩ := hg
    refine of_nnreal_lem_48 S hU hUI ok hξ hc hy (fun i j => ?_) aux_sym_5944 x
    have h := hfy i j μ hμ
    simp only [aux_sym_10075, Pi.smul_apply, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 h_step_16997)
  · push_neg at hg
    have aux_sym_2022 : aux_sym_4249.AuxNs4096.aux_sym_9676 U = 0 := by
      funext μ
      by_cases hμU : μ ∈ U
      · exact hg μ (hUI hμU)
      · simp [aux_sym_4249.AuxNs4096.aux_sym_9676, Set.indicator_of_notMem hμU]
    have hy0 : aux_sym_10075 y U = aux_sym_10075 (0 : Fin (r + 1) → ℕ → ℝ≥0) U := by
      funext i j
      simp [aux_sym_10075, aux_sym_2022]
    rw [hy0]
    exact of_nnreal_lem_48 S hU hUI ok hξ hc ⟨fun _ _ _ _ => le_rfl, fun _ _ _ => rfl⟩
      (fun _ _ => le_rfl) aux_sym_5944 x

end aux_sym_10207.AuxNs829.AuxNs4647
