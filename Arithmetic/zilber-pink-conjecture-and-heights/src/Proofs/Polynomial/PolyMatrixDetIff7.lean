module
public import Proofs.Measure.MeasurePolySubmoduleLe
public import Proofs.Polynomial.PolyMatrixFinset9

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs777
open AuxStruct26.Sub aux_sym_3844
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (𝔟 : AuxNs4727 M)

theorem aux_iff_lem_2049 {N : aux_sym_3844.{0} K} {𝔞 : AuxNs4727 N} {𝔟 : AuxNs4727 M} (h : ∀ e, aux_sym_6360 (𝔞.b e) = aux_sym_6360 (𝔟.b e)) :
    𝔞.aux_sym_332 = 𝔟.aux_sym_332 ∧ (𝔞.AuxNs586 ↔ 𝔟.AuxNs586) ∧ 𝔞.aux_sym_92 = 𝔟.aux_sym_92 := by
  simp only [AuxNs4727.AuxNs586, AuxNs4727.aux_sym_92, AuxNs4727.aux_sym_332, h, and_self]

theorem tendsto_nhds_lem_13 (q : ℕ) : Tendsto (fun e => aux_sym_6360 (𝔟.b (e + q)) - aux_sym_6360 (𝔟.b e)) atTop (𝓝 (q * 𝔟.aux_sym_332)) := by
  have h := tendsto_finsetSum (Finset.range q) fun i _ => 𝔟.tendsto_nhds_lem_251.comp (Filter.tendsto_add_atTop_nat i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h.congr fun e => Finset.sum_range_sub (fun i => aux_sym_6360 (𝔟.b (e + i))) q

def aux_decl_631 (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)
theorem aux_mono_lem_33 (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) := by
  intro e e' h
  have hp : (1 : K[X]).natDegree + e ≤ e' := by simpa using h
  calc (𝔟.b e).map (trunc K q e) = ((𝔟.b e).map (polyMatrixCoeffDef_3 1 e e')).map (trunc K q e') := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, eq_of_poly_lem_50 hp, aux_eq_lem_1625]
    _ ≤ _ := AuxStruct26.Sub.aux_lem_91 _ (le_of_poly_lem_65 (aux_lem_21086 𝔟.sat) fun j hj => by simp; omega)
theorem le_of_poly_lem_9 (p : K[X]) (e q : ℕ) : (𝔟.b e).map (polyMatrixCoeffDef_3 p e q) ≤ aux_decl_631 𝔟 q := by
  rw [← eq_of_poly_lem_50 (le_refl (p.natDegree + e)) q, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact (AuxStruct26.Sub.aux_lem_91 _ (le_of_poly_lem_65 (aux_lem_21086 𝔟.sat) fun j hj => by omega)).trans
    (le_iSup (fun e => (𝔟.b e).map (trunc K q e)) _)

theorem aux_eq_lem_8040 (q : ℕ) : aux_sym_6360 (aux_decl_631 𝔟 q) = q * 𝔟.aux_sym_332 := by
  have h := (aux_sym_7861.tendsto_nhds_lem_146 (aux_mono_lem_33 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique h ((tendsto_nhds_lem_13 𝔟 q).congr fun e => ?_)
  rw [eq_of_matrix_lem_145 (poly_eq_lem_42 q e) (aux_eq_lem_7542 q e) (𝔟.b (e + q)),
    (AuxNs809.aux_lem_139 𝔟.sat q).comap_eq e _ rfl]
  exact add_sub_cancel_right _ _
theorem aux_eq_lem_16079 {q q' : ℕ} (h : q ≤ q') : (aux_decl_631 𝔟 q').map (trunc K q q') = aux_decl_631 𝔟 q := by
  simp only [aux_decl_631, aux_sym_3844.i_sup_eq_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_10539 h]
theorem le_of_poly_lem_25 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (aux_decl_631 𝔟 q).map (polyMatrixCoeffDef_3 (r * X ^ i) q n) ≤ aux_decl_631 𝔟 n := by
  simp only [aux_decl_631, aux_sym_3844.i_sup_eq_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_195, eq_of_poly_lem_76 r hn]
  exact iSup_le fun e => le_of_poly_lem_9 𝔟 _ e n
theorem le_of_poly_lem_79 (r : K[X]) (q : ℕ) : (aux_decl_631 𝔟 q).map (polyMatrixCoeffDef_3 r q q) ≤ aux_decl_631 𝔟 q := by
  simpa using le_of_poly_lem_25 𝔟 r (i := 0) (q := q) (n := q) (by omega)

theorem aux_eq_lem_14024 (q i : ℕ) : (aux_decl_631 𝔟 (q + i)).aux_sym_254 (polyMatrixCoeffDef_3 (X ^ i) q (q + i)) = aux_decl_631 𝔟 q := by
  have hle : aux_decl_631 𝔟 q ≤ (aux_decl_631 𝔟 (q + i)).aux_sym_254 (polyMatrixCoeffDef_3 (X ^ i) q (q + i)) :=
    AuxStruct26.Sub.iff_of_matrix_lem_7.1 (by simpa using le_of_poly_lem_25 𝔟 1 (i := i) (q := q) le_rfl)
  refine (aux_eq_lem_4652 hle ?_).symm
  have h := eq_of_matrix_lem_145 (poly_eq_lem_42 i q) (aux_eq_lem_7542 i q) (aux_decl_631 𝔟 (q + i))
  rw [aux_eq_lem_16079 𝔟 (Nat.le_add_left i q)] at h
  push_cast [aux_eq_lem_8040] at h ⊢
  linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem aux_eq_lem_10034 (e : ℕ) : (matrixDef_277 g e)⁻¹ = matrixDef_277 g⁻¹ e :=
  Matrix.inv_eq_left_inv <| by
    rw [← eq_of_matrix_lem_552, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), matrix_eq_lem_212]
theorem aux_eq_lem_1918 {e : ℕ} (A : M.Sub (Fin e)) : A.aux_sym_254 (matrixDef_277 g e) = A.map (matrixDef_277 g⁻¹ e) := by
  rw [eq_of_matrix_det_lem_10 (det_ne_zero_of_matrix_lem_22 hg e), aux_eq_lem_10034 hg]
theorem aux_lem_20330 : AuxStruct302.aux_sym_305 fun e => (𝔟.b e).aux_sym_254 (matrixDef_277 g e) := by
  simp only [aux_eq_lem_1918 hg]
  exact 𝔟.sat.aux_sym_1354 (Matrix.GeneralLinearGroup.mkOfDetNeZero g⁻¹ (by simpa using hg))

def aux_sym_7565 : AuxNs4727 M := ⟨_, aux_lem_20330 𝔟 hg⟩
theorem aux_sym_2515 (q : ℕ) : 𝔟.aux_sym_3864 g q = aux_decl_631 (aux_sym_7565 𝔟 hg) q := rfl
private theorem aux_eq_lem_11293 (e : ℕ) : aux_sym_6360 ((aux_sym_7565 𝔟 hg).b e) = aux_sym_6360 (𝔟.b e) := by
  rw [show (aux_sym_7565 𝔟 hg).b e = _ from aux_eq_lem_1918 hg (𝔟.b e)]
  exact eq_of_matrix_lem_640 (eq_of_matrix_det_lem_51 (det_ne_zero_of_matrix_lem_22 (by simpa using hg) e)) _
theorem aux_eq_lem_11084 : (aux_sym_7565 𝔟 hg).aux_sym_332 = 𝔟.aux_sym_332 := (aux_iff_lem_2049 (aux_eq_lem_11293 𝔟 hg)).1
theorem aux_eq_lem_8157 (q : ℕ) : aux_sym_6360 (𝔟.aux_sym_3864 g q) = q * 𝔟.aux_sym_332 := by
  rw [aux_sym_2515 𝔟 hg, aux_eq_lem_8040, aux_eq_lem_11084]
theorem aux_eq_lem_3824 (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixDef_76 g q e) = (A.aux_sym_254 (matrixDef_277 g e)).map (trunc K q e) := by
  rw [aux_eq_lem_1918 hg, AuxStruct26.Sub.aux_eq_lem_195, ← aux_eq_lem_10034 hg]
  rfl
omit hg in
private theorem det_eq_lem_42 (c : K) (e : ℕ) :
    aux_sym_8762 (c • aux_sym_1536 g) e * matrixDef_277 g e = (c * g.det) ^ (e - 1) • (aux_sym_271 K 1 0 * trunc K 1 e) := by
  rw [of_matrix_lem_360]
  ext _ i
  rcases i with ⟨_ | i, hi⟩ <;> simp [aux_sym_8762, aux_sym_271, trunc, Matrix.mul_apply, aux_sym_1536, Matrix.det_fin_two]
  · ring
  · left
    ring
omit hg in
theorem det_eq_lem_28 (e : ℕ) : aux_sym_8762 (aux_sym_1536 g) e * matrixDef_277 g e = g.det ^ (e - 1) • (aux_sym_271 K 1 0 * trunc K 1 e) := by
  simpa using det_eq_lem_42 (g := g) 1 e
theorem aux_eq_lem_3651 : (𝔟.aux_sym_3864 g 1).map (aux_sym_271 K 1 0) = 𝔟.aux_sym_347 (aux_sym_1536 g) := by
  rw [← 𝔟.aux_eq_lem_6979 _ (inv_ne_zero hg)]
  simp only [AuxNs4727.aux_sym_3864, AuxNs4727.aux_sym_347, aux_sym_3844.i_sup_eq_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_1918 hg]
  refine iSup_congr fun e => congrArg (fun t => (𝔟.b e).map t) ?_
  have h := det_eq_lem_42 (g := g) g.det⁻¹ e
  rw [inv_mul_cancel₀ hg, one_pow, one_smul] at h
  rw [← aux_eq_lem_10034 hg, ← Matrix.mul_assoc, ← h,
    Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 hg e))]
omit hg in
theorem le_of_matrix_lem_173 {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (aux_sym_3244 fun _ => S).map t ≤ aux_sym_3244 fun _ => S := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  refine (aux_iff_lem_857 _ _).2 fun j => ?_
  convert Submodule.sum_mem (t := .univ) _ fun i _ =>
    Submodule.smul_mem _ (t j i) ((aux_iff_lem_857 _ _).1 hx i) using 1
  ext
  simp [aux_sym_9294]
theorem aux_eq_lem_8431 (S : M.Sub Unit) (q : ℕ) : (AuxNs4727.const S).aux_sym_3864 g q = aux_sym_3244 fun _ => S := by
  have hle : (AuxNs4727.const S).aux_sym_3864 g q ≤ aux_sym_3244 fun _ => S := iSup_le fun e =>
    (AuxStruct26.Sub.aux_lem_91 _ (by rw [aux_eq_lem_1918 hg]; exact le_of_matrix_lem_173 _ _)).trans (le_of_matrix_lem_173 _ _)
  refine aux_eq_lem_4652 hle ?_
  simp [aux_eq_lem_8157 _ hg, sum_eq_lem_866, AuxNs4727.aux_eq_lem_12304]

end AuxNs777
end aux_sym_10033
end aux_sym_4249
