module

public import Proofs.Measure.MeasurePolyMatrixEq7
public import Proofs.Polynomial.PolyMatrixFinset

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
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (𝔟.tendsto_nhds_lem_251.comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔟.aux_sym_332]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl

def aux_decl_631 (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)

theorem aux_mono_lem_33 (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) :=
  monotone_nat_of_le_succ fun e => by
    rw [aux_eq_lem_1625 q e, ← eq_of_poly_lem_50 (e' := e + 1) (by simp), ← AuxStruct26.Sub.aux_eq_lem_195]
    exact aux_lem_91 _ (le_of_poly_lem_65 𝔟.sat.mul fun j hj => by simp; omega)

theorem le_of_poly_lem_9 (p : K[X]) (e q : ℕ) : (𝔟.b e).map (polyMatrixCoeffDef_3 p e q) ≤ aux_decl_631 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← eq_of_poly_lem_50 le_rfl q, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact aux_lem_91 _ (le_of_poly_lem_65 𝔟.sat.mul fun j hj => by omega)

theorem aux_eq_lem_8040 (q : ℕ) : aux_sym_6360 (aux_decl_631 𝔟 q) = q * 𝔟.aux_sym_332 := by
  have h := (aux_sym_7861.tendsto_nhds_lem_146 (L := M.Sub (Fin q)) (aux_mono_lem_33 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (tendsto_nhds_lem_13 𝔟 q)
  rw [eq_of_matrix_lem_145 (poly_eq_lem_42 q e) (aux_eq_lem_7542 q e) (𝔟.b (e + q)),
    (AuxNs809.aux_lem_139 𝔟.sat q).comap_eq e _ rfl, add_sub_cancel_right]
  rfl

theorem aux_eq_lem_16079 {q q' : ℕ} (h : q ≤ q') : (aux_decl_631 𝔟 q').map (trunc K q q') = aux_decl_631 𝔟 q := by
  simp only [aux_decl_631, i_sup_eq_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_10539 h]

theorem le_of_poly_lem_25 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (aux_decl_631 𝔟 q).map (polyMatrixCoeffDef_3 (r * X ^ i) q n) ≤ aux_decl_631 𝔟 n := by
  simp only [aux_decl_631, i_sup_eq_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_195, eq_of_poly_lem_76 r hn]
  exact iSup_le fun e => le_of_poly_lem_9 𝔟 _ e n

theorem le_of_poly_lem_79 (r : K[X]) (q : ℕ) : (aux_decl_631 𝔟 q).map (polyMatrixCoeffDef_3 r q q) ≤ aux_decl_631 𝔟 q := by
  simpa using le_of_poly_lem_25 𝔟 r (i := 0) (le_refl q)

theorem aux_eq_lem_14024 (q i : ℕ) : (aux_decl_631 𝔟 (q + i)).aux_sym_254 (polyMatrixCoeffDef_3 (X ^ i) q (q + i)) = aux_decl_631 𝔟 q := by
  refine (aux_eq_lem_4652 (iff_of_matrix_lem_7.1 ?_) ?_).symm
  · simpa using le_of_poly_lem_25 𝔟 1 (le_refl (q + i))
  · have h := eq_of_matrix_lem_145 (poly_eq_lem_42 i q) (aux_eq_lem_7542 i q) (aux_decl_631 𝔟 (q + i))
    rw [aux_eq_lem_16079 𝔟 (Nat.le_add_left i q), aux_eq_lem_8040, aux_eq_lem_8040, Nat.cast_add] at h
    rw [aux_eq_lem_8040]
    linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem aux_eq_lem_10034 (e : ℕ) : (matrixDef_277 g e)⁻¹ = matrixDef_277 g⁻¹ e :=
  Matrix.inv_eq_left_inv (by rw [← eq_of_matrix_lem_552, Matrix.mul_nonsing_inv g hg.isUnit, matrix_eq_lem_212])

theorem aux_eq_lem_1918 {e : ℕ} (A : M.Sub (Fin e)) : A.aux_sym_254 (matrixDef_277 g e) = A.map (matrixDef_277 g⁻¹ e) := by
  rw [eq_of_matrix_det_lem_10 (det_ne_zero_of_matrix_lem_22 hg e), aux_eq_lem_10034 hg]

theorem aux_lem_20330 : AuxStruct302.aux_sym_305 fun e => (𝔟.b e).aux_sym_254 (matrixDef_277 g e) := by
  simp only [aux_eq_lem_1918 hg]
  simpa using 𝔟.sat.aux_sym_1354 (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)⁻¹

def aux_sym_7565 : AuxNs4727 M := ⟨_, aux_lem_20330 𝔟 hg⟩

theorem aux_sym_2515 (q : ℕ) : 𝔟.aux_sym_3864 g q = aux_decl_631 (aux_sym_7565 𝔟 hg) q := rfl

theorem aux_eq_lem_11084 : (aux_sym_7565 𝔟 hg).aux_sym_332 = 𝔟.aux_sym_332 :=
  (aux_iff_lem_2049 fun e => (eq_of_matrix_lem_640 (eq_of_matrix_det_lem_51 (det_ne_zero_of_matrix_lem_22 hg e)) _).symm.trans
    (congrArg aux_sym_6360 (eq_of_matrix_det_lem_43 (det_ne_zero_of_matrix_lem_22 hg e) _))).1

theorem aux_eq_lem_8157 (q : ℕ) : aux_sym_6360 (𝔟.aux_sym_3864 g q) = q * 𝔟.aux_sym_332 := by rw [aux_sym_2515 𝔟 hg, aux_eq_lem_8040, aux_eq_lem_11084]

theorem aux_eq_lem_3824 (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixDef_76 g q e) = (A.aux_sym_254 (matrixDef_277 g e)).map (trunc K q e) := by
  rw [eq_of_matrix_det_lem_10 (det_ne_zero_of_matrix_lem_22 hg e), AuxStruct26.Sub.aux_eq_lem_195, matrixDef_76]

omit hg in
theorem det_eq_lem_28 (e : ℕ) : aux_sym_8762 (aux_sym_1536 g) e * matrixDef_277 g e = g.det ^ (e - 1) • (aux_sym_271 K 1 0 * trunc K 1 e) := by
  rw [of_matrix_lem_360]
  ext _ j
  have h₀ : g 0 0 * -g 0 1 + g 0 1 * g 0 0 = 0 := by ring
  have h₁ : g 1 0 * -g 0 1 + g 1 1 * g 0 0 = g.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [aux_sym_8762, aux_sym_1536, h₀, h₁, Matrix.smul_apply, Matrix.mul_apply, aux_sym_271, trunc]
  rcases eq_or_ne (j : ℕ) 0 with h | h
  · simp [h]
  · simp [h, h.symm]

theorem aux_eq_lem_3651 : (𝔟.aux_sym_3864 g 1).map (aux_sym_271 K 1 0) = 𝔟.aux_sym_347 (aux_sym_1536 g) := by
  rw [AuxNs4727.aux_sym_3864, i_sup_eq_of_matrix_lem]
  refine iSup_congr fun e => ?_
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← eq_of_matrix_lem_555 (hg.isUnit.pow (e - 1)), ← det_eq_lem_28, ← AuxStruct26.Sub.aux_eq_lem_195,
    eq_of_matrix_det_lem_43 (det_ne_zero_of_matrix_lem_22 hg e)]

omit hg in
theorem le_of_matrix_lem_173 {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (aux_sym_3244 fun _ => S).map t ≤ aux_sym_3244 fun _ => S := by
  have h : ∀ n, (aux_sym_3244 fun _ : Fin n => S) = S.pow (Fin n) := fun n =>
    aux_eq_lem_16641 fun x => (aux_iff_lem_857 _ x).trans aux_lem_614.symm
  rw [h, h]
  exact le_of_matrix_lem_94 t S

theorem aux_eq_lem_8431 (S : M.Sub Unit) (q : ℕ) : (AuxNs4727.const S).aux_sym_3864 g q = aux_sym_3244 fun _ => S := by
  refine aux_eq_lem_4652 (iSup_le fun e => ?_) ?_
  · rw [← aux_eq_lem_3824 hg]
    exact le_of_matrix_lem_173 _ S
  · simp [sum_eq_lem_866, aux_eq_lem_8157 _ hg, AuxNs4727.aux_eq_lem_12304]

end AuxNs777
end aux_sym_10033
end aux_sym_4249
