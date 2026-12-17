module
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Matrix.MatrixSubmoduleFinsetIff3
public import Proofs.Polynomial.PolyMatrixFinset12
import Proofs.MvPolynomial.MvpolyPolyMatrix161
import Proofs.Matrix.MatrixSubmoduleEnnrealEq9
import Proofs.Measure.MeasurableMeasureIntegrableLe61

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
namespace AuxNs4932
open AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem aux_le_lem_7575 {U U' h_step_3945 : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ h_step_3945 (i + j)) (e e' n : ℕ) :
    ((aux_sym_3244 fun i : Fin e => U i).aux_decl_828 (aux_sym_3244 fun j : Fin e' => U' j)).map (aux_sym_199 K e e' n) ≤
      aux_sym_3244 fun r : Fin n => h_step_3945 r := by
  refine AuxStruct26.Sub.aux_iff_lem_16.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  have key : ∀ q : Fin e × Fin e', (fun _ : Unit => x q) ∈ (h_step_3945 (q.1 + q.2)).1 := fun q =>
    AuxStruct26.Sub.aux_iff_lem_16.1 (hU _ _) (Submodule.mem_inf.2
      ⟨(aux_iff_lem_857 _ _).1 ((aux_iff_lem_1798.1 hx).1 q.2) q.1, (aux_iff_lem_857 _ _).1 ((aux_iff_lem_1798.1 hx).2 q.1) q.2⟩)
  refine (aux_iff_lem_857 _ _).2 fun r => ?_
  rw [show (fun _ : Unit => aux_sym_47 M.W (aux_sym_199 K e e' n) x r) =
      ∑ q, (if (r : ℕ) = q.1 + q.2 then (1 : K) else 0) • fun _ : Unit => x q from
    funext fun u => by simp only [aux_sym_9294, aux_sym_199, Finset.sum_apply, Pi.smul_apply]]
  exact Submodule.sum_mem _ fun q _ => by split_ifs with hq <;> simp [hq, key q]

theorem aux_lem_25029 {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, AuxStruct26.AuxNs457 𝒰 Unit (A j)) :
    AuxStruct26.AuxNs457 𝒰 J (aux_sym_3244 A) := by
  rw [aux_sym_3244, ← Finset.inf_univ_eq_iInf]
  exact AuxStruct26.AuxNs457.of_finset_lem_2 _ fun j _ => AuxStruct26.AuxNs457.comap _ (hA j)

theorem poly_lt_lem_27 (D : AuxStruct29 M k) (n : ℕ) : D.aux_sym_6066.natDegree + n < n + 2 * D.aux_sym_5734 + 1 := by
  have : D.aux_sym_6066.natDegree ≤ 2 * D.aux_sym_5734 := by
    rw [AuxStruct29.aux_sym_6066, AuxStruct29.aux_sym_5734, Finset.mul_sum]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => AuxNs1672.poly_le_of_matrix_lem_3 _ _ _)
  omega

theorem aux_eq_lem_3112 (D : AuxStruct29 M k) {d n m N : ℕ} (hm : m = min d (2 * D.aux_sym_5734)) (hN : N = n + 2 * D.aux_sym_5734) :
    D.aux_sym_10797 (d + 1) (n + 1) = (D.aux_decl_813 (m + 1) (N + 1)).aux_sym_254 (polyMatrixCoeffDef_3 D.aux_sym_6066 (n + 1) (N + 1)) := by
  subst hm hN
  simp only [AuxStruct29.aux_sym_10797]
  rw [show min (d + 1) (2 * D.aux_sym_5734 + 1) = min d (2 * D.aux_sym_5734) + 1 by omega,
    show n + 1 + 2 * D.aux_sym_5734 = n + 2 * D.aux_sym_5734 + 1 by omega]

private theorem aux_le_lem_6304 (D : AuxStruct29 M k) (v : Fin k) (e : ℕ) :
    D.aux_decl_973 e ≤ (aux_sym_3244 fun j : Fin e => (D.z v).step (D.R v - j)).map (matrixDef_277 (D.g v) e) :=
  iInf_le (fun w => (aux_sym_3244 fun j : Fin e => (D.z w).step (D.R w - j)).map (matrixDef_277 (D.g w) e)) v

private theorem aux_le_lem_10266 (D : AuxStruct29 M k) {a : ℝ} {d : ℕ} (h : D.aux_sym_204 a = d + 1) : a ≤ D.aux_sym_5734 - d := by
  have : ⌈a⌉ ≤ (D.aux_sym_5734 : ℤ) - d := by simp only [AuxStruct29.aux_sym_204] at h; omega
  exact (Int.le_ceil a).trans (by exact_mod_cast this)

private theorem aux_le_lem_10357 (S T : M.Sub Unit) : S ⊓ T ≤ (S.aux_decl_828 T).map (aux_sym_10991 K fun _ : Unit => ((), ())) :=
  AuxStruct26.Sub.aux_iff_lem_16.2 fun u hu => AuxStruct26.Sub.aux_iff_lem_1537.2
    ⟨fun _ => u (), aux_iff_lem_1798.2 ⟨fun _ => (Submodule.mem_inf.1 hu).1, fun _ => (Submodule.mem_inf.1 hu).2⟩, rfl⟩

structure AuxNs1802 (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : AuxStruct29 M k) : Prop where
  prod : AuxNs6627 𝒰 𝒰'
  word : ∀ v a, AuxStruct26.AuxNs457 𝒰 Unit ((D.z v).step a)
  aux_sym_4961 : ∀ v a, AuxStruct26.AuxNs457 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace AuxNs1802
variable {D D' D'' : AuxStruct29 M k} (h : AuxNs1802 𝒰 𝒰' D D' D'')
include h

theorem aux_sym_5734 : D''.aux_sym_5734 = D.aux_sym_5734 + D'.aux_sym_5734 := by simp only [AuxStruct29.aux_sym_5734, h.R, Finset.sum_add_distrib]

theorem aux_sym_6066 : D''.aux_sym_6066 = D.aux_sym_6066 * D'.aux_sym_6066 := by
  simp only [AuxStruct29.aux_sym_6066, h.g', h.g'', h.R, mul_add, pow_add, Finset.prod_mul_distrib]

theorem aux_decl_973 (d d' : ℕ) : ((D.aux_decl_973 (d + 1)).aux_decl_828 (D'.aux_decl_973 (d' + 1))).map (aux_sym_199 K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.aux_decl_973 (d + d' + 1) := by
  refine le_iInf fun v => ?_
  have hU : ∀ i j : ℕ, (D.z v).step ((D.R v : ℝ) - i) ⊓ (D'.z v).step ((D'.R v : ℝ) - j) ≤
      (D''.z v).step ((D''.R v : ℝ) - ((i + j : ℕ) : ℝ)) := fun i j => by
    rw [h.z, h.R]
    exact (aux_sym_6440.aux_le_lem_6193 _ _ _ _).trans_eq (by congr 1; push_cast; ring)
  refine (aux_lem_91 _ (aux_le_lem_10294 (aux_le_lem_6304 D v _) (h.g' ▸ aux_le_lem_6304 D' v _))).trans ?_
  rw [← h.prod.eq_of_matrix_lem_173 (aux_lem_25029 fun j => h.word v _) (aux_lem_25029 fun j => h.aux_sym_4961 v _), aux_eq_lem_195,
    of_matrix_lem_40, ← aux_eq_lem_195, h.g'']
  exact aux_lem_91 _ (aux_le_lem_7575 (U := fun i => (D.z v).step ((D.R v : ℝ) - i))
    (U' := fun j => (D'.z v).step ((D'.R v : ℝ) - j)) (h_step_3945 := fun r => (D''.z v).step ((D''.R v : ℝ) - r)) hU _ _ _)

variable [Infinite K]

theorem aux_decl_813 {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.aux_decl_813 (d + 1) (n + 1)).aux_decl_828 (D'.aux_decl_813 (d' + 1) (n' + 1))).map (aux_sym_199 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.aux_decl_813 (d + d' + 1) (n + n' + 1) := by
  have hW := (D.aux_lem_23312 h.word 0 (d + 1)).2
  have hW' := (D'.aux_lem_23312 h.aux_sym_4961 0 (d' + 1)).2
  simp only [AuxStruct29.aux_decl_813]
  rw [iff_of_matrix_lem_7]
  refine h.prod.i_sup_le_lem_15 (fun i => AuxStruct26.AuxNs457.map _ hW) (fun i => AuxStruct26.AuxNs457.map _ hW') fun i i' => ?_
  rw [← iff_of_matrix_lem_7, ← h.prod.eq_of_matrix_lem_173 hW hW', aux_eq_lem_195,
    of_poly_lem_55 (by simp; omega) (by simp; omega), ← aux_eq_lem_195, ← pow_add]
  exact (aux_lem_91 _ (h.aux_decl_973 d d')).trans (le_iSup_of_le (⟨i + i', by omega⟩ : Fin _) le_rfl)

theorem aux_sym_10797 (d d' n n' : ℕ) :
    ((D.aux_sym_10797 (d + 1) (n + 1)).aux_decl_828 (D'.aux_sym_10797 (d' + 1) (n' + 1))).map (aux_sym_199 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.aux_sym_10797 (d + d' + 1) (n + n' + 1) := by
  have hR := h.aux_sym_5734
  refine le_trans ?_ (D''.aux_mono_lem_143
    (show min d (2 * D.aux_sym_5734) + min d' (2 * D'.aux_sym_5734) + 1 ≤ d + d' + 1 by omega) (n + n' + 1))
  rw [aux_eq_lem_3112 D rfl rfl, aux_eq_lem_3112 D' rfl rfl, aux_eq_lem_3112 D'' (d := min d (2 * D.aux_sym_5734) + min d' (2 * D'.aux_sym_5734))
    (n := n + n') (m := min d (2 * D.aux_sym_5734) + min d' (2 * D'.aux_sym_5734)) (N := n + 2 * D.aux_sym_5734 + (n' + 2 * D'.aux_sym_5734))
    (by omega) (by omega)]
  rw [← iff_of_matrix_lem_7, aux_eq_lem_195, h.aux_sym_6066, ← of_poly_lem_55 (poly_lt_lem_27 D n) (poly_lt_lem_27 D' n'), ← aux_eq_lem_195]
  exact (aux_lem_91 _ ((le_of_matrix_lem_11 _ _ _ _).trans (aux_le_lem_10294 (iff_of_matrix_lem_7.2 le_rfl) (iff_of_matrix_lem_7.2 le_rfl)))).trans
    (h.aux_decl_813 (by omega) (by omega))

theorem aux_sym_347 {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.aux_sym_7152 (d + 1)).aux_sym_347 p ⊓ (D'.aux_sym_7152 (d' + 1)).aux_sym_347 p ≤ (D''.aux_sym_7152 (d + d' + 1)).aux_sym_347 p := by
  rw [D.aux_eq_lem_8791 _ hp, D'.aux_eq_lem_8791 _ hp, D''.aux_eq_lem_8791 _ hp]
  refine (aux_le_lem_10357 _ _).trans ?_
  rw [← h.prod.eq_of_matrix_lem_173 (D.aux_lem_23312 h.word _ _).1 (D'.aux_lem_23312 h.aux_sym_4961 _ _).1, aux_eq_lem_195, ← aux_lem_17340,
    ← aux_eq_lem_195]
  exact aux_lem_91 _ (h.aux_sym_10797 d d' d d')

theorem aux_sym_302 {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.aux_sym_228.aux_sym_347 p).step a ⊓ (D'.aux_sym_228.aux_sym_347 p).step b ≤ (D''.aux_sym_228.aux_sym_347 p).step (a + b) := by
  rw [D.aux_eq_lem_9634, D'.aux_eq_lem_9634]
  rcases h1 : D.aux_sym_204 a with _ | d
  · simp [D.aux_eq_lem_8791 0 hp, D.aux_eq_lem_9561]
  rcases h2 : D'.aux_sym_204 b with _ | d'
  · simp [D'.aux_eq_lem_8791 0 hp, D'.aux_eq_lem_9561]
  have hc : D''.aux_sym_204 ((D''.aux_sym_5734 : ℝ) - d - d') = d + d' + 1 := by
    rw [AuxStruct29.aux_sym_204, show ((D''.aux_sym_5734 : ℝ) - d - d') = (((D''.aux_sym_5734 : ℤ) - d - d' : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine (h.aux_sym_347 hp d d').trans ?_
  rw [← hc, ← D''.aux_eq_lem_9634]
  exact (D''.aux_sym_228.aux_sym_347 p).anti (by rw [h.aux_sym_5734]; push_cast; linarith [aux_le_lem_10266 D h1, aux_le_lem_10266 D' h2])

theorem add {p : K × K} (hp : p ≠ 0) : D''.aux_sym_228.aux_sym_347 p = D.aux_sym_228.aux_sym_347 p ⊞₂ D'.aux_sym_228.aux_sym_347 p := by
  refine (aux_sym_6440.aux_eq_lem_1030 (h.aux_sym_302 hp) (le_of_eq ?_)).symm
  rw [D''.sum_eq_lem_765 hp, D.sum_eq_lem_765 hp, D'.sum_eq_lem_765 hp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [h.z, aux_sym_6440.aux_eq_lem_2289]
end AuxNs1802

end AuxNs4932
end aux_sym_10033
end aux_sym_4249
