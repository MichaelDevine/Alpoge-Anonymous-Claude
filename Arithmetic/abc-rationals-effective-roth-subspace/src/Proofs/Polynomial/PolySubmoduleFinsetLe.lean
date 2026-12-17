module

public import Proofs.Measure.MeasureIntegrableIntegralLe2
public import Proofs.Matrix.MatrixFinsetComapIff
public import Proofs.Polynomial.PolyMatrixFinset4
import Proofs.MvPolynomial.MvpolyPolyMatrix81
import Proofs.Matrix.MatrixEnnrealNnrealEq2
import Proofs.Measure.MeasureIntegrableIntegralLe20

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
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := aux_iff_lem_1798.1 hx
  refine (aux_iff_lem_857 _ _).2 fun r => ?_
  have sum : (fun _ : Unit => aux_sym_47 M.W (aux_sym_199 K e e' n) x r) = ∑ q, aux_sym_199 K e e' n r q • fun _ : Unit => x q := by
    funext u
    simp [aux_sym_9294]
  rw [sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [aux_sym_199]
  split_ifs with hr
  · rw [one_smul, hr]
    exact hU _ _ ⟨(aux_iff_lem_857 _ _).1 (col q.2) q.1, (aux_iff_lem_857 _ _).1 (row q.1) q.2⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem aux_lem_25029 {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, AuxStruct26.AuxNs457 𝒰 Unit (A j)) :
    AuxStruct26.AuxNs457 𝒰 J (aux_sym_3244 A) := by
  rw [aux_sym_3244, ← Finset.inf_univ_eq_iInf]
  exact AuxStruct26.AuxNs457.of_finset_lem_2 _ fun j _ => (hA j).comap _

theorem poly_lt_lem_27 (D : AuxStruct29 M k) (n : ℕ) : D.aux_sym_6066.natDegree + n < n + 2 * D.aux_sym_5734 + 1 := by
  have deg : D.aux_sym_6066.natDegree ≤ ∑ v, 2 * D.R v :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => AuxNs1672.poly_le_of_matrix_lem_3 _ _ _)
  rw [← Finset.mul_sum, ← AuxStruct29.aux_sym_5734] at deg
  omega

theorem aux_eq_lem_3112 (D : AuxStruct29 M k) {d n m N : ℕ} (hm : m = min d (2 * D.aux_sym_5734)) (hN : N = n + 2 * D.aux_sym_5734) :
    D.aux_sym_10797 (d + 1) (n + 1) = (D.aux_decl_813 (m + 1) (N + 1)).aux_sym_254 (polyMatrixCoeffDef_3 D.aux_sym_6066 (n + 1) (N + 1)) := by
  rw [hm, hN, AuxStruct29.aux_sym_10797, Nat.add_min_add_right, add_right_comm n 1]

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
  simp only [AuxStruct29.aux_sym_6066, h.R, h.g', h.g'', mul_add, pow_add, Finset.prod_mul_distrib]

theorem aux_decl_973 (d d' : ℕ) : ((D.aux_decl_973 (d + 1)).aux_decl_828 (D'.aux_decl_973 (d' + 1))).map (aux_sym_199 K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.aux_decl_973 (d + d' + 1) := by
  refine le_iInf (α := M.Sub _) fun v => ?_
  refine (aux_lem_91 _ (aux_le_lem_10294 (iInf_le (α := M.Sub _) _ v) (iInf_le (α := M.Sub _) _ v))).trans ?_
  rw [← h.prod.eq_of_matrix_lem_173 (aux_lem_25029 fun _ => h.word v _) (aux_lem_25029 fun _ => h.aux_sym_4961 v _), aux_eq_lem_195, h.g', h.g'',
    of_matrix_lem_40, ← aux_eq_lem_195]
  refine aux_lem_91 _ (aux_le_lem_7575 (U := fun i => (D.z v).step (D.R v - i))
    (U' := fun j => (D'.z v).step (D'.R v - j)) (h_step_3945 := fun r => (D''.z v).step (D''.R v - r)) (fun i j => ?_) ..)
  rw [h.z, h.R]
  exact (aux_sym_6440.aux_le_lem_6193 ..).trans_eq (congrArg _ (by push_cast; ring))

variable [Infinite K]

theorem aux_decl_813 {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.aux_decl_813 (d + 1) (n + 1)).aux_decl_828 (D'.aux_decl_813 (d' + 1) (n' + 1))).map (aux_sym_199 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.aux_decl_813 (d + d' + 1) (n + n' + 1) := by
  have word := (D.aux_lem_23312 h.word 0 (d + 1)).2
  have aux_sym_4961 := (D'.aux_lem_23312 h.aux_sym_4961 0 (d' + 1)).2
  refine iff_of_matrix_lem_7.2 (h.prod.i_sup_le_lem_15 (fun _ => word.map _) (fun _ => aux_sym_4961.map _) fun i j => ?_)
  rw [← iff_of_matrix_lem_7, ← h.prod.eq_of_matrix_lem_173 word aux_sym_4961, aux_eq_lem_195,
    of_poly_lem_55 (by rw [natDegree_X_pow]; omega) (by rw [natDegree_X_pow]; omega), ← aux_eq_lem_195, ← pow_add]
  exact (aux_lem_91 _ (h.aux_decl_973 d d')).trans (le_iSup_of_le (α := M.Sub _) ⟨i + j, by omega⟩ le_rfl)

theorem aux_sym_10797 (d d' n n' : ℕ) :
    ((D.aux_sym_10797 (d + 1) (n + 1)).aux_decl_828 (D'.aux_sym_10797 (d' + 1) (n' + 1))).map (aux_sym_199 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.aux_sym_10797 (d + d' + 1) (n + n' + 1) := by
  have aux_sym_5734 := h.aux_sym_5734
  have le : min d (2 * D.aux_sym_5734) + min d' (2 * D'.aux_sym_5734) + 1 ≤ d + d' + 1 := by omega
  refine le_trans ?_ (D''.aux_mono_lem_143 le _)
  rw [aux_eq_lem_3112 D rfl rfl, aux_eq_lem_3112 D' rfl rfl,
    aux_eq_lem_3112 D'' (m := min d (2 * D.aux_sym_5734) + min d' (2 * D'.aux_sym_5734)) (N := n + 2 * D.aux_sym_5734 + (n' + 2 * D'.aux_sym_5734)) (by omega)
      (by omega), iff_of_matrix_lem_7, aux_eq_lem_255, h.aux_sym_6066, ← of_poly_lem_55 (poly_lt_lem_27 D n) (poly_lt_lem_27 D' n'), ← aux_eq_lem_255]
  exact (le_of_matrix_lem_140 ..).trans (aux_lem_427 _ (iff_of_matrix_lem_7.1 (h.aux_decl_813 (by omega) (by omega))))

theorem aux_sym_347 {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.aux_sym_7152 (d + 1)).aux_sym_347 p ⊓ (D'.aux_sym_7152 (d' + 1)).aux_sym_347 p ≤ (D''.aux_sym_7152 (d + d' + 1)).aux_sym_347 p := by
  rw [D.aux_eq_lem_8791 _ hp, D'.aux_eq_lem_8791 _ hp, D''.aux_eq_lem_8791 _ hp]
  refine le_trans ?_ (aux_lem_91 _ (h.aux_sym_10797 d d' d d'))
  rw [aux_eq_lem_195, aux_lem_17340, ← aux_eq_lem_195,
    h.prod.eq_of_matrix_lem_173 (D.aux_lem_23312 h.word _ _).1 (D'.aux_lem_23312 h.aux_sym_4961 _ _).1]
  exact fun y hy => aux_iff_lem_1537.2 ⟨fun _ => y (), aux_iff_lem_1798.2 ⟨fun _ => hy.1, fun _ => hy.2⟩, rfl⟩

theorem aux_sym_302 {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.aux_sym_228.aux_sym_347 p).step a ⊓ (D'.aux_sym_228.aux_sym_347 p).step b ≤ (D''.aux_sym_228.aux_sym_347 p).step (a + b) := by
  have bot : ∀ E : AuxStruct29 M k, (E.aux_sym_7152 0).aux_sym_347 p = ⊥ := fun E => by rw [E.aux_eq_lem_8791 _ hp, E.aux_eq_lem_9561, AuxStruct26.Sub.eq_of_matrix_lem_14]
  simp only [AuxStruct29.aux_eq_lem_9634]
  rcases ha : D.aux_sym_204 a with _ | d
  · exact inf_le_left.trans ((bot D).trans_le bot_le)
  rcases hb : D'.aux_sym_204 b with _ | d'
  · exact inf_le_right.trans ((bot D').trans_le bot_le)
  refine (h.aux_sym_347 hp d d').trans (AuxNs4727.aux_le_lem_53 (D''.aux_mono_lem_143 ?_) p)
  have ceil := Int.ceil_add_le a b
  have aux_sym_5734 := h.aux_sym_5734
  simp only [AuxStruct29.aux_sym_204] at ha hb ⊢
  omega

theorem add {p : K × K} (hp : p ≠ 0) : D''.aux_sym_228.aux_sym_347 p = D.aux_sym_228.aux_sym_347 p ⊞₂ D'.aux_sym_228.aux_sym_347 p :=
  (aux_sym_6440.aux_eq_lem_1030 (h.aux_sym_302 hp) (by
    simp only [AuxStruct29.sum_eq_lem_765 _ hp, h.z, aux_sym_6440.aux_eq_lem_2289, Finset.sum_add_distrib, le_refl])).symm
end AuxNs1802

end AuxNs4932
end aux_sym_10033
end aux_sym_4249
