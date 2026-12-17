module

public import Proofs.Matrix.MatrixTendstoNhdsDefs6
public import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

open Matrix Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2498
open AuxStruct26 AuxStruct26.Sub

variable {M N : AuxStruct26.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem eq_of_matrix_lem_137 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    (aux_sym_3327 q U).map p = aux_sym_3327 (p * q) U := by
  rw [aux_sym_3327, apply_sup_eq_sup_comp _ (of_matrix_lem_4 p) (eq_of_matrix_lem_14 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Sub.matrix_eq_lem_286]
  congr 1

theorem aux_sym_8394 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    aux_sym_3327 (fromCols q q') (Sum.elim U U') = aux_sym_3327 q U ⊔ aux_sym_3327 q' U' := by
  rw [aux_sym_3327, ← univ_disjSum_univ, sup_disjSum]; rfl

theorem matrix_eq_lem_307 [DecidableEq κ] (K : κ → M.Sub Unit) :
    aux_sym_3327 (1 : Matrix κ κ ℚ) K = aux_sym_6674 (1 : Matrix κ κ ℚ) K := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => Finset.le_inf fun j _ => ?_
    refine Sub.iff_of_matrix_lem_2.1 ((Sub.matrix_eq_lem_286 _ _ _).le.trans ?_)
    rw [Sub.aux_sym_139.eq_1]
    by_cases h : j = k
    · subst h
      convert (Sub.aux_lem_78 (K j)).le using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    · convert bot_le
      convert matrix_eq_lem_244 (K k) using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, h]
  · refine finset_le_of_matrix_sum_lem (fun j => of fun _ m => (1 : Matrix κ κ ℚ) j m)
      (fun j => of fun m _ => (1 : Matrix κ κ ℚ) m j) ?_ fun j => ?_
    · ext m n; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
    · exact (Sub.aux_sym_139.eq_1 _ _).symm.le.trans
        (Finset.le_sup (f := fun k => Sub.aux_sym_139 (fun m => (1 : Matrix κ κ ℚ) m k) (K k)) (mem_univ j))

theorem eq_of_matrix_lem_580 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (aux_sym_6674 p K).aux_sym_254 q = aux_sym_6674 (p * q) K := by
  rw [aux_sym_6674, apply_inf_eq_inf_comp _ (eq_of_matrix_lem_9 q) (eq_of_matrix_lem_10 q)]
  refine Finset.inf_congr rfl fun k _ => ?_
  exact (Sub.aux_eq_lem_255 _ q (K k)).trans (by congr 1)

theorem eq_of_matrix_lem_493 (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (aux_sym_3327 q U) = aux_sym_3327 q (φ.app Unit ∘ U) := by
  simp [aux_sym_3327, map_finset_sup, Hom.aux_eq_lem_5192, Function.comp_def]

theorem aux_eq_lem_14129 (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (aux_sym_6674 p K) = aux_sym_6674 p (φ.app Unit ∘ K) := by
  simp only [aux_sym_6674, map_finset_inf]
  exact Finset.inf_congr rfl fun k _ => φ.matrix_fld_24 _ _

end aux_sym_4249.AuxNs65.AuxNs2498
