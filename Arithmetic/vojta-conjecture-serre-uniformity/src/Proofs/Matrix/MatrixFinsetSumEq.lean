module

public import Proofs.Matrix.MatrixTendstoNhdsDefs3
public import Proofs.Matrix.MatrixLinearMapRingHom11

@[expose] public section

open Matrix Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2498
open AuxStruct26 AuxStruct26.Sub

variable {M N : AuxStruct26.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem eq_of_matrix_lem_137 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (aux_sym_3327 q U).map p = aux_sym_3327 (p * q) U := by
  unfold aux_sym_3327
  rw [Finset.apply_sup_eq_sup_comp (Sub.map p) (Sub.of_matrix_lem_4 p) (Sub.eq_of_matrix_lem_14 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Sub.aux_eq_lem_195 p _ (U i)

theorem aux_sym_8394 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    aux_sym_3327 (fromCols q q') (Sum.elim U U') = aux_sym_3327 q U ⊔ aux_sym_3327 q' U' := by
  unfold aux_sym_3327
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem matrix_eq_lem_307 [DecidableEq κ] (K : κ → M.Sub Unit) :
    aux_sym_3327 (1 : Matrix κ κ ℚ) K = aux_sym_6674 (1 : Matrix κ κ ℚ) K := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_inf fun k _ => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (fun _ => ∑ m, (1 : Matrix κ κ ℚ) k m • ∑ u, (1 : Matrix κ κ ℚ) m i • x u) ∈ (K k).1
    by_cases h : k = i
    · subst h
      simpa [one_apply] using hx
    · convert (K k).1.zero_mem using 1
      funext
      simp [one_apply, h]
  · refine finset_le_of_matrix_sum_lem (fun k => of fun _ m => (1 : Matrix κ κ ℚ) k m)
      (fun k => of fun m _ => (1 : Matrix κ κ ℚ) m k) ?_
      fun k => Finset.le_sup (f := fun i => Sub.aux_sym_139 (fun m => (1 : Matrix κ κ ℚ) m i) (K i)) (mem_univ k)
    ext k l
    simp [Matrix.sum_apply, mul_apply, one_apply]

theorem eq_of_matrix_lem_580 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (aux_sym_6674 p K).aux_sym_254 q = aux_sym_6674 (p * q) K := by
  unfold aux_sym_6674
  rw [Finset.apply_inf_eq_inf_comp (Sub.aux_sym_254 q) (Sub.eq_of_matrix_lem_9 q) (Sub.eq_of_matrix_lem_10 q)]
  refine Finset.inf_congr rfl fun i _ => ?_
  exact Sub.aux_eq_lem_255 _ q (K i)

theorem eq_of_matrix_lem_493 (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (aux_sym_3327 q U) = aux_sym_3327 q (φ.app Unit ∘ U) := by
  unfold aux_sym_3327
  rw [map_finset_sup]
  exact Finset.sup_congr rfl fun i _ => φ.aux_sym_2216 _ _

theorem aux_eq_lem_14129 (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (aux_sym_6674 p K) = aux_sym_6674 p (φ.app Unit ∘ K) := by
  unfold aux_sym_6674
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun i _ => φ.matrix_fld_24 _ _

end aux_sym_4249.AuxNs65.AuxNs2498
