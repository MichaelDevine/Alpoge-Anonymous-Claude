import Proofs.WittSubspace.FixedDegreeDefsFinPlace6

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix
open scoped Classical

namespace WittSubspaceNs288

theorem witt_subspace_eq_lem_378 {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def wittSubspaceDef_200 (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem witt_subspace_eq_of_matrix_lem_38 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (matrixMatrixDef_38 d B *ᵥ a) 0 = d * a 0 := by
  simp [matrixMatrixDef_38, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem witt_subspace_eq_of_matrix_lem_26 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (matrixMatrixDef_38 d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [matrixMatrixDef_38, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem witt_subspace_eq_of_fin_place_lem_14 (w : FinitePlace F) :
    finPlaceDef_6 (n + 1) w = ((finPlaceDef_6 1 w).prod (finPlaceDef_6 n w)).comap (wittSubspaceDef_200 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem witt_subspace_eq_of_fin_place_matrix_lem_2 (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    finPlaceMatrixFinPlaceDef w (matrixMatrixDef_38 d B) =
      ((finPlaceMatrixFinPlaceDef w !![d]).prod (finPlaceMatrixFinPlaceDef w B)).comap (wittSubspaceDef_200 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((matrixMatrixDef_38 d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, witt_subspace_eq_of_matrix_lem_38, witt_subspace_eq_of_matrix_lem_26]
  simp [Matrix.mulVec, dotProduct]

end WittSubspaceNs288

theorem witt_subspace_eq_lem_468 : WittSubspaceNs288 := by
  intro F _ _ n w d B
  unfold infPlaceInfPlaceDef
  change (finPlaceDef_6 (n + 1) w).relIndex (finPlaceMatrixFinPlaceDef w (matrixMatrixDef_38 d B)) =
    (finPlaceDef_6 1 w).relIndex (finPlaceMatrixFinPlaceDef w !![d]) * (finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w B)
  rw [WittSubspaceNs288.witt_subspace_eq_of_fin_place_lem_14, WittSubspaceNs288.witt_subspace_eq_of_fin_place_matrix_lem_2,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (WittSubspaceNs288.wittSubspaceDef_200 F n).symm.injective,
    WittSubspaceNs288.witt_subspace_eq_lem_378]

end Arithmetic2.FixedDegree
