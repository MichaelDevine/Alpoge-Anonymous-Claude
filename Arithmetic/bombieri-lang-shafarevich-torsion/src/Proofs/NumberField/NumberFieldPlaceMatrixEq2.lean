import Proofs.NumberField.NumberFieldPlaceMatrix5

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix
open scoped Classical

namespace AuxNs1837

theorem prod_eq_lem_12 {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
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

def auxDef_2267 (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem eq_of_matrix_lem_238 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (matrixDef_28 d B *ᵥ a) 0 = d * a 0 := by
  simp [matrixDef_28, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem eq_of_matrix_lem_143 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (matrixDef_28 d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [matrixDef_28, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem comap_prod_eq_of_place_lem (w : FinitePlace F) :
    placeDef_7 (n + 1) w = ((placeDef_7 1 w).prod (placeDef_7 n w)).comap (auxDef_2267 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem comap_prod_of_place_lem (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    placeMatrixComapDef w (matrixDef_28 d B) =
      ((placeMatrixComapDef w !![d]).prod (placeMatrixComapDef w B)).comap (auxDef_2267 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((matrixDef_28 d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, eq_of_matrix_lem_238, eq_of_matrix_lem_143]
  simp [Matrix.mulVec, dotProduct]

end AuxNs1837

theorem aux_lem_4749 : AuxNs1837 := by
  intro F _ _ n w d B
  unfold placeDef_12
  change (placeDef_7 (n + 1) w).relIndex (placeMatrixComapDef w (matrixDef_28 d B)) =
    (placeDef_7 1 w).relIndex (placeMatrixComapDef w !![d]) * (placeDef_7 n w).relIndex (placeMatrixComapDef w B)
  rw [AuxNs1837.comap_prod_eq_of_place_lem, AuxNs1837.comap_prod_of_place_lem,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (AuxNs1837.auxDef_2267 F n).symm.injective,
    AuxNs1837.prod_eq_lem_12]

end aux_sym_5167.AuxNs1036
