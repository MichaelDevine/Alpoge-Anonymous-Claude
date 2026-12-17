module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureMatrixDetLe7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field.AuxNs4978.AuxNs1161.AuxNs3653.AuxNs3297
open aux_sym_4249

namespace GaloisNumberFieldNs128

def auxDef_5628 (κ D J : Type) : (κ × D) × J ≃ (κ × J) × D where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section h_step_22916
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L)

theorem aux_eq_lem_5336 {κ ι : Type} (f : κ → ι) : aux_decl_305 b (aux_sym_10991 L f) = aux_sym_10991 ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [aux_decl_305, aux_sym_10991, hi, hc]

theorem aux_eq_lem_1441 (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : aux_sym_2775 R e = aux_sym_10991 R e.symm := by
  ext k i
  unfold aux_sym_2775 aux_sym_10991
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end h_step_22916

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem eq_of_matrix_finset_lem_4 {ι κ J : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (s : Finset J)
    (X : J → h.A.M.Sub κ) : (s.inf X).aux_sym_254 t = s.inf fun j => (X j).aux_sym_254 t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.inf_insert, Finset.inf_insert, AuxStruct26.Sub.eq_of_matrix_lem_9, ih]

theorem aux_eq_lem_4852 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ) :
    h.e (κ × J) (AuxStruct26.Sub.aux_decl_151 A) = aux_sym_279.aux_decl_290 (auxDef_5628 κ h.D J) (AuxStruct26.Sub.aux_decl_151 fun j => h.e κ (A j)) := by
  have aux_sym_1270 : aux_sym_10991 ℚ ⇑(auxDef_5628 κ h.D J).symm * aux_sym_10991 ℚ ⇑(auxDef_5628 κ h.D J) = 1 := by
    rw [aux_eq_lem_16193, show (⇑(auxDef_5628 κ h.D J) ∘ ⇑(auxDef_5628 κ h.D J).symm) = id from
      funext (auxDef_5628 κ h.D J).apply_symm_apply, aux_eq_lem_6557]
  have hst : aux_sym_10991 ℚ ⇑(auxDef_5628 κ h.D J) * aux_sym_10991 ℚ ⇑(auxDef_5628 κ h.D J).symm = 1 := by
    rw [aux_eq_lem_16193, show (⇑(auxDef_5628 κ h.D J).symm ∘ ⇑(auxDef_5628 κ h.D J)) = id from
      funext (auxDef_5628 κ h.D J).symm_apply_apply, aux_eq_lem_6557]
  show _ = AuxStruct26.Sub.map (aux_sym_2775 ℚ (auxDef_5628 κ h.D J)) (AuxStruct26.Sub.aux_decl_151 fun j => h.e κ (A j))
  rw [AuxStruct26.Sub.aux_eq_lem_78 A, map_finset_inf, aux_eq_lem_1441, AuxStruct26.Sub.eq_of_matrix_lem_882 aux_sym_1270 hst,
    AuxStruct26.Sub.aux_eq_lem_78 (fun j => h.e κ (A j)), eq_of_matrix_finset_lem_4]
  refine Finset.inf_congr rfl fun j _ => ?_
  show h.e (κ × J) ((A j).aux_sym_254 (aux_sym_10991 L fun i => (i, j))) = _
  rw [h.matrix_fld_15, aux_eq_lem_5336, AuxStruct26.Sub.aux_eq_lem_255, aux_eq_lem_16193]
  rfl

end GaloisNumberFieldNs128

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_31152 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.AuxNs457 (A j)) : h.W.AuxNs457 (AuxStruct26.Sub.aux_decl_151 A) :=
  AuxStruct26.AuxNs457.aux_decl_151 hA

theorem sum_eq_lem_673 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.AuxNs457 (A j)) : h.auxDef_6549 (AuxStruct26.Sub.aux_decl_151 A) = ∑ j, h.auxDef_6549 (A j) := by
  have hw : ∀ j, h.A.AuxNs457 (h.e κ (A j)) := fun j => h.aux_sym_10175 (A j) (hA j)
  unfold Ext.auxDef_6549
  rw [GaloisNumberFieldNs128.aux_eq_lem_4852 h.toExt A, h.deg.reindex _ _ (AuxStruct26.AuxNs457.aux_decl_151 hw), h.deg.sum_eq_lem_175 hw, Finset.sum_div]

end aux_sym_9833.Field.AuxNs4978.AuxNs1161.AuxNs3653.AuxNs3297
