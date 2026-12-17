import Proofs.NumberField.NumberFieldPlaceMatrix2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open scoped Classical

namespace AuxNs1375

variable {F ι : Type} [Field F] {s : ℕ}

def auxDef_9926 (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem aux_eq_lem_16000 (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    auxDef_9926 j a (Fin.castLE j.is_le k) = a k := by
  simp [auxDef_9926]

theorem aux_injective_lem_67 (j : Fin (s + 1)) :
    Function.Injective (auxDef_9926 (F := F) j) := by
  intro a b h
  funext k
  rw [← aux_eq_lem_16000 j a k, ← aux_eq_lem_16000 j b k, h]

theorem aux_eq_lem_4251 (j : Fin (s + 1)) (k : Fin j) :
    auxDef_9926 (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [auxDef_9926, h, Pi.single_apply, Fin.ext_iff]
  · have aux_sym_8036 : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [auxDef_9926, h, aux_sym_8036]

theorem eq_of_matrix_lem_177 (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ auxDef_9926 j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [auxDef_9926, h]
  · intro k
    rw [aux_eq_lem_16000]

theorem eq_of_number_field_matrix_lem_7 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    matrixDef_315 V C j *ᵥ a = V *ᵥ (C *ᵥ auxDef_9926 j a) := by
  rw [matrixDef_315, eq_of_matrix_lem_177, mulVec_mulVec]

theorem eq_of_number_field_matrix_lem_5 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * matrixDef_315 V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ auxDef_9926 j a) := by
  rw [← mulVec_mulVec, eq_of_number_field_matrix_lem_7, mulVec_mulVec]

section AuxNs2209
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem iff_of_place_matrix_lem_3 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ auxDef_3356 (matrixDef_315 V C j) Φ ↔
      C *ᵥ auxDef_9926 j a ∈ auxDef_3356 V Φ := by
  simp only [auxDef_3356, Set.mem_ofPred_eq, eq_of_number_field_matrix_lem_5]

theorem eq_of_matrix_lem_544 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    placeMatrixISupDef (matrixDef_315 V C j) a = placeMatrixISupDef V (C *ᵥ auxDef_9926 j a) := by
  simp only [placeMatrixISupDef, eq_of_number_field_matrix_lem_7]

end AuxNs2209

def matrixLinearMapRingHomDef_10 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ auxDef_9926 j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [auxDef_9926, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [auxDef_9926, Pi.smul_apply]
    split_ifs <;> simp

theorem eq_of_matrix_lem_74 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(matrixLinearMapRingHomDef_10 C j) = fun a => C *ᵥ auxDef_9926 j a :=
  rfl

theorem eq_of_matrix_lem_620 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ auxDef_9926 j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [aux_eq_lem_4251, mulVec_single_one]
  rfl

theorem lt_of_matrix_lem_4 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ auxDef_9926 j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ auxDef_9926 j _ = _
  rw [eq_of_matrix_lem_620]
  rfl

end AuxNs1375

open AuxNs1375 in
theorem aux_lem_25997 : AuxNs1375 := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ auxDef_9926 j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (aux_injective_lem_67 j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha h_step_26873 => ?_⟩, fun k => ?_⟩
  · rw [eq_of_number_field_matrix_lem_7, eq_of_number_field_matrix_lem_7] at h
    exact hinj (hV.1 h)
  · rw [iff_of_place_matrix_lem_3, eq_of_matrix_lem_620]
    exact (hC.2 _).1
  · rw [iff_of_place_matrix_lem_3] at ha
    rw [eq_of_matrix_lem_544, eq_of_matrix_lem_544, eq_of_matrix_lem_620]
    refine (hC.2 _).2 _ ha fun hmem => h_step_26873 ?_
    have h' := Submodule.span_mono (R := F) (lt_of_matrix_lem_4 C j k) hmem
    rw [← eq_of_matrix_lem_74 (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [eq_of_matrix_lem_544, eq_of_matrix_lem_620]

end aux_sym_5167.AuxNs1036
