import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix268

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open scoped Classical

namespace WittSubspaceNs212

variable {F ι : Type} [Field F] {s : ℕ}

def IsWittSubspaceLtPred40 (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem witt_subspace_eq_lem_3446 (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    IsWittSubspaceLtPred40 j a (Fin.castLE j.is_le k) = a k := by
  simp [IsWittSubspaceLtPred40]

theorem inj_prop_lem_32 (j : Fin (s + 1)) :
    Function.Injective (IsWittSubspaceLtPred40 (F := F) j) := by
  intro a b h
  funext k
  rw [← witt_subspace_eq_lem_3446 j a k, ← witt_subspace_eq_lem_3446 j b k, h]

theorem witt_subspace_prop_lem_232 (j : Fin (s + 1)) (k : Fin j) :
    IsWittSubspaceLtPred40 (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [IsWittSubspaceLtPred40, h, Pi.single_apply, Fin.ext_iff]
  · have coeff_ne_zero_of_val_lem : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [IsWittSubspaceLtPred40, h, coeff_ne_zero_of_val_lem]

theorem witt_subspace_eq_of_matrix_lem_30 (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ IsWittSubspaceLtPred40 j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [IsWittSubspaceLtPred40, h]
  · intro k
    rw [witt_subspace_eq_lem_3446]

theorem witt_subspace_eq_of_matrix_lem_76 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    matrixMatrixDef_268 V C j *ᵥ a = V *ᵥ (C *ᵥ IsWittSubspaceLtPred40 j a) := by
  rw [matrixMatrixDef_268, witt_subspace_eq_of_matrix_lem_30, mulVec_mulVec]

theorem witt_subspace_eq_of_matrix_lem_58 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * matrixMatrixDef_268 V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ IsWittSubspaceLtPred40 j a) := by
  rw [← mulVec_mulVec, witt_subspace_eq_of_matrix_lem_76, mulVec_mulVec]

section WittSubspaceNs360
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem witt_subspace_iff_of_fin_place_matrix_lem_4 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ coreArithmeticDef_724 (matrixMatrixDef_268 V C j) Φ ↔
      C *ᵥ IsWittSubspaceLtPred40 j a ∈ coreArithmeticDef_724 V Φ := by
  simp only [coreArithmeticDef_724, Set.mem_ofPred_eq, witt_subspace_eq_of_matrix_lem_58]

theorem witt_subspace_eq_of_matrix_lem_84 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    infPlaceFinPlaceMatrixDef (matrixMatrixDef_268 V C j) a = infPlaceFinPlaceMatrixDef V (C *ᵥ IsWittSubspaceLtPred40 j a) := by
  simp only [infPlaceFinPlaceMatrixDef, witt_subspace_eq_of_matrix_lem_76]

end WittSubspaceNs360

def matrixDef_512 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ IsWittSubspaceLtPred40 j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [IsWittSubspaceLtPred40, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [IsWittSubspaceLtPred40, Pi.smul_apply]
    split_ifs <;> simp

theorem witt_subspace_eq_of_matrix_lem_12 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(matrixDef_512 C j) = fun a => C *ᵥ IsWittSubspaceLtPred40 j a :=
  rfl

theorem witt_subspace_eq_of_matrix_lem_94 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ IsWittSubspaceLtPred40 j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [witt_subspace_prop_lem_232, mulVec_single_one]
  rfl

theorem abs_lt_of_matrix_lem (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ IsWittSubspaceLtPred40 j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ IsWittSubspaceLtPred40 j _ = _
  rw [witt_subspace_eq_of_matrix_lem_94]
  rfl

end WittSubspaceNs212

open WittSubspaceNs212 in
theorem inj_eq_lem_432 : WittSubspaceNs212 := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ IsWittSubspaceLtPred40 j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (inj_prop_lem_32 j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha h_mem_hyp_2074 => ?_⟩, fun k => ?_⟩
  · rw [witt_subspace_eq_of_matrix_lem_76, witt_subspace_eq_of_matrix_lem_76] at h
    exact hinj (hV.1 h)
  · rw [witt_subspace_iff_of_fin_place_matrix_lem_4, witt_subspace_eq_of_matrix_lem_94]
    exact (hC.2 _).1
  · rw [witt_subspace_iff_of_fin_place_matrix_lem_4] at ha
    rw [witt_subspace_eq_of_matrix_lem_84, witt_subspace_eq_of_matrix_lem_84, witt_subspace_eq_of_matrix_lem_94]
    refine (hC.2 _).2 _ ha fun hmem => h_mem_hyp_2074 ?_
    have h' := Submodule.span_mono (R := F) (abs_lt_of_matrix_lem C j k) hmem
    rw [← witt_subspace_eq_of_matrix_lem_12 (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [witt_subspace_eq_of_matrix_lem_84, witt_subspace_eq_of_matrix_lem_94]

end Arithmetic2.FixedDegree
