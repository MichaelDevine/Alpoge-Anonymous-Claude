module

public import Proofs.Measure.MeasureMatrixFilterEq3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs1952
open AuxStruct26 AuxStruct26.Sub aux_sym_3844 aux_sym_10020
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (C : M.AuxNs3039)

def aux_sym_6678 (Y : Fin C.n → M.Sub ι) : C.aux_sym_8744.Sub ι := AuxStruct328.aux_sym_81 C.aux_le_lem_2759 (aux_ne_lem_71 _ _) (aux_sym_7739 Y)

theorem aux_eq_lem_10593 {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (aux_sym_6678 C Y) = aux_sym_7739 Y :=
  (AuxStruct328.aux_eq_lem_4415 _).trans (by
    rw [aux_eq_lem_14673, aux_eq_lem_14673, inf_eq_left.2 (aux_le_lem_9841 ha), sup_eq_left.2 (aux_le_lem_9841 hb)])

theorem of_matrix_lem_153 (t : Matrix κ ι R) (X : C.aux_sym_8744.Sub ι) : lift C (X.map t) =
    (lift C X).map (aux_sym_2441 _ t) ⊔ aux_sym_7739 fun j : Fin C.n => (C.c j.succ).pow κ :=
  (aux_lem_116 t X).trans (congrArg _ (aux_eq_lem_14673 _))

theorem of_matrix_lem_248 (t : Matrix κ ι R) (X : C.aux_sym_8744.Sub κ) : lift C (X.aux_sym_254 t) =
    (lift C X).aux_sym_254 (aux_sym_2441 _ t) ⊓ aux_sym_7739 fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (of_matrix_lem_263 t X).trans (congrArg _ (aux_eq_lem_14673 _))

abbrev aux_decl_444 (j : Fin C.n) : aux_sym_3844.{u} R := M.auxDef_626 _ _ (aux_lem_13978 C j)

def auxDef_11430 (S : ∀ j, (aux_decl_444 C j).Sub ι) : C.aux_sym_8744.Sub ι := aux_sym_6678 C fun j => aux_sym_325 (S j)

theorem aux_eq_lem_13424 (S : ∀ j, (aux_decl_444 C j).Sub ι) : lift C (auxDef_11430 C S) = aux_sym_7739 fun j => aux_sym_325 (S j) :=
  aux_eq_lem_10593 C (fun j => aux_le_lem_5877 (S j)) fun j => aux_le_lem_5062 (S j)

theorem aux_eq_lem_8253 (S T : ∀ j, (aux_decl_444 C j).Sub ι) : auxDef_11430 C (S ⊓ T) = auxDef_11430 C S ⊓ auxDef_11430 C T :=
  aux_eq_lem_64 (by simp only [aux_lem_275, aux_eq_lem_13424, Pi.inf_apply, aux_eq_lem_12681, aux_eq_lem_5223])

theorem aux_eq_lem_10638 (S T : ∀ j, (aux_decl_444 C j).Sub ι) : auxDef_11430 C (S ⊔ T) = auxDef_11430 C S ⊔ auxDef_11430 C T :=
  aux_eq_lem_64 (by simp only [aux_eq_lem_137, aux_eq_lem_13424, Pi.sup_apply, aux_eq_lem_13751, aux_eq_lem_7472])

theorem aux_eq_lem_6496 : auxDef_11430 C (⊤ : ∀ j, (aux_decl_444 C j).Sub ι) = ⊤ :=
  aux_eq_lem_64 (by simp only [aux_lem_232, aux_eq_lem_13424, Pi.top_apply, aux_eq_lem_7394])

theorem aux_eq_lem_8668 : auxDef_11430 C (⊥ : ∀ j, (aux_decl_444 C j).Sub ι) = ⊥ :=
  aux_eq_lem_64 (by simp only [aux_eq_lem_192, aux_eq_lem_13424, Pi.bot_apply, aux_eq_lem_9106])

theorem eq_of_matrix_lem_97 (t : Matrix κ ι R) (S : ∀ j, (aux_decl_444 C j).Sub ι) :
    auxDef_11430 C (fun j => (S j).map t) = (auxDef_11430 C S).map t :=
  aux_eq_lem_64 (by simp only [of_matrix_lem_153, aux_eq_lem_13424, aux_lem_9703, aux_eq_lem_7472, of_matrix_lem_213])

theorem eq_of_matrix_lem_163 (t : Matrix κ ι R) (S : ∀ j, (aux_decl_444 C j).Sub κ) :
    auxDef_11430 C (fun j => (S j).aux_sym_254 t) = (auxDef_11430 C S).aux_sym_254 t :=
  aux_eq_lem_64 (by simp only [of_matrix_lem_248, aux_eq_lem_13424, aux_eq_lem_4905, aux_eq_lem_5223, of_matrix_lem_12])

theorem sum_eq_lem_70 (S : ∀ j, (aux_decl_444 C j).Sub ι) : aux_sym_6360 (auxDef_11430 C S) = ∑ j, aux_sym_6360 (S j) := by
  simp only [sum_eq_lem_851 C (aux_eq_lem_13424 C S), aux_sym_8092]

theorem aux_eq_lem_4666 (S : M.Sub ι) : auxDef_11430 C (fun j => auxDef_14174 (aux_lem_13978 C j) ι S) = C.auxDef_13070 ι S :=
  aux_eq_lem_64 (by simp only [aux_eq_lem_13424, aux_eq_lem_10935, aux_eq_lem_11906]; rfl)

theorem eq_of_matrix_comap_lem {J : Type} {P : J → AuxStruct26.{u} R} {N : AuxStruct26.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T) (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S, ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.aux_sym_254 t (S j)) = (ψ κ S).aux_sym_254 t) :
    ∃ φ : (AuxStruct26.aux_decl_151 P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (submoduleLinearMapComapDef_3 S) = ψ ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => ψ ι (auxDef_8670 A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_,
    fun t A => ?_⟩, fun ι _ S => congrArg (ψ ι) (aux_eq_lem_2973 S)⟩
  · rw [← sup, ← aux_eq_lem_7597 A, ← aux_eq_lem_7597 B, ← aux_eq_lem_9237]; simp only [aux_eq_lem_2973]
  · dsimp only
    rw [← inf, ← aux_eq_lem_7597 A, ← aux_eq_lem_7597 B, ← aux_eq_lem_10084]; simp only [aux_eq_lem_2973]
  · dsimp only
    rw [← aux_eq_lem_5286, aux_eq_lem_2973, top]
  · dsimp only
    rw [← aux_eq_lem_5646, aux_eq_lem_2973, bot]
  · change ψ _ (auxDef_8670 (A.map t)) = (ψ _ (auxDef_8670 A)).map t
    rw [← map, ← aux_eq_lem_7597 A, ← eq_of_matrix_lem_442]; simp only [aux_eq_lem_2973]
  · change ψ _ (auxDef_8670 (A.aux_sym_254 t)) = (ψ _ (auxDef_8670 A)).aux_sym_254 t
    rw [← comap, ← aux_eq_lem_7597 A, ← eq_of_matrix_lem_751]; simp only [aux_eq_lem_2973]

theorem sum_eq_lem_201 {J : Type} [Fintype J] {P : J → aux_sym_3844.{u} R} (A : (aux_sym_3844.aux_decl_151 P).Sub ι) :
    aux_sym_6360 A = ∑ j, aux_sym_6360 (M := P j) (auxDef_8670 A j) := by
  have bot : auxDef_8670 (N := fun j => (P j).toAuxStruct26) (⊥ : (aux_sym_3844.aux_decl_151 P).Sub ι) = ⊥ :=
    (congrArg auxDef_8670 aux_eq_lem_5646.symm).trans (aux_eq_lem_2973 _)
  refine (ENNReal.toReal_sum fun j _ => aux_ne_lem_71 _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun B => ((P j).rel (auxDef_8670 A j) B).toReal) (congrFun bot j)

theorem aux_eq_lem_13248 : ∃ φ : (aux_sym_3844.aux_decl_151 fun j => M.auxDef_626 _ _ (aux_lem_13978 C j)).toAuxStruct26.Hom C.aux_sym_8744.toAuxStruct26, AuxNs2400 φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (submoduleLinearMapComapDef_3 fun j => auxDef_14174 (aux_lem_13978 C j) ι S) = C.auxDef_13070 ι S := by
  obtain ⟨φ, hφ⟩ := eq_of_matrix_comap_lem (P := fun j => (aux_decl_444 C j).toAuxStruct26) (N := C.aux_sym_8744.toAuxStruct26) (fun ι _ => auxDef_11430 C)
    (fun _ _ => aux_eq_lem_8253 C) (fun _ _ => aux_eq_lem_10638 C) (fun _ _ => aux_eq_lem_6496 C) (fun _ _ => aux_eq_lem_8668 C)
    (fun _ _ _ _ => eq_of_matrix_lem_97 C) fun _ _ _ _ => eq_of_matrix_lem_163 C
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (aux_eq_lem_4666 C S)⟩
  have e : φ.app ι A = auxDef_11430 C (auxDef_8670 A) := (congrArg _ (aux_eq_lem_7597 A).symm).trans (hφ ι _)
  exact (congrArg aux_sym_6360 e).trans ((sum_eq_lem_70 C _).trans (sum_eq_lem_201 A).symm)
end AuxNs1952

end aux_sym_4249
