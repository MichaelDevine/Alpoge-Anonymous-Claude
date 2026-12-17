module

public import Proofs.Measure.MeasureMatrixFilter10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs1952
open AuxStruct26 AuxStruct26.Sub aux_sym_3844
variable {R : Type} [CommRing R] {M N : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section AuxStruct334
variable (d : AuxStruct334 M N)
theorem eq_of_matrix_lem_506 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
    d.aux_sym_8744 κ (A.map t) = (d.aux_sym_8744 ι A).map t := by
  refine (aux_eq_lem_8229 (d.map_le t A) (le_of_eq ?_)).symm
  rw [d.aux_sym_6370, eq_of_matrix_lem_640 (eq_of_matrix_lem_11 h), eq_of_matrix_lem_640 (eq_of_matrix_lem_11 h), d.aux_sym_6370]

theorem aux_eq_lem_14087 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.aux_sym_8744 (ι × J) (Sub.aux_decl_151 A) = Sub.aux_decl_151 fun j => d.aux_sym_8744 ι (A j) := by
  refine aux_eq_lem_8229 (fun x hx => Sub.aux_sym_46.2 fun j => ?_) (le_of_eq ?_)
  · have le : Sub.aux_decl_151 A ≤ (A j).aux_sym_254 (aux_sym_10991 R fun i => (i, j)) := fun y hy => aux_iff_lem_777.2 (Sub.aux_sym_46.1 hy j)
    exact aux_iff_lem_777.1 (d.le_comap _ _ ((d.aux_sym_8744 _).mono le hx))
  · simp only [d.aux_sym_6370, sum_eq_lem_443]

end AuxStruct334

section h_step_4360
variable {b a : M.Sub Unit} {h : b ≤ a}
def aux_sym_325 (X : (M.auxDef_626 b a h).Sub ι) : M.Sub ι := aux_decl_44 (AuxStruct328.lift X)

theorem aux_eq_lem_12681 (X Y : (M.auxDef_626 b a h).Sub ι) : aux_sym_325 (X ⊓ Y) = aux_sym_325 X ⊓ aux_sym_325 Y :=
  (congrArg aux_decl_44 (AuxStruct328.aux_lem_275 X Y)).trans (aux_eq_lem_215 _ _)

theorem aux_eq_lem_13751 (X Y : (M.auxDef_626 b a h).Sub ι) : aux_sym_325 (X ⊔ Y) = aux_sym_325 X ⊔ aux_sym_325 Y :=
  (congrArg aux_decl_44 (AuxStruct328.aux_eq_lem_137 X Y)).trans (aux_eq_lem_281 _ _)

theorem aux_eq_lem_7394 : aux_sym_325 (⊤ : (M.auxDef_626 b a h).Sub ι) = a.pow ι := (congrArg aux_decl_44 AuxStruct328.aux_lem_232).trans (aux_eq_lem_12965 a)

theorem aux_eq_lem_9106 : aux_sym_325 (⊥ : (M.auxDef_626 b a h).Sub ι) = b.pow ι := (congrArg aux_decl_44 AuxStruct328.aux_eq_lem_192).trans (aux_eq_lem_12965 b)

theorem aux_lem_9703 (t : Matrix κ ι R) (X : (M.auxDef_626 b a h).Sub ι) :
    aux_sym_325 (X.map t : (M.auxDef_626 b a h).Sub κ) = (aux_sym_325 X).map t ⊔ b.pow κ :=
  (congrArg aux_decl_44 (aux_lem_116 t X)).trans (by rw [aux_eq_lem_281, eq_of_matrix_lem_3, aux_eq_lem_12965, aux_sym_325])

theorem aux_eq_lem_4905 (t : Matrix κ ι R) (X : (M.auxDef_626 b a h).Sub κ) :
    aux_sym_325 (X.aux_sym_254 t : (M.auxDef_626 b a h).Sub ι) = (aux_sym_325 X).aux_sym_254 t ⊓ a.pow ι :=
  (congrArg aux_decl_44 (of_matrix_lem_263 t X)).trans (by rw [aux_eq_lem_215, eq_of_matrix_lem_883, aux_eq_lem_12965, aux_sym_325])

theorem aux_le_lem_5877 (X : (M.auxDef_626 b a h).Sub ι) : b.pow ι ≤ aux_sym_325 X :=
  (aux_eq_lem_12965 b).symm.trans_le (aux_le_lem_1276 (aux_le_lem_6062 X))

theorem aux_le_lem_5062 (X : (M.auxDef_626 b a h).Sub ι) : aux_sym_325 X ≤ a.pow ι :=
  (aux_le_lem_1276 (aux_le_lem_5438 X)).trans_eq (aux_eq_lem_12965 a)

theorem aux_sym_8092 (X : (M.auxDef_626 b a h).Sub ι) : aux_sym_6360 X = aux_sym_6360 (aux_sym_325 X) - aux_sym_6360 (M := M) (b.pow ι) := by
  rw [aux_sym_325, aux_lem_17050, ← aux_eq_lem_12965, aux_lem_17050]
  exact aux_eq_lem_8880 X

theorem aux_eq_lem_10935 (S : M.Sub ι) : aux_sym_325 (auxDef_14174 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (congrArg aux_decl_44 (AuxStruct328.aux_eq_lem_4415 _)).trans (by rw [aux_eq_lem_281, aux_eq_lem_215, aux_eq_lem_13304, aux_eq_lem_12965, aux_eq_lem_12965])
end h_step_4360

variable (C : M.AuxNs3039)
theorem aux_lem_13978 (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ

def aux_sym_2433 (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.aux_sym_8744.Sub ι) : M.Sub (ι × Unit × Fin C.n) := AuxStruct328.lift X

variable {C} in
theorem aux_lem_239 {X Y : C.aux_sym_8744.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := AuxStruct328.aux_lem_239

variable {C} in
theorem aux_eq_lem_64 {X Y : C.aux_sym_8744.Sub ι} (h : lift C X = lift C Y) : X = Y := AuxStruct328.aux_injective_lem_7 h

theorem aux_lem_275 (X Y : C.aux_sym_8744.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := AuxStruct328.aux_lem_275 X Y

theorem aux_eq_lem_137 (X Y : C.aux_sym_8744.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := AuxStruct328.aux_eq_lem_137 X Y

theorem aux_lem_232 : lift C (⊤ : C.aux_sym_8744.Sub ι) = aux_sym_7739 fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  AuxStruct328.aux_lem_232.trans (aux_eq_lem_14673 _)

theorem aux_eq_lem_192 : lift C (⊥ : C.aux_sym_8744.Sub ι) = aux_sym_7739 fun j : Fin C.n => (C.c j.succ).pow ι :=
  AuxStruct328.aux_eq_lem_192.trans (aux_eq_lem_14673 _)

theorem aux_eq_lem_11906 (S : M.Sub ι) : lift C (C.auxDef_13070 ι S) = aux_sym_7739 (aux_sym_2433 C S) :=
  aux_eq_lem_16641 fun x => (C.aux_iff_lem_1035 S x).trans aux_iff_lem_1243.symm

theorem sum_eq_lem_851 {X : C.aux_sym_8744.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = aux_sym_7739 Y) :
    aux_sym_6360 X = ∑ j, (aux_sym_6360 (Y j) - aux_sym_6360 (M := M) ((C.c j.succ).pow ι)) := by
  rw [Finset.sum_sub_distrib, ← sum_eq_lem_324, ← sum_eq_lem_324, ← h, ← aux_eq_lem_14673]
  exact aux_eq_lem_8880 X

theorem sum_lem_254 (S T : M.Sub ι) : aux_sym_6360 (C.auxDef_13070 ι S ⊓ C.auxDef_13070 ι T) =
    ∑ j, (aux_sym_6360 (aux_sym_2433 C S j ⊓ aux_sym_2433 C T j) - aux_sym_6360 (M := M) ((C.c j.succ).pow ι)) :=
  sum_eq_lem_851 C (by rw [aux_lem_275, aux_eq_lem_11906, aux_eq_lem_11906, aux_eq_lem_5223])

theorem aux_lem_26924 (S T : M.Sub ι) : aux_sym_6360 (C.auxDef_13070 ι S ⊓ C.auxDef_13070 ι T) =
    ∑ j, aux_sym_6360 (auxDef_14174 (aux_lem_13978 C j) ι S ⊓ auxDef_14174 (aux_lem_13978 C j) ι T) := by
  rw [sum_lem_254]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aux_sym_8092, aux_eq_lem_12681, aux_eq_lem_10935, aux_eq_lem_10935, aux_sym_2433, aux_sym_2433]

theorem aux_lem_23046 {G : Type} [Group G] (a : aux_sym_3844.AuxStruct247 G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : aux_sym_3844.AuxStruct247 G C.aux_sym_8744, C.aux_sym_10573.auxDef_12249 a b ∧
      ∀ g ι [Fintype ι] S, AuxStruct328.lift ((b.hom g).app ι S) = (a.hom g).app _ (AuxStruct328.lift S) := by
  obtain ⟨b, hb⟩ := a.toAuxStruct247.aux_lem_396 C.aux_le_lem_2759 (fun g => by simp only [Hom.aux_eq_lem_11568, h])
    (fun g => by simp only [Hom.aux_eq_lem_11568, h])
  refine ⟨⟨b, fun g => aux_lem_7596 fun ι _ S T =>
    (congrArg₂ M.rel (hb g ι S) (hb g ι T)).trans ((a.aux_lem_29522 g).rel _ _)⟩, fun g ι _ S => ?_, hb⟩
  refine aux_eq_lem_64 ((aux_eq_lem_11906 C _).trans (Eq.trans ?_ (hb g ι (C.auxDef_13070 ι S)).symm))
  change _ = (a.hom g).app _ (lift C (C.auxDef_13070 ι S))
  rw [aux_eq_lem_11906, aux_eq_lem_2969]
  simp only [aux_sym_2433, Hom.aux_sym_1511, Hom.aux_eq_lem_2067, Hom.aux_eq_lem_1114, h]
  rfl

theorem aux_eq_lem_10404 (S : M.Sub ι) : aux_sym_6360 (C.auxDef_13070 ι S) = aux_sym_6360 S := C.aux_sym_10573.aux_sym_6370 ι S

theorem aux_lem_14216 {X Y : M.Sub Unit} (h : IsCompl X Y) (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.auxDef_13070 Unit X) (C.auxDef_13070 Unit Y) := by
  have sup : C.auxDef_13070 Unit X ⊔ C.auxDef_13070 Unit Y = ⊤ := by
    refine top_unique (aux_lem_239.1 ?_)
    rw [aux_lem_232, aux_eq_lem_137, aux_eq_lem_11906, aux_eq_lem_11906, ← aux_eq_lem_7472]
    refine aux_le_lem_9841 fun j => ?_
    simp only [aux_sym_2433, aux_eq_lem_16223]
    exact (hc _).le.trans (sup_le_sup ((inf_comm _ _).le.trans le_sup_left) ((inf_comm _ _).le.trans le_sup_left))
  refine ⟨disjoint_iff.2 (aux_sym_7861.aux_eq_lem_16269 ?_), codisjoint_iff.2 sup⟩
  have h₁ := aux_eq_lem_14465 (C.auxDef_13070 Unit X) (C.auxDef_13070 Unit Y)
  have h₂ := aux_eq_lem_14465 X Y
  have h₃ : aux_sym_6360 (⊤ : C.aux_sym_8744.Sub Unit) = aux_sym_6360 (⊤ : M.Sub Unit) :=
    (congrArg aux_sym_6360 (C.aux_sym_10573.aux_sym_6579 _)).symm.trans (aux_eq_lem_10404 C ⊤)
  rw [sup, aux_eq_lem_10404, aux_eq_lem_10404] at h₁
  rw [h.sup_eq_top, h.inf_eq_bot, aux_eq_zero_lem_1398] at h₂
  rw [aux_eq_lem_4150]
  linarith

theorem aux_lem_19743 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hc : ∀ j, aux_sym_6440.AuxNs6352 n n' (C.c j)) :
    aux_sym_6440.aux_sym_9799 (C.aux_decl_612 n) (C.aux_decl_612 n') := by
  have atoms : {a : ℝ | 0 < n.aux_decl_3 {a}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := n.aux_decl_3) measurable_id
  refine aux_sym_6440.aux_lem_25392 (atoms.dense_compl ℝ) fun a ha => ?_
  have ha : n.aux_decl_3 {a} = 0 := by simpa using ha
  exact aux_lem_14216 C (h.aux_lem_330 ha) fun j => (h.aux_iff_lem_110 _).1 (hc j) a ha
end AuxNs1952

end aux_sym_4249
