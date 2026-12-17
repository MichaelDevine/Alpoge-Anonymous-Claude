module

public import Proofs.Measure.MeasureMatrixFilter21

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs1952
open AuxStruct26 AuxStruct26.Sub aux_sym_3844
variable {R : Type} [CommRing R] {M N : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem eq_of_matrix_lem_237 {P : aux_sym_3844.{u} R} [DecidableEq ι] {t : Matrix κ ι R}
    {s : Matrix ι κ R} (h : s * t = 1) : AuxStruct26.Sub.aux_sym_254 (M := P.toAuxStruct26) t ⊥ = ⊥ := by
  ext x
  rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_65, aux_eq_lem_65, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun hx => by rw [← aux_sym_324 (R := R) x, ← h, aux_sym_10662, hx, map_zero], (· ▸ map_zero _)⟩

section AuxStruct334
variable (d : AuxStruct334 M N)

theorem eq_of_matrix_lem_506 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) :
    d.aux_sym_8744 κ (A.map t) = (d.aux_sym_8744 ι A).map t := by
  refine (aux_eq_lem_8229 (d.map_le t A) ?_).symm
  rw [d.aux_sym_6370, eq_of_matrix_lem_640 (eq_of_matrix_lem_237 (P := M) h),
    eq_of_matrix_lem_640 (eq_of_matrix_lem_237 (P := N) h), d.aux_sym_6370]

theorem aux_eq_lem_14087 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.aux_sym_8744 (ι × J) (Sub.aux_decl_151 A) = Sub.aux_decl_151 fun j => d.aux_sym_8744 ι (A j) := by
  refine aux_eq_lem_8229 ?_ (by simp only [sum_eq_lem_443, d.aux_sym_6370, le_refl])
  rw [aux_eq_lem_78, aux_eq_lem_78]
  exact Finset.le_inf fun j _ =>
    ((d.aux_sym_8744 _).monotone (Finset.inf_le (Finset.mem_univ j))).trans (d.le_comap _ _)

end AuxStruct334

section h_step_4360
variable {b a : M.Sub Unit} {h : b ≤ a}
def aux_sym_325 (X : (M.auxDef_626 b a h).Sub ι) : M.Sub ι := aux_decl_44 (AuxStruct328.lift X)

theorem aux_eq_lem_12681 (X Y : (M.auxDef_626 b a h).Sub ι) : aux_sym_325 (X ⊓ Y) = aux_sym_325 X ⊓ aux_sym_325 Y :=
  (congrArg aux_decl_44 (AuxStruct328.aux_lem_275 X Y)).trans (aux_eq_lem_215 _ _)

theorem aux_eq_lem_13751 (X Y : (M.auxDef_626 b a h).Sub ι) : aux_sym_325 (X ⊔ Y) = aux_sym_325 X ⊔ aux_sym_325 Y :=
  (congrArg aux_decl_44 (AuxStruct328.aux_eq_lem_137 X Y)).trans (aux_eq_lem_281 _ _)

theorem aux_eq_lem_7394 : aux_sym_325 (⊤ : (M.auxDef_626 b a h).Sub ι) = a.pow ι :=
  (congrArg aux_decl_44 AuxStruct328.aux_lem_232).trans (aux_eq_lem_12965 a)

theorem aux_eq_lem_9106 : aux_sym_325 (⊥ : (M.auxDef_626 b a h).Sub ι) = b.pow ι :=
  (congrArg aux_decl_44 AuxStruct328.aux_eq_lem_192).trans (aux_eq_lem_12965 b)

theorem aux_lem_9703 (t : Matrix κ ι R) (X : (M.auxDef_626 b a h).Sub ι) :
    aux_sym_325 (X.map t : (M.auxDef_626 b a h).Sub κ) = (aux_sym_325 X).map t ⊔ b.pow κ :=
  (congrArg aux_decl_44 (AuxNs1952.aux_lem_116 t X)).trans (by rw [aux_eq_lem_281, eq_of_matrix_lem_3, aux_eq_lem_12965]; rfl)

theorem aux_eq_lem_4905 (t : Matrix κ ι R) (X : (M.auxDef_626 b a h).Sub κ) :
    aux_sym_325 (X.aux_sym_254 t : (M.auxDef_626 b a h).Sub ι) = (aux_sym_325 X).aux_sym_254 t ⊓ a.pow ι :=
  (congrArg aux_decl_44 (AuxNs1952.of_matrix_lem_263 t X)).trans (by rw [aux_eq_lem_215, eq_of_matrix_lem_883, aux_eq_lem_12965]; rfl)

theorem aux_le_lem_5877 (X : (M.auxDef_626 b a h).Sub ι) : b.pow ι ≤ aux_sym_325 X :=
  (aux_eq_lem_12965 b).ge.trans (aux_le_lem_1276 (aux_le_lem_6062 X))

theorem aux_le_lem_5062 (X : (M.auxDef_626 b a h).Sub ι) : aux_sym_325 X ≤ a.pow ι :=
  (aux_le_lem_1276 (aux_le_lem_5438 X)).trans (aux_eq_lem_12965 a).le

theorem aux_sym_8092 (X : (M.auxDef_626 b a h).Sub ι) : aux_sym_6360 X = aux_sym_6360 (aux_sym_325 X) - aux_sym_6360 (M := M) (b.pow ι) :=
  (aux_eq_lem_8880 X).trans (by rw [aux_sym_325, ← aux_eq_lem_12965 b, AuxNs1952.aux_lem_17050, AuxNs1952.aux_lem_17050])

theorem aux_eq_lem_10935 (S : M.Sub ι) : aux_sym_325 (auxDef_14174 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show aux_decl_44 (AuxStruct328.lift (AuxStruct328.aux_sym_81 h (aux_ne_lem_71 _ _) (S.aux_sym_254 (aux_sym_10991 R fun i => (i, ()))))) = _
  rw [AuxStruct328.aux_eq_lem_4415, aux_eq_lem_281, aux_eq_lem_215, aux_eq_lem_13304, aux_eq_lem_12965, aux_eq_lem_12965]
end h_step_4360

variable (C : M.AuxNs3039)
theorem aux_lem_13978 (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti (Fin.le_iff_val_le_val.2 (by simp))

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

theorem aux_eq_lem_11906 (S : M.Sub ι) : lift C (C.auxDef_13070 ι S) = aux_sym_7739 (aux_sym_2433 C S) := by
  ext x
  simp only [lift, AuxNs3039.aux_iff_lem_1035, aux_iff_lem_1243, aux_sym_2433]

theorem sum_eq_lem_851 {X : C.aux_sym_8744.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = aux_sym_7739 Y) :
    aux_sym_6360 X = ∑ j, (aux_sym_6360 (Y j) - aux_sym_6360 (M := M) ((C.c j.succ).pow ι)) :=
  (aux_eq_lem_8880 X).trans (by
    rw [show AuxStruct328.lift X = aux_sym_7739 Y from h, aux_eq_lem_14673, sum_eq_lem_324, sum_eq_lem_324, Finset.sum_sub_distrib])

theorem sum_lem_254 (S T : M.Sub ι) : aux_sym_6360 (C.auxDef_13070 ι S ⊓ C.auxDef_13070 ι T) =
    ∑ j, (aux_sym_6360 (aux_sym_2433 C S j ⊓ aux_sym_2433 C T j) - aux_sym_6360 (M := M) ((C.c j.succ).pow ι)) :=
  sum_eq_lem_851 C (by rw [aux_lem_275, aux_eq_lem_11906, aux_eq_lem_11906, ← aux_eq_lem_5223])

theorem aux_lem_26924 (S T : M.Sub ι) : aux_sym_6360 (C.auxDef_13070 ι S ⊓ C.auxDef_13070 ι T) =
    ∑ j, aux_sym_6360 (auxDef_14174 (aux_lem_13978 C j) ι S ⊓ auxDef_14174 (aux_lem_13978 C j) ι T) := by
  rw [sum_lem_254]
  exact Finset.sum_congr rfl fun j _ => by
    rw [aux_sym_8092, aux_eq_lem_12681, aux_eq_lem_10935, aux_eq_lem_10935]; rfl

theorem aux_lem_23046 {G : Type} [Group G] (a : aux_sym_3844.AuxStruct247 G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : aux_sym_3844.AuxStruct247 G C.aux_sym_8744, C.aux_sym_10573.auxDef_12249 a b ∧
      ∀ g ι [Fintype ι] S, AuxStruct328.lift ((b.hom g).app ι S) = (a.hom g).app _ (AuxStruct328.lift S) := by
  have hP : ∀ g (f : Fin C.n → Fin (C.n + 1)), (a.hom g).app _ (Sub.aux_decl_151 fun j => C.c (f j)) =
      Sub.aux_decl_151 fun j => C.c (f j) := fun g f => by rw [Hom.aux_eq_lem_11568]; simp only [h]
  obtain ⟨b, hb⟩ := AuxStruct26.AuxStruct247.aux_lem_396 a.toAuxStruct247 C.aux_le_lem_2759 (hP · _) (hP · _)
  refine ⟨⟨b, fun g ι _ S => (aux_eq_lem_8880 _).trans ((congrArg (· - _) ((congrArg aux_sym_6360 (hb g ι S)).trans
    (a.aux_sym_6360 g _ _))).trans (aux_eq_lem_8880 S).symm)⟩, fun g ι _ A => ?_, fun g ι _ S => hb g ι S⟩
  refine aux_eq_lem_64 ((aux_eq_lem_11906 C _).trans (Eq.trans ?_
    ((congrArg ((a.hom g).app _) (aux_eq_lem_11906 C A).symm).trans (hb g ι _).symm)))
  simp only [aux_eq_lem_2969, aux_sym_2433, Hom.aux_sym_1511, Hom.aux_eq_lem_2067, Hom.aux_eq_lem_1114, h]
  rfl

theorem aux_eq_lem_10404 (S : M.Sub ι) : aux_sym_6360 (C.auxDef_13070 ι S) = aux_sym_6360 S := C.aux_sym_10573.aux_sym_6370 ι S

theorem aux_lem_14216 {X Y : M.Sub Unit} (h : IsCompl X Y)
    (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.auxDef_13070 Unit X) (C.auxDef_13070 Unit Y) := by
  have h_step_49337 : C.auxDef_13070 Unit X ⊔ C.auxDef_13070 Unit Y = ⊤ := by
    refine aux_eq_lem_64 ?_
    rw [aux_eq_lem_137, aux_eq_lem_11906, aux_eq_lem_11906, ← aux_eq_lem_7472, aux_lem_232]
    refine congrArg aux_sym_7739 (funext fun j => ?_)
    simp only [aux_sym_2433, aux_eq_lem_16223]
    refine le_antisymm (by simp [aux_lem_13978 C j]) ((hc _).le.trans (sup_le_sup ?_ ?_)) <;>
      exact inf_comm (C.c _) _ ▸ le_sup_left
  have e1 := aux_eq_lem_14465 (M := C.aux_sym_8744) (C.auxDef_13070 Unit X) (C.auxDef_13070 Unit Y)
  have e2 := aux_eq_lem_14465 (M := M) X Y
  rw [h_step_49337, aux_eq_lem_10404, aux_eq_lem_10404, ← C.aux_sym_10573.aux_sym_6579 Unit, C.aux_sym_10573.aux_sym_6370] at e1
  rw [h.sup_eq_top, h.inf_eq_bot, aux_eq_zero_lem_1398] at e2
  exact ⟨disjoint_iff.2 (aux_eq_lem_8229 bot_le (by rw [aux_eq_zero_lem_1398]; linarith)).symm,
    codisjoint_iff.2 h_step_49337⟩

private theorem aux_eq_zero_lem_1885 {L : Type*} [aux_sym_7861 L] (x : aux_sym_6440 L) : Dense {a | x.aux_decl_3 {a} = 0} := by
  have : IsFiniteMeasure (aux_sym_6440.aux_decl_825 x x) := (aux_sym_6440.aux_lem_8969 x x).choose_spec.1
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := x.aux_decl_3)
    (measurableSet_singleton (α := ℝ)) fun _ _ => Set.disjoint_singleton.2
  simpa [pos_iff_ne_zero, Set.compl_ofPred] using hc.dense_compl ℝ

theorem aux_lem_19743 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hc : ∀ j, aux_sym_6440.AuxNs6352 n n' (C.c j)) :
    aux_sym_6440.aux_sym_9799 (C.aux_decl_612 n) (C.aux_decl_612 n') := by
  refine aux_sym_6440.aux_lem_25392 (aux_eq_zero_lem_1885 n) fun a ha => ?_
  simp only [AuxNs3039.aux_decl_612]
  exact aux_lem_14216 C (h.aux_lem_330 ha) fun j => (h.aux_iff_lem_110 _).1 (hc j) a ha
end AuxNs1952

end aux_sym_4249
