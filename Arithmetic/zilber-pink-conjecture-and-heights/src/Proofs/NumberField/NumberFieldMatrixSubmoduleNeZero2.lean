module
public import Proofs.NumberField.NumberFieldMatrixFilterDefs2
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2
public import Proofs.Measure.MeasureMatrixFilter12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem card_ne_zero_lem_8 (b : Module.Basis D ℚ L) : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem aux_lem_16862 (b : Module.Basis D ℚ L) {A : aux_sym_279} {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : A.M.Sub κ) : AuxNs99 b A (AuxStruct26.Sub.aux_decl_151 fun _ : D => U) := by
  intro a
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.mp hy
  rw [AuxStruct26.Sub.aux_sym_46] at hx ⊢
  intro c
  have key : (fun k => aux_sym_47 A.M.W (aux_decl_305 b (a • (1 : Matrix κ κ L))) x (k, c)) =
      ∑ c' : D, b.repr (a * b c') c • fun k => x (k, c') := by
    funext k
    simp [aux_sym_9294, Fintype.sum_prod_type, aux_decl_305, Matrix.one_apply, Finset.sum_apply, apply_ite, ite_apply,
      ite_smul, Finset.sum_ite_eq]
  rw [key]
  exact Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (hx c')

namespace AuxNs6022

variable {b : Module.Basis D ℚ L} {A : aux_sym_279} (H : AuxNs6022 L b A)

theorem aux_iff_lem_817 {κ : Type} [Fintype κ] {X Y : H.M.Sub κ} : H.e κ X ≤ H.e κ Y ↔ X ≤ Y := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (H.e κ) h⟩
  have : H.e κ (X ⊓ Y) = H.e κ X := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (H.e_inj κ this)

def auxDef_11388 (κ : Type) [Fintype κ] (U : A.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.fld_320 _ (aux_lem_16862 b U)).choose

theorem aux_eq_lem_15103 {κ : Type} [Fintype κ] (U : A.M.Sub κ) : H.e κ (H.auxDef_11388 κ U) = AuxStruct26.Sub.aux_decl_151 fun _ : D => U :=
  letI := Classical.decEq κ
  (H.fld_320 _ (aux_lem_16862 b U)).choose_spec

theorem aux_eq_lem_6620 {κ : Type} [Fintype κ] (U V : A.M.Sub κ) :
    H.auxDef_11388 κ (U ⊓ V) = H.auxDef_11388 κ U ⊓ H.auxDef_11388 κ V :=
  H.e_inj κ (by
    rw [map_inf, H.aux_eq_lem_15103, H.aux_eq_lem_15103, H.aux_eq_lem_15103]
    exact AuxStruct26.Sub.aux_eq_lem_2226 (fun _ => U) (fun _ => V))

theorem aux_eq_lem_15935 {κ : Type} [Fintype κ] (U : A.M.Sub κ) : aux_sym_3844.aux_sym_6360 (H.auxDef_11388 κ U) = aux_sym_3844.aux_sym_6360 U := by
  have h := H.card_fld_10 (H.auxDef_11388 κ U)
  rw [H.aux_eq_lem_15103, aux_sym_3844.sum_eq_lem_443, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (card_ne_zero_lem_8 b) h).symm

def auxDef_13561 (κ : Type) [Fintype κ] : A.M.Sub κ →o H.M.Sub κ :=
  ⟨H.auxDef_11388 κ, fun U V h => H.aux_iff_lem_817.mp (by
    rw [H.aux_eq_lem_15103, H.aux_eq_lem_15103]
    exact AuxStruct26.Sub.aux_le_lem_84 fun _ => h)⟩

theorem aux_lem_14712 (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] [DecidableEq κ] (X : H.M.Sub κ) :
    AuxNs99 b A ((A.act.hom g).app (κ × D) (H.e κ X)) := fun a => by
  rw [← (A.act.hom g).aux_sym_2216]
  exact (A.act.hom g).mono (H.aux_sym_10776 X a)

def auxDef_5258 (g : aux_sym_4202 aux_sym_247) (κ : Type) [Fintype κ] (X : H.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.fld_320 _ (H.aux_lem_14712 g X)).choose

theorem aux_eq_lem_9403 (g : aux_sym_4202 aux_sym_247) (κ : Type) [Fintype κ] (X : H.M.Sub κ) :
    H.e κ (H.auxDef_5258 g κ X) = (A.act.hom g).app (κ × D) (H.e κ X) :=
  letI := Classical.decEq κ
  (H.fld_320 _ (H.aux_lem_14712 g X)).choose_spec

def auxDef_12557 (g : aux_sym_4202 aux_sym_247) : H.M.toAuxStruct26.Hom H.M.toAuxStruct26 where
  app κ _ :=
    { toFun := H.auxDef_5258 g κ
      map_sup' := fun X Y => H.e_inj κ (by simp only [map_sup, aux_eq_lem_9403])
      map_inf' := fun X Y => H.e_inj κ (by simp only [map_inf, aux_eq_lem_9403])
      map_top' := H.e_inj κ (by simp only [map_top, aux_eq_lem_9403])
      map_bot' := H.e_inj κ (by simp only [map_bot, aux_eq_lem_9403]) }
  aux_sym_2216 t X := H.e_inj _ (by
    show H.e _ (H.auxDef_5258 g _ (X.map t)) = H.e _ ((H.auxDef_5258 g _ X).map t)
    rw [aux_eq_lem_9403, H.e_map, H.e_map, aux_eq_lem_9403, (A.act.hom g).aux_sym_2216])
  matrix_fld_24 t X := H.e_inj _ (by
    show H.e _ (H.auxDef_5258 g _ (X.aux_sym_254 t)) = H.e _ ((H.auxDef_5258 g _ X).aux_sym_254 t)
    rw [aux_eq_lem_9403, H.matrix_fld_15, H.matrix_fld_15, aux_eq_lem_9403, (A.act.hom g).matrix_fld_24])

def auxDef_2972 : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) H.M where
  hom := H.auxDef_12557
  one ι _ X := H.e_inj ι (by
    show H.e ι (H.auxDef_5258 1 ι X) = H.e ι X
    rw [aux_eq_lem_9403, A.act.one])
  mul g h ι _ X := H.e_inj ι (by
    show H.e ι (H.auxDef_5258 (g * h) ι X) = H.e ι (H.auxDef_5258 g ι (H.auxDef_5258 h ι X))
    rw [aux_eq_lem_9403, aux_eq_lem_9403, aux_eq_lem_9403, A.act.mul])
  aux_sym_6360 g ι _ X := by
    show aux_sym_3844.aux_sym_6360 (H.auxDef_5258 g ι X) = aux_sym_3844.aux_sym_6360 X
    have h := H.card_fld_10 (H.auxDef_5258 g ι X)
    rw [aux_eq_lem_9403, A.fld_1840, H.card_fld_10] at h
    exact (mul_left_cancel₀ (card_ne_zero_lem_8 b) h).symm

theorem i_sup_eq_lem_50 {κ J : Type} [Fintype κ] [Fintype J] (X : J → H.M.Sub κ) :
    H.e κ (⨆ j, X j) = ⨆ j, H.e κ (X j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem matrix_i_sup_lem_2 {ρ : Type} [Fintype ρ] (w : ρ → L) (U : A.M.Sub Unit) :
    H.e ρ (AuxStruct26.Sub.aux_sym_139 w (H.auxDef_11388 Unit U)) =
      ⨆ c : D, AuxStruct26.Sub.aux_sym_139 (fun k : ρ × D => aux_decl_305 b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) U := by
  show H.e ρ ((H.auxDef_11388 Unit U).map _) = _
  rw [H.e_map, H.aux_eq_lem_15103]
  exact (aux_sym_3844.matrix_i_sup_lem (fun k c => aux_decl_305 b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) fun _ => U).symm

theorem i_sup_of_matrix_lem_3 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    H.e ρ (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) (H.auxDef_11388 Unit (U i))) =
      ⨆ p : κ × D, AuxStruct26.Sub.aux_sym_139 (fun k => aux_decl_305 b v k p) (U p.1) := by
  rw [H.i_sup_eq_lem_50, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [H.matrix_i_sup_lem_2]
  rfl

theorem card_i_sup_of_matrix_lem {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    (Fintype.card D : ℝ) * aux_sym_3844.aux_sym_6360 (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) (H.auxDef_11388 Unit (U i))) =
      aux_sym_3844.aux_sym_6360 (⨆ p : κ × D, AuxStruct26.Sub.aux_sym_139 (fun k => aux_decl_305 b v k p) (U p.1)) := by
  rw [← H.card_fld_10, H.i_sup_of_matrix_lem_3]

theorem aux_lem_18299 : A.toAuxStruct53.AuxNs293 H.M (H.auxDef_13561 Unit) H.auxDef_2972 where
  aux_sym_6360 U := H.aux_eq_lem_15935 U
  top := H.e_inj Unit (by
    show H.e Unit (H.auxDef_11388 Unit ⊤) = H.e Unit ⊤
    rw [H.aux_eq_lem_15103, map_top, AuxStruct26.Sub.aux_eq_lem_347])
  act g U := H.e_inj Unit (by
    show H.e Unit (H.auxDef_5258 g Unit (H.auxDef_11388 Unit U)) = H.e Unit (H.auxDef_11388 Unit ((A.act.hom g).app Unit U))
    rw [aux_eq_lem_9403, H.aux_eq_lem_15103, H.aux_eq_lem_15103, AuxStruct26.Hom.aux_eq_lem_11568])
  pair x x' _ _ a a' := by
    show val (H.auxDef_11388 Unit _ ⊓ H.auxDef_11388 Unit _) = val (_ ⊓ _)
    rw [← H.aux_eq_lem_6620, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, H.aux_eq_lem_15935]
  power := by
    intro m c ρ κ _ _ v x a hx
    apply mul_left_cancel₀ (card_ne_zero_lem_8 b)
    exact (H.card_i_sup_of_matrix_lem v fun i => (A.F (c.pow (x i))).step (a i)).trans
      ((A.power c (aux_decl_305 b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j).trans
        (H.card_i_sup_of_matrix_lem v fun i => (A.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a i)).symm)

end AuxNs6022

theorem AuxNs3692.aux_nonempty_lem (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : aux_sym_279) : Nonempty (AuxNs3692 L b A) := by
  obtain ⟨H⟩ := AuxNs6022.aux_nonempty_lem L b A
  exact ⟨{
    W := H.aux_lem_18299.aux_decl_200
    e := H.e
    e_inj := H.e_inj
    card_fld_10 := H.card_fld_10
    e_map := H.e_map
    matrix_fld_15 := H.matrix_fld_15
    aux_sym_10776 := H.aux_sym_10776
    fld_320 := H.fld_320
    aux_sym_10225 := fun g κ _ X => H.aux_eq_lem_9403 g κ X
    ext := H.auxDef_13561
    aux_sym_2495 := fun U => H.aux_eq_lem_15103 U
    fld_1952 := fun x a _ => aux_sym_6440.aux_sym_824 _ H.aux_lem_18299.aux_sym_6360 H.aux_lem_18299.top _ _ }⟩

end aux_sym_9833.Field
