module

public import Proofs.Measure.MeasureMatrixTendsto10
public import Proofs.Matrix.MatrixTendstoFilter
public import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1697
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section h_step_4360
variable {b a : M.Sub Unit} {h : b ≤ a}

def aux_sym_325 (T : (M.auxDef_626 b a h).Sub ι) : M.Sub ι := (up ι).symm (AuxStruct328.lift T)

theorem aux_eq_lem_2098 (T : (M.auxDef_626 b a h).Sub ι) : up ι (aux_sym_325 T) = AuxStruct328.lift T :=
  (up ι).apply_symm_apply _

theorem aux_lem_1127 {S T : (M.auxDef_626 b a h).Sub ι} : aux_sym_325 S ≤ aux_sym_325 T ↔ S ≤ T :=
  (up ι).symm.le_iff_le.trans AuxStruct328.aux_lem_239

theorem aux_injective_lem_12 : Function.Injective (aux_sym_325 : (M.auxDef_626 b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (aux_lem_1127.1 e.le) (aux_lem_1127.1 e.ge)

theorem aux_eq_lem_10935 (S : M.Sub ι) : aux_sym_325 (auxDef_14174 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show (up ι).symm (auxDef_1217 (auxDef_9107 h (up ι S))) = _
  rw [aux_eq_lem_2710, OrderIso.symm_apply_apply]

theorem aux_eq_lem_12681 (S T : (M.auxDef_626 b a h).Sub ι) : aux_sym_325 (S ⊓ T) = aux_sym_325 S ⊓ aux_sym_325 T := by
  show (up ι).symm (AuxStruct328.lift (S ⊓ T)) = _
  exact (congrArg _ (AuxStruct328.aux_lem_275 S T)).trans (OrderIso.map_inf _ _ _)

theorem aux_eq_lem_13751 (S T : (M.auxDef_626 b a h).Sub ι) : aux_sym_325 (S ⊔ T) = aux_sym_325 S ⊔ aux_sym_325 T := by
  show (up ι).symm (AuxStruct328.lift (S ⊔ T)) = _
  exact (congrArg _ (AuxStruct328.aux_eq_lem_137 S T)).trans (OrderIso.map_sup _ _ _)

theorem aux_lem_9703 (t : Matrix κ ι R) (S : (M.auxDef_626 b a h).Sub ι) :
    aux_sym_325 (S.map t : (M.auxDef_626 b a h).Sub κ) = (aux_sym_325 S).map t ⊔ b.pow κ := by
  rw [aux_sym_325, OrderIso.symm_apply_eq, OrderIso.map_sup, aux_eq_lem_6579, aux_eq_lem_2098, aux_lem_23716]
  exact AuxStruct328.aux_lem_116 t S

theorem aux_iff_lem_1343 {T : (M.auxDef_626 b a h).Sub ι} {x} :
    x ∈ (aux_sym_325 T).1 ↔ (fun p => x p.1) ∈ (AuxStruct328.lift T).1 :=
  aux_iff_lem_1367

theorem aux_le_lem_5877 (T : (M.auxDef_626 b a h).Sub ι) : b.pow ι ≤ aux_sym_325 T := by
  rw [aux_sym_325, OrderIso.le_symm_apply, aux_lem_23716]; exact aux_le_lem_266 T

theorem aux_le_lem_5062 (T : (M.auxDef_626 b a h).Sub ι) : aux_sym_325 T ≤ a.pow ι := by
  rw [aux_sym_325, OrderIso.symm_apply_le, aux_lem_23716]; exact aux_le_lem_1679 T

theorem aux_eq_lem_1915 {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) :
    aux_sym_325 (auxDef_14174 h ι S) = S := by
  rw [aux_eq_lem_10935, inf_eq_left.2 h₂, sup_eq_left.2 h₁]

theorem aux_eq_lem_9687 (T : (M.auxDef_626 b a h).Sub ι) : auxDef_14174 h ι (aux_sym_325 T) = T :=
  aux_injective_lem_12 (aux_eq_lem_1915 (aux_le_lem_5877 T) (aux_le_lem_5062 T))

theorem aux_eq_lem_2087 (c : Set.Icc b a) : aux_sym_325 (auxDef_14174 h Unit c.1) = c.1 :=
  aux_eq_lem_1915 ((aux_eq_lem_16223 b).le.trans c.2.1) (c.2.2.trans (aux_eq_lem_16223 a).ge)

theorem aux_iff_lem_140 {c d : Set.Icc b a} : auxDef_14174 h Unit c.1 ≤ auxDef_14174 h Unit d.1 ↔ c ≤ d := by
  rw [← aux_lem_1127, aux_eq_lem_2087, aux_eq_lem_2087]; rfl

def auxDef_8949 (h : b ≤ a) : Set.Icc b a ≃o (M.auxDef_626 b a h).Sub Unit where
  toFun c := auxDef_14174 h Unit c.1
  invFun T := ⟨aux_sym_325 T, (aux_eq_lem_16223 b).ge.trans (aux_le_lem_5877 T),
    (aux_le_lem_5062 T).trans (aux_eq_lem_16223 a).le⟩
  left_inv c := Subtype.ext (aux_eq_lem_2087 c)
  right_inv := aux_eq_lem_9687
  map_rel_iff' := aux_iff_lem_140

theorem aux_eq_lem_8436 [Fact (b ≤ a)] (c : Set.Icc b a) : val (auxDef_8949 h c) = val c := by
  show val (auxDef_14174 h Unit c.1) = _
  rw [aux_eq_lem_4150, aux_eq_lem_3470, aux_eq_lem_16223, aux_eq_lem_16223, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1,
    aux_sym_7861.aux_eq_lem_1032, aux_eq_lem_4150, aux_eq_lem_4150]

theorem aux_eq_lem_14800 [Fact (b ≤ a)] (S : M.Sub Unit) :
    auxDef_8949 h (aux_sym_6440.auxDef_3954 b a S) = auxDef_14174 h Unit S := by
  apply aux_injective_lem_12
  show aux_sym_325 (auxDef_14174 h Unit (S ⊓ a ⊔ b)) = _
  rw [aux_eq_lem_10935, aux_eq_lem_10935, aux_eq_lem_16223, aux_eq_lem_16223, 
    inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

theorem aux_lem_31626 [Fact (b ≤ a)] (x : M.F) : auxDef_7096 h x =
    aux_sym_6440.aux_decl_211 ⟨auxDef_8949 h, (auxDef_8949 h).monotone⟩ aux_eq_lem_8436 (auxDef_8949 h).map_top (aux_sym_6440.aux_sym_81 b a x) :=
  aux_sym_6440.aux_eq_lem_550 dense_univ fun c _ => by
    simp only [auxDef_7096, aux_sym_6440.aux_sym_81, aux_sym_6440.aux_sym_824, aux_sym_6440.aux_eq_lem_6468]
    exact (aux_eq_lem_14800 _).symm
end h_step_4360

end aux_sym_4249.AuxNs1697
