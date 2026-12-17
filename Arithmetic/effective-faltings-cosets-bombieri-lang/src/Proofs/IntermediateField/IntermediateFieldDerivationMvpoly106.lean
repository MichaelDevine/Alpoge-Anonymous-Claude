module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3
public import Proofs.NumberField.NumberFieldPlaceMvpoly45
public import Proofs.NumberField.NumberFieldPlaceMvpoly14

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6077
open MvPolynomial Module aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

open Classical in
def auxDef_271 (W : ι → C) (i : ι) : C := if W i = 0 then 1 else W i

theorem aux_ne_zero_lem_1040 (W : ι → C) (i : ι) : auxDef_271 W i ≠ 0 := by
  unfold auxDef_271
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem aux_mem_lem_1678 (W : ι → C) (i : ι) : auxDef_271 W i ∈ gen W := by
  unfold auxDef_271
  split_ifs
  · exact one_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

def cardDef_55 (W : ι → C) : Fin (Fintype.card ι + 1) → C :=
  Fin.cons 1 fun b => auxDef_271 W ((Fintype.equivFin ι).symm b)

theorem mem_of_card_lem_7 (W : ι → C) (b : Fin (Fintype.card ι + 1)) : cardDef_55 W b ∈ gen W := by
  induction b using Fin.cases with
  | zero => simp [cardDef_55]
  | succ b => simpa [cardDef_55] using aux_mem_lem_1678 W _

theorem intermediate_field_eq_lem_36 (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (cardDef_55 W)) = gen W := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨b, rfl⟩
    exact mem_of_card_lem_7 W b
  · rintro _ ⟨i, rfl⟩
    by_cases hi : W i = 0
    · rw [hi]; exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ ⟨(Fintype.equivFin ι i).succ, ?_⟩
      simp [cardDef_55, auxDef_271, hi]

def aux_sym_313 (W : ι → C) (b : Fin (Fintype.card ι + 1)) : gen W := ⟨cardDef_55 W b, mem_of_card_lem_7 W b⟩

theorem intermediate_field_eq_lem_6 (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (aux_sym_313 W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (aux_sym_313 W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact (intermediate_field_eq_lem_36 W).symm ▸ z.2
  obtain ⟨z', hz', h_step_45611⟩ := hz
  exact (Subtype.ext h_step_45611 : z' = z) ▸ hz'

def aux_decl_605 (W : ι → C) {n : ℕ} (aux_sym_1508 : Basis (Fin n) (gen W) (Derivation ℚ (gen W) (gen W))) : Pair where
  K := gen W
  M := Fintype.card ι
  x := aux_sym_313 W
  x_zero := Subtype.ext (by simp [aux_sym_313, cardDef_55])
  x_ne b h := by
    have h' : cardDef_55 W b = 0 := congrArg Subtype.val h
    induction b using Fin.cases with
    | zero => simp [cardDef_55] at h'
    | succ b => exact aux_ne_zero_lem_1040 W _ (by simpa [cardDef_55] using h')
  intermediate_field_fld_3 := intermediate_field_eq_lem_6 W
  n := n
  aux_sym_1508 := aux_sym_1508
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def auxDef_812 (T₀ : Finset ι) (s : Fin T₀.card) : Fin (Fintype.card ι + 1) :=
  (Fintype.equivFin ι (T₀.equivFin.symm s : ι)).succ

end AuxNs3019.AuxNs3294.AuxNs6077
