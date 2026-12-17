module
public import Proofs.Kaehler.KaehlerMvpolyMatrix

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 AuxNs60

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] {y : ι → K}

private theorem aux_lem_12055 (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    (((auxDef_6989 B hy o a * (auxDef_6989 B hy o c)⁻¹ : (aux_sym_2624 B y)ˣ) : aux_sym_2624 B y) : K) =
      y a / y c :=
  div_mul_div_cancel₀ (hy o)

private theorem aux_eq_lem_14607 (hy : ∀ a, y a ≠ 0) (o c : ι) :
    (subalgebraDef_21 B (auxDef_6989 B hy o) c).map (aux_sym_2624 B y).val = aux_sym_7565 B y c := by
  rw [subalgebraDef_21, AlgHom.map_adjoin, ← Set.range_comp, aux_sym_7565]
  congr 1
  exact congrArg Set.range (funext fun a => aux_lem_12055 hy o a c)

theorem aux_lem_31925 : auxDef_13773 := by
  intro B K ι _ _ _ y hy o
  have hinj : Function.Injective (aux_sym_2624 B y).val := Subtype.val_injective
  refine ⟨fun c v => ?_, ?_, fun c hc => ?_⟩
  · rw [← aux_eq_lem_14607 hy o c, Subalgebra.mem_map]
    exact ⟨fun aux_sym_6589 => ⟨v, aux_sym_6589, rfl⟩, fun ⟨w, hw, hwv⟩ => hinj hwv ▸ hw⟩
  · refine Subalgebra.map_injective hinj ?_
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
    refine le_antisymm (Algebra.adjoin_le fun _ ⟨v, _, aux_sym_6589⟩ => aux_sym_6589 ▸ v.2) (Algebra.adjoin_le ?_)
    rintro _ ⟨⟨a, c⟩, rfl⟩
    simp only [SetLike.mem_coe]
    rw [← aux_lem_12055 (B := B) hy o a c]
    exact mul_mem (Algebra.subset_adjoin ⟨_, .inl ⟨a, rfl⟩, rfl⟩)
      (Algebra.subset_adjoin ⟨_, .inr ⟨c, rfl⟩, rfl⟩)
  · exact Algebra.FormallySmooth.of_equiv
      ((Subalgebra.equivMapOfInjective _ _ hinj).trans
        (Subalgebra.equivOfEq _ _ (aux_eq_lem_14607 hy o c))).symm

end aux_sym_5167.aux_sym_6953.AuxNs1443
