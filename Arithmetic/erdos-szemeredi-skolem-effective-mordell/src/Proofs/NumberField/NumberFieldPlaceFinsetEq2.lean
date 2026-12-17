module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

open NumberField

private theorem eq_of_number_field_place_lem_7 {K : Type} [Field K] [NumberField K]
    {ι : Type} [Finite ι] (γ : ι → Kˣ)
    (hfin : (⋃ i, Function.mulSupport fun w : FinitePlace K => w (γ i : K)).Finite)
    {v : FinitePlace K} (aux_sym_6589 : v ∉ hfin.toFinset) (i : ι) : v (γ i : K) = 1 := by
  by_contra h
  exact aux_sym_6589 (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, Function.mem_mulSupport.mpr h⟩))

theorem aux_lem_31723 : numberFieldPlaceFinsetDef_12 := by
  intro K _ _ ι _ γ
  classical
  have hfin : (⋃ i, Function.mulSupport fun w : FinitePlace K => w (γ i : K)).Finite :=
    Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (γ i).ne_zero
  refine ⟨hfin.toFinset, fun e => ⟨Units.ne_zero _, fun v aux_sym_6589 => ?_⟩⟩
  have h1 := eq_of_number_field_place_lem_7 γ hfin aux_sym_6589
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, h1, one_zpow,
    Finset.prod_const_one]

end aux_sym_5167.AuxNs191.AuxNs380
