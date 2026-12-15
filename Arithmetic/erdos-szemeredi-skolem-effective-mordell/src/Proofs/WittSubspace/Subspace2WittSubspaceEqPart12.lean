module
public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

namespace Arithmetic2.Roth.Subspace2

open NumberField

private theorem witt_subspace_eq_of_fin_place_lem_48 {K : Type} [Field K] [NumberField K]
    {ι : Type} [Finite ι] (γ : ι → Kˣ)
    (hfin : (⋃ i, Function.mulSupport fun w : FinitePlace K => w (γ i : K)).Finite)
    {v : FinitePlace K} (core_arithmetic_eq_lem_15176 : v ∉ hfin.toFinset) (i : ι) : v (γ i : K) = 1 := by
  by_contra h
  exact core_arithmetic_eq_lem_15176 (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, Function.mem_mulSupport.mpr h⟩))

theorem fin_place_eq_lem_48 : FinPlaceProdStruct := by
  intro K _ _ ι _ γ
  classical
  have hfin : (⋃ i, Function.mulSupport fun w : FinitePlace K => w (γ i : K)).Finite :=
    Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (γ i).ne_zero
  refine ⟨hfin.toFinset, fun e => ⟨Units.ne_zero _, fun v core_arithmetic_eq_lem_15176 => ?_⟩⟩
  have h1 := witt_subspace_eq_of_fin_place_lem_48 γ hfin core_arithmetic_eq_lem_15176
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, h1, one_zpow,
    Finset.prod_const_one]

end Arithmetic2.Roth.Subspace2
