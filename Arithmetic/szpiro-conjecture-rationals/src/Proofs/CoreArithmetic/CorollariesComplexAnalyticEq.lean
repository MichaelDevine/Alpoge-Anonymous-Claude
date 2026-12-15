module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem complex_analytic_eq_lem_28 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.countable_iff.2 inferInstance
  exact Set.to_countable _

theorem core_arithmetic_eventually_of_tendsto_lem_2 {ι : Type*} {F : Filter ι} (L : PeriodPair)
    {u : ι → ℂ} (hu : ∀ᶠ i in F, u i ∈ L.lattice) (h : Tendsto u F (𝓝 0)) :
    ∀ᶠ i in F, u i = 0 := by
  have hd : DiscreteTopology (L.lattice : Set ℂ) := inferInstanceAs (DiscreteTopology L.lattice)
  have h0 : (L.lattice : Set ℂ)ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
    inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 hd 0 L.lattice.zero_mem)
  filter_upwards [h.eventually (mem_nhdsWithin_iff_eventually.1 h0), hu] with i h1 h2
  by_contra coeff_ne_zero_of_val_lem
  exact h1 coeff_ne_zero_of_val_lem h2

end Corollaries
