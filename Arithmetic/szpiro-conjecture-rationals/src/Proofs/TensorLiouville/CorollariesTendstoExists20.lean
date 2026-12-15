module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem tendsto_exists_lem_20 {α : Type*} (U : Ultrafilter α) {ρ : α → ℍ}
    (hρ : ∀ᶠ x in (U : Filter α), ρ x ∈ ModularGroup.fd) :
    (∃ τ₀ : ℍ, Tendsto ρ U (𝓝 τ₀)) ∨ Tendsto ρ U atImInfty := by
  by_cases hb : ∃ y : ℝ, ∀ᶠ x in (U : Filter α), (ρ x).im ≤ y
  · obtain ⟨y, hy⟩ := hb
    left
    have hmem : ModularGroup.truncatedFundamentalDomain y ∈ U.map ρ :=
      Ultrafilter.mem_map.2 ((hρ.and hy).mono fun x hx => ⟨hx.1, hx.2⟩)
    obtain ⟨τ₀, -, h_step_hyp_15398⟩ := (ModularGroup.isCompact_truncatedFundamentalDomain y).ultrafilter_le_nhds
      (U.map ρ) (le_principal_iff.2 hmem)
    rw [Ultrafilter.coe_map] at h_step_hyp_15398
    exact ⟨τ₀, tendsto_iff_comap.2 (map_le_iff_le_comap.1 h_step_hyp_15398)⟩
  · right
    rw [atImInfty, tendsto_comap_iff, tendsto_atTop]
    intro y
    have hy : ∀ᶠ x in (U : Filter α), ¬ (ρ x).im ≤ y := Ultrafilter.eventually_not.2 fun h => hb ⟨y, h⟩
    exact hy.mono fun x hx => (not_le.1 hx).le

end Corollaries
