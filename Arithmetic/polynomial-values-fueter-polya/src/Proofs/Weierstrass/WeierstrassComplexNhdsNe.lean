module
public import Proofs.Weierstrass.WeierstrassComplexAnalyticNe

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem weierstrass_nhds_ne_of_complex_lem {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) (x : ℂ) : L.weierstrassP =ᶠ[𝓝[≠] x] L'.weierstrassP := by
  have hm : Meromorphic (L.weierstrassP - L'.weierstrassP) :=
    L.meromorphic_weierstrassP.sub L'.meromorphic_weierstrassP
  have h0 : meromorphicOrderAt (L.weierstrassP - L'.weierstrassP) 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [weierstrass_nhds_ne_lem h₂ h₃] with z hz
    simp [hz]
  have hx : meromorphicOrderAt (L.weierstrassP - L'.weierstrassP) x = ⊤ := by
    by_contra aux_sym_8036
    exact (hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨x, aux_sym_8036⟩ 0) h0
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hx] with z hz
  exact sub_eq_zero.mp hz

private theorem aux_le_lem_5713 {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) : L'.lattice ≤ L.lattice := by
  intro ω hω
  by_contra hL
  have h_step_26621 : meromorphicOrderAt L.weierstrassP ω = meromorphicOrderAt L'.weierstrassP ω :=
    meromorphicOrderAt_congr (weierstrass_nhds_ne_of_complex_lem h₂ h₃ ω)
  have hnn := (L.analyticOnNhd_weierstrassP ω hL).meromorphicOrderAt_nonneg
  rw [h_step_26621, L'.order_weierstrassP ω hω] at hnn
  exact absurd hnn (by decide)

theorem aux_eq_lem_399 {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂) (h₃ : L.g₃ = L'.g₃) :
    L.lattice = L'.lattice :=
  le_antisymm (aux_le_lem_5713 h₂.symm h₃.symm) (aux_le_lem_5713 h₂ h₃)

end AuxNs3019
