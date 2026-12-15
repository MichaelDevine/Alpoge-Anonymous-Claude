module
public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 WeierstrassCurve

private lemma abelian_heights_eq_lem_3078 (A B : ℤ) : (abelianHeightsDef_798 A B).Δ = -16 * (wittSubspaceDef_222 A B : ℚ) := by
  simp only [abelianHeightsDef_798, wittSubspaceDef_222, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

private lemma abelian_heights_eq_lem_2640 (hinv : IsWittSubspaceEqPred1512)
    {E E' : WeierstrassCurve ℚ} (h : abelianHeightsDef_618 E = abelianHeightsDef_618 E') :
    conductor_2 E = conductor_2 E' := by
  obtain ⟨C, hC⟩ := Quotient.exact h
  rw [← hC, hinv]

theorem abelian_heights_eq_lem_1394 : IsWittSubspaceEqPred930 := by
  intro hex huniq hinv hfac X
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, B⟩ ⟨h_step_hyp_26672, hD, hX⟩
    refine ⟨abelianHeightsDef_798 A B, rfl, ?_, ?_⟩
    · rw [abelian_heights_eq_lem_3078]
      exact mul_ne_zero (by norm_num) (by exact_mod_cast hD)
    · rwa [hfac A B h_step_hyp_26672 hD]
  · rintro ⟨A, B⟩ ⟨h_step_hyp_26672, -, -⟩ ⟨A', B'⟩ ⟨h_deg_eq_hyp, -, -⟩ h
    obtain ⟨rfl, rfl⟩ := huniq A B A' B' h_step_hyp_26672 h_deg_eq_hyp h
    rfl
  · rintro _ ⟨E, rfl, hE, hX⟩
    obtain ⟨A, B, h_step_hyp_26672, hD, polynomial_rings_eq_lem_148⟩ := hex E hE
    refine ⟨(A, B), ⟨h_step_hyp_26672, hD, ?_⟩, polynomial_rings_eq_lem_148⟩
    rwa [← hfac A B h_step_hyp_26672 hD, abelian_heights_eq_lem_2640 hinv polynomial_rings_eq_lem_148]

end Corollaries.ConductorCount
