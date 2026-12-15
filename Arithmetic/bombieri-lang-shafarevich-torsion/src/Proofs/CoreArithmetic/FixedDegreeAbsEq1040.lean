import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

theorem abs_eq_lem_1040 : IsPolynomialRingsEqPred1636 := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs matrix_linear_mem_lem_1702 hra hl hi IsTensorLiouvillePropPred10 hcol h_eq_hyp_1620
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (matrix_linear_mem_lem_1702 j f q)
  · rcases o with _ | j
    · exact hF _ _ (IsTensorLiouvillePropPred10 f)
    · exact hF _ _ (h_eq_hyp_1620 j f)

end Arithmetic2.FixedDegree
