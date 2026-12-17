module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix40
public import Proofs.Calculus.LinIndepZmodPrime

@[expose] public section

namespace AuxNs3019

open Real UpperHalfPlane

theorem aux_lem_19463 : complexDef_97 := by
  intro τ μ L hμ h₁ h₂
  have hL : L = AuxNs3823.AuxNs460.complexDef_210 τ μ hμ := by
    obtain ⟨ω₁, ω₂, h⟩ := L
    simp only at h₁ h₂
    subst h₁ h₂
    simp only [AuxNs3823.AuxNs460.complexDef_210, PeriodPair.mk.injEq, and_true]
    ring
  subst hL
  exact ⟨AuxNs3823.AuxNs460.eq_of_complex_lem_687 τ μ hμ,
    AuxNs3823.AuxNs460.eq_of_complex_lem_448 τ μ hμ⟩

end AuxNs3019
