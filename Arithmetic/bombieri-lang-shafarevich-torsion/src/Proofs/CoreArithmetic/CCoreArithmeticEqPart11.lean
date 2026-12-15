import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.ArtinGalois.PolynomialRingsNs120SchemesCurvesNs922
import Proofs.ArtinGalois.PolynomialRingsNs128ArtinGalois56
set_option autoImplicit false

namespace ProjectiveVarieties.C
open ProjectiveVarieties.B

theorem core_arithmetic_eq_lem_12546 : PolynomialRingsStruct340 → CardStruct68 := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 c 𝓛 hL hc h u
  obtain ⟨_, hc⟩ := PolynomialRingsNs128.fin hc
  have ex := fun W m => PolynomialRingsNs120.ex (h W m).2.1 (h W m).2.2
  exact PolynomialRingsNs128.card_le_of_mvpoly_poly_lem_20 (V := fun σ α => ∀ a, α (algebraMap Ω R a) = algebraMap Ω R (σ a)) (fun σ τ α β p q a => (congrArg β (p a)).trans (q _))
    (fun W m => (ex W m).1.elim fun κ p => p.elim fun B b => ⟨κ, B, b, fun σ α l => PolynomialRingsNs120.co B b l⟩) (fun W m => (ex W m).2) (fun W W' σ α β l l' => PolynomialRingsNs120.polynomial_rings_prop_lem_664 (W := W) (W' := W') l l')
    (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ SmoothHypersurfaces.IsCoreArithmeticLePred428 O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) hc fun L d v => hL L d fun y n O a σ b => v y n σ ⟨O, a, b⟩
end ProjectiveVarieties.C
