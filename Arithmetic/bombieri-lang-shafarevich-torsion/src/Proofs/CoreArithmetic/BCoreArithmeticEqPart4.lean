import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.ArtinGalois.PolynomialRingsNs120SchemesCurvesNs922

set_option autoImplicit false

namespace ProjectiveVarieties.B
theorem core_arithmetic_eq_lem_8004 : PolynomialRingsStruct298 → PolynomialRingsStruct240 := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 matrix_linear_le_lem_2338 f _ h u
  obtain ⟨M, _, hM⟩ := matrix_linear_le_lem_2338 Ω T (Nat.card (R ≃ₐ[Ω] R)) f
  exact PolynomialRingsNs120.card_le_of_mvpoly_poly_lem_20 (fun W m => PolynomialRingsNs120.ex (h W m).2.1 (h W m).2.2) (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ SmoothHypersurfaces.IsCoreArithmeticLePred428 O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) M fun y d v => hM y d fun O a σ b => v σ ⟨O, a, b⟩
end ProjectiveVarieties.B
