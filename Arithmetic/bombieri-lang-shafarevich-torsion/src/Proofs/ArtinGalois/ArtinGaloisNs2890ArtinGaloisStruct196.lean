import Proofs.MatrixLinear.ArtinGaloisNs3042ArtinGaloisNs3144

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisNs2890
open IntermediateField ArtinGaloisNs3042 PolynomialRingsNs

def ArtinGaloisStruct196 : Prop := ∀ (Ω B : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Fintype B] (n : ℕ) (D : Fin n → Derivation ArtinGaloisStruct462 Ω Ω)
  (y : Fin n → Ω) (u : B → Fin n → Ω), (∀ a b, D a (y b) = if a = b then 1 else 0) → (∀ β, IsInfPlaceFinPlaceExistsPred4 D (u β) ≠ 0) →
  (∀ β i, IsAlgebraic (adjoin ArtinGaloisStruct462 (Set.range y)) (u β i)) → ∀ ε : ℝ, 0 < ε →
    (∀ β, IsInfPlaceFinPlaceExistsPred4 D (u β) ∈ Subfield.closure (Set.range (IsMatrixLinearExistsPred634 y u))) ∧
    ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (IsMatrixLinearExistsPred634 y u))) ∧ ∃ C : ℕ, ∀ (F : Type) [Field F]
      [NumberField F] (z : Arithmetic2.V.CoreArithmeticNs62 Ω F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        artin_galois_lt_of_sum_lem (fun w => Real.log (norm_integral_eq_of_measurable_lem w)) (fun β => z.val (IsInfPlaceFinPlaceExistsPred4 D (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * Height.logHeight (fun o => z.val (IsMatrixLinearExistsPred634 y u o)) +
            C * (Module.finrank ℚ F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr F : ℝ)|)

end ArtinGaloisNs2890
