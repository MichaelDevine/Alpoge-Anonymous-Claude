import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

namespace PolynomialRingsNs1932

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem polynomial_rings_eq_lem_4858 (hF : ProdStruct16) (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r)
    (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R)
    (hden : abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 a) = abelianHeightsDef_36 c x a := by
  have hE : E * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ combinatoricsGraphDef_18 g = 1 := by
    rw [mvpolyPolyDerivDef_4, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (PolynomialRingsStruct460 s r φ) (fun i => abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)) (combinatoricsGraphDef_18 g) 0 E
    (abelianHeightsDef_36 c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [polynomialRingsDef, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end PolynomialRingsNs1932

open PolynomialRingsNs1932 in
theorem abs_lt_lem_150 : PolynomialRingsNs1932 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, WittSubspaceNs422.wittSubspaceDef_20, polynomialRingsDef_670, polynomialRingsDef_1046, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (polynomial_rings_eq_lem_4858 hF P 𝓛 c x E hden _).symm

end Arithmetic2.FixedDegree
