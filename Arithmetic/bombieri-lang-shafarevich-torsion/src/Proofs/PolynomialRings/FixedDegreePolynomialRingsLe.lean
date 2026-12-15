import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4
open Fintype (card)

namespace PolynomialRingsNs2318

theorem polynomial_rings_le_lem_692 {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (PolynomialRingsStruct460 s r φ) ≤ (g + 2) ^ 3 := by
  simp only [PolynomialRingsStruct460, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem polynomial_rings_prop_lem_410 (hL : CombinatoricsGraphNs518) (hF : IsMvpolyPolyProdEqPred) (hU : PolynomialRingsNs952)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : WittSubspaceNs422 s r φ} {𝓛 : PolynomialRingsNs116 (Fin s) r}
    (hP : IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛) (k : PolynomialRingsStruct460 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : Bounded2 b a) : Bounded2 (b + 9 * (g + 2) ^ 7) (polynomialRingsDef P 𝓛 g k a) := by
  have hc : card (PolynomialRingsStruct460 s r φ) ≤ (g + 2) ^ 3 :=
    polynomial_rings_le_lem_692 (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (IsAbsLtPred12 P 𝓛) a (combinatoricsGraphDef_18 g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (PolynomialRingsStruct460 s r φ) * (combinatoricsGraphDef_18 g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (combinatoricsGraphDef_18 g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have h_eq_hyp_5750 : (g + 2) ^ 3 * (combinatoricsGraphDef_18 g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [combinatoricsGraphDef_18]; ring
  omega

theorem polynomial_rings_le_lem_1590 (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end PolynomialRingsNs2318

open PolynomialRingsNs2318 in
theorem polynomial_rings_le_lem_1262 : PolynomialRingsNs2318 := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_hyp_48100 := polynomial_rings_le_lem_1590 g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : Bounded2 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ WittSubspaceNs120 s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := polynomial_rings_prop_lem_410 hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : polynomialRingsDef P 𝓛 g (fun _ => 0) 1 = mvpolyPolyDerivDef_4 P 𝓛 g := by
      simp [polynomialRingsDef, mvpolyPolyDerivDef_4]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := polynomial_rings_prop_lem_410 hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end Arithmetic2.FixedDegree
