import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs672

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem polynomial_rings_prop_lem_2054 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (l : Fin s ⊕ Fin r) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (artinGaloisDef_50 (γ := γ) (φ := φ) l) = z.x l := by
  simp [abelianHeightsDef_36, artinGaloisDef_50, wittCoeffDef_12]

theorem polynomial_rings_prop_lem_470 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (coreArithmeticDef_2130 (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [abelianHeightsDef_36, coreArithmeticDef_2130, wittCoeffDef_12]

theorem polynomial_rings_prop_lem_1694 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (a : Bool) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (deriv_norm_eventually_lem (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [abelianHeightsDef_36, deriv_norm_eventually_lem, wittCoeffDef_12]

theorem polynomial_rings_prop_lem_932 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [abelianHeightsDef_36, size, wittCoeffDef_12]

theorem polynomial_rings_prop_lem_64 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsPolynomialRingsLePred192 (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [abelianHeightsDef_36, IsPolynomialRingsLePred192, wittCoeffDef_12]

end PolynomialRingsNs672

open PolynomialRingsNs672 in
theorem abs_eq_lem_1026 : PolynomialRingsNs672 := by
  intro hF matrix_eq_zero_lem_168 s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU h_step_hyp_5298
  rw [mvpolyPolyDerivDef_4, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show IsAbsLtPred12 P 𝓛 (.inl l) = artinGaloisDef_50 l from rfl, polynomial_rings_prop_lem_2054]
    exact hU.1 l
  · rw [show IsAbsLtPred12 P 𝓛 (.inr (.inl a)) = deriv_norm_eventually_lem a from rfl, polynomial_rings_prop_lem_1694]
    exact (hU.2.1 a).1
  · rw [show IsAbsLtPred12 P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, polynomial_rings_prop_lem_932]
    exact (hU.2.1 true).2
  · rw [show IsAbsLtPred12 P 𝓛 (.inr (.inr (.inr (.inl j)))) = polynomialRingsDef_1222 P j from rfl,
      (hF s r φ 𝓛.γ F P c (wittCoeffDef_12 z) z fun l k => (polynomial_rings_prop_lem_470 c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show IsAbsLtPred12 P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      IsPolynomialRingsLePred192 j f (i, i) from rfl, polynomial_rings_prop_lem_64]
    exact (hU.2.2 j).2 f i
  · rw [show IsAbsLtPred12 P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = polynomialRingsDef_294 𝓛 from rfl,
      ← matrix_eq_zero_lem_168 s r φ F 𝓛 c (wittCoeffDef_12 z)]
    simpa only [polynomial_rings_prop_lem_2054] using h_step_hyp_5298

end Arithmetic2.FixedDegree
