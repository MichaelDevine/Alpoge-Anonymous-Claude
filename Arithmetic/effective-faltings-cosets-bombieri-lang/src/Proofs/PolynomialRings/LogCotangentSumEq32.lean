module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialRingsNs564
open MvPolynomial

variable {E ι : Type} [Field E] [Fintype ι] {r : ℕ}

def sum_eq_lem_32 (ℓ : Fin r → ι → E) (k : Fin r) : MvPolynomial ι E := ∑ i, C (ℓ k i) * X i

def mvpolyPolySumDef_44 (t : ι → ℕ) : MvPolynomial ι E := ∑ i, (t i : MvPolynomial ι E) * X i

def mvpolyPolyAbsDef_2 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial ι E :=
  P.eval₂ (aeval (sum_eq_lem_32 ℓ)).toRingHom (mvpolyPolySumDef_44 t)

theorem sum_eq_of_mvpoly_poly_lem_72 {A : Type} [CommRing A] [Algebra E A] (ℓ : Fin r → ι → E)
    (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (z : ι → A) :
    aeval z (mvpolyPolyAbsDef_2 ℓ P t) =
      P.eval₂ (aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i).toRingHom (∑ i, (t i : A) * z i) := by
  rw [mvpolyPolyAbsDef_2, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · have key : (aeval z).comp (aeval (sum_eq_lem_32 ℓ)) = aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i := by
      rw [comp_aeval]
      congr 1
      funext k
      simp [sum_eq_lem_32]
    rw [← key]
    rfl
  · simp [mvpolyPolySumDef_44]

def IsMatrixLinearLePred68 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (2 * (2 * m + 1) ^ (m + 1) + 2) + (2 * m + 1) ^ (m + 1))

def IsCoeffNatDegTotDegLePred (G : ℕ → ℕ) (g : ℕ) : ℕ := G (G (G g))

def fourCycleEndpoints (G : ℕ → ℕ) (g : ℕ) : ℕ := IsCoeffNatDegTotDegLePred G g ^ g

def polynomialRingsDef_208 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (fourCycleEndpoints G g * g + IsCoeffNatDegTotDegLePred G g)

def polynomialRingsDef_804 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (polynomialRingsDef_208 G g)

def cardAbsDef (G : ℕ → ℕ) (g : ℕ) : ℕ := IsMatrixLinearLePred68 G (polynomialRingsDef_804 G g)

def cardDef_50 (G : ℕ → ℕ) (g : ℕ) : ℕ := G ((cardAbsDef G g + 2) ^ (cardAbsDef G g + 4))

end PolynomialRingsNs564
end Corollaries.LogCotangent
