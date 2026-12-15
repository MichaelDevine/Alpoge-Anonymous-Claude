import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

namespace PolynomialRingsNs974

theorem polynomial_rings_prop_lem_1906 {s r : ℕ} {φ γ R : Type} [CommRing R] (P : WittSubspaceNs422 s r φ) (c : γ → R)
    (x : WittSubspaceNs120 s r φ → R) (z : CoreArithmeticNs64 s r φ R)
    (hν : ∀ l k, z.ν l k = abelianHeightsDef_36 c x (coreArithmeticDef_2130 l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    abelianHeightsDef_36 c x (P.matrixDef_10 (polynomialRingsDef_908 (γ := γ)) j l k) = P.matrixDef_10 z j l k := by
  unfold WittSubspaceNs422.matrixDef_10
  split_ifs <;> simp [polynomialRingsDef_908, hν]

end PolynomialRingsNs974

theorem det_eq_lem_64 : PolynomialRingsNs974 := by
  intro s r φ γ R _ P c x z hν
  refine ⟨PolynomialRingsNs974.polynomial_rings_prop_lem_1906 P c x z hν, fun j => ?_⟩
  rw [polynomialRingsDef_1222, RingHom.map_det]
  congr 1
  ext a b
  simp [PolynomialRingsNs974.polynomial_rings_prop_lem_1906 P c x z hν]

end Arithmetic2.FixedDegree
