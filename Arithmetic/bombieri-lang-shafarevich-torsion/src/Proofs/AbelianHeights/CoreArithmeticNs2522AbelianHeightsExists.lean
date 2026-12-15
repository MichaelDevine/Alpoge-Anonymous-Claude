import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs2794
import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K SchemesCurvesGaloisNs4 AlgebraicGeometry Matrix Height Module

def IsAbelianHeightsExistsPred38 {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} (P : ArtinGaloisNs1088 A (RingHom.id K)) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j : ℕ, ⊤ ≤ (j • P).artinGaloisDef_16 ⁻¹ᵁ O

def IsFinrankMatrixLePred (g N d c : ℕ) : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (σ : K →+* ℂ) (U : _)
  (t : Fin g → _) (u : _ →+ ArtinGaloisNs1088 A σ) (Ω T : Matrix (Fin g) (Fin g) ℂ) (P : ArtinGaloisNs1088 A (RingHom.id K)) (a : V (Fin g)),
  finrank ℚ K ≤ d → dim A = g → SchemesCurvesStruct78 (U := U) t u → MatrixLinearNs1282 Ω → T.det ≠ 0 →
  (∀ v, u (T *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin g → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
  u (T *ᵥ convex_measure_exists_lem_240 Ω a) = ArtinGaloisNs1088.map A σ σ.comp_id P → IsAbelianHeightsExistsPred38 P →
  ∃ (L : AlgClosureLoc10) (_ : NumberField L) (o : ArtinGaloisNs2794 g N L), finrank ℚ L ≤ c ∧ o.Ω = Ω ∧ o.a = N • a ∧
    (∃ η, o.AbelianHeightsNs536 η) ∧ ∀ η, o.AbelianHeightsNs536 η → 1 + logHeight (o.y 0) ≤ c * η

def IsAbelianHeightsExistsPred84 : Prop := WittSubspaceNs424.PolynomialRingsNs1034 →
  ∀ g N d : ℕ, g ≠ 0 → 2 * coreArithmeticDef_1530 g ≤ N → 8 ∣ N → ∃ c, IsFinrankMatrixLePred g N d c

end CoreArithmeticNs2522
