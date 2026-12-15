import Proofs.PolynomialRings.PolynomialRingsNs100MvpolyPolyDiscr
import Proofs.PolynomialRings.CurveHeightsMvpolyPolyNat
import Proofs.PolynomialRings.DPolynomialRingsLePart2
import Proofs.PolynomialRings.PolynomialRingsNs340PolynomialRingsStruct210
import Proofs.PolynomialRings.CurvesAbelianHeightsLe
import Proofs.WittSubspace.MatrixLinearNs2016WittSubspace212

namespace ExplicitBounds.CurveHeights
open Arithmetic2
open D E

def wittSubspaceDef_244 : ℕ → ℕ → ℕ → ℕ := Curves.polynomialRingsDef_746 Curves.IsAbelianHeightsLePred40
def wittSubspaceDef_282 (a N d : ℕ) : ℕ := MatrixLinearNs2016.wittSubspaceDef_782 (Curves.polynomialRingsDef_340
    a N d)

end ExplicitBounds.CurveHeights

noncomputable section
namespace ExplicitBounds.CurveHeights
open Arithmetic2
open E PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section Field
open NumberField Polynomial D
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def IsMvpolyPolyFinrankExistsPred34 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * Curves.polynomialRingsDef_362 G α β lam < AbcStatement.ht t → (J₀ : ℝ) ≤
        AbcStatement.ht t →
    ∃ (J : ℝ) (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_step_hyp_50668 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_step_hyp_50668 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_step_hyp_50668 * Curves.polynomialRingsDef_428 a l * J ∧ h_step_hyp_50668 *
          Curves.polynomialRingsDef_428 a l ≤ 1 / 5) ∧
      (∀ i, (Curves.mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i).totalDegree ≤ Curves.polynomialRingsDef_340 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((Curves.mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i).coeff m : 𝓞 F) : F))) ≤
            J) ∧
        MvPolynomial.eval z (Curves.mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i) = 0) ∧
      artinGaloisDef (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * Curves.polynomialRingsDef_894 a N * h_step_hyp_50668 : ℝ) + 1 / Curves.polynomialRingsDef_340 a N d ≤
          (Curves.polynomialRingsDef_894 a N + 1 : ℕ) * (artinGaloisDef (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ artinGaloisDef M ≤ Curves.polynomialRingsDef_340 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ M →
          Curves.polynomialRingsDef_340 a N d < p →
        ∃ (α' β' : AlgClosureLoc6 p) (h_step_hyp_60558 : ArtinGaloisNs1316 (AlgClosureLoc6 p)), Curves.MvpolyPolyStruct242 a N (ArtinGaloisNs1534.map
            (MvPolynomial.map σ)) ∧
          Curves.PolynomialRingsStruct34 a N ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map
              Curves.wittPrimeDef_8)) α' β' h_step_hyp_60558 ∧
          MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map
              Curves.wittPrimeDef_8))
            (derivative ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map
                Curves.wittPrimeDef_8)))) ≠ 0 ∧
          MvPolynomial.eval ![Curves.wittPrimeDef_8 (σ (z 0)), Curves.wittPrimeDef_8 (σ (z 2))]
            (tensor_liouville_le_lem_2 ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map Curves.wittPrimeDef_8))
              (derivative ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map
                  Curves.wittPrimeDef_8)))) ≠ 0 ∧
          Curves.wittPrimeDef_8 (σ (z 0)) ≠ 0 ∧ Curves.wittPrimeDef_8 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (Curves.mvpolyPolyMvpolyDef_274 (ArtinGaloisNs1534.map (MvPolynomial.map σ)) (σ m0) q) = 0

end Field

section CoreArithmeticNs2644
def IsCoreArithmeticLePred398 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → wittSubspaceDef_282 a N d ≤
    (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ PolynomialRingsNs340.polynomialRingsDef_1110 (wittSubspaceDef_282 a N d) ∧
      2 * PolynomialRingsNs340.polynomialRingsDef_1110 (wittSubspaceDef_282 a N d) + 2 ≤ (15 * a * N * d) ^ 288
def IsWittSubspaceLePred132 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → wittSubspaceDef_244 a N d ≤
    (15 * a * N * d) ^ 40
end CoreArithmeticNs2644

end ExplicitBounds.CurveHeights
