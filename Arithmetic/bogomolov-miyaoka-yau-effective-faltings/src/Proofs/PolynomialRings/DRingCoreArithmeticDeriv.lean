import Proofs.WittSubspace.DMvpolyPolyDiscr
import Proofs.PolynomialRings.DConvexMeasureNs1494

noncomputable section
namespace Arithmetic2.D
open Polynomial NumberField

section Ring
variable {R : Type} [CommRing R]

def CoreArithmeticDerivNs (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def polynomial_rings_prop_lem_1318 (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def mvpolyPolyDerivDef_34 (G u : R[X][X]) : R[X][X] := derivative G * polynomial_rings_prop_lem_1318 u - polynomial_rings_prop_lem_1318 G * derivative u

def mvpolyPolyMvpolyDef_310 (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

def polynomialRingsDef_730 (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def polynomialRingsDef_1028 (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def polynomialRingsDef_182 (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

def derivDef_120 (G u : R[X][X]) : R[X][X] := derivative G * mvpolyPolyDerivDef_34 G u - u * mvpolyPolyDerivDef_34 G (derivative G)

def polynomialRingsDef_742 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def matrixDef_812 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def matrixDef_396 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (polynomialRingsDef_742 a N)) R := fun o c =>
  polynomialRingsDef_182 (Fin.addCases (motive := fun _ => R[X][X]) (fun matrix_linear_eq_lem_2250 => derivDef_120 G (polynomialRingsDef_1028 (polynomialRingsDef_730 (N - 1) (a * N) matrix_linear_eq_lem_2250)))
    (fun mvpolyPolyDef_574 => -(G * polynomialRingsDef_1028 (polynomialRingsDef_730 (2 * N) (2 * a * N) mvpolyPolyDef_574))) c) (polynomialRingsDef_730 (3 * N) (3 * a * N) o)

def matrixDef_508 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (matrixDef_812 a N)) R := fun o c =>
  polynomialRingsDef_182 (Fin.addCases (motive := fun _ => R[X][X]) (fun artinGaloisDef_132 => polynomialRingsDef_1028 (polynomialRingsDef_730 (N - 1) (a * N) artinGaloisDef_132) * G)
    (fun ideal_norm_ideal_iff_lem => polynomialRingsDef_1028 (polynomialRingsDef_730 (N - 1) (a * N) ideal_norm_ideal_iff_lem) * derivative G) c) (polynomialRingsDef_730 (2 * N) (2 * a * N) o)
end Ring

def IsDerivEqPred {K : Type} [Field K] (G u w : K[X][X]) : Prop :=
  derivative G * derivDef_68 G u - u * derivDef_68 G (derivative G) = G * w

def IsDerivExistsPred12 : Prop :=
  ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
    CoreArithmeticDerivNs N (a * N) (G.map (mapRingHom φ)) →
    ((∀ u w : K[X][X], CoreArithmeticDerivNs (N - 1) (a * N) u → CoreArithmeticDerivNs (2 * N) (2 * a * N) w → IsDerivEqPred (G.map (mapRingHom φ)) u w →
        w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
      polynomialRingsDef_742 a N ≤ ((matrixDef_396 a N G).map φ).rank + 1) ∧
    (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], CoreArithmeticDerivNs (N - 1) (a * N) u → CoreArithmeticDerivNs (2 * N) (2 * a * N) w →
      IsDerivEqPred (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative (G.map (mapRingHom φ))) →
      ((matrixDef_396 a N G).map φ).rank + 2 ≤ polynomialRingsDef_742 a N) ∧
    ((∀ x y : K[X][X], CoreArithmeticDerivNs (N - 1) (a * N) x → CoreArithmeticDerivNs (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
      matrixDef_812 a N ≤ ((matrixDef_508 a N G).map φ).rank) ∧
    (∀ x y : K[X][X], CoreArithmeticDerivNs (N - 1) (a * N) x → CoreArithmeticDerivNs (N - 1) (a * N) y →
      x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
      ((matrixDef_508 a N G).map φ).rank < matrixDef_812 a N)

def IsDerivIrredNatDegExistsPred : Prop :=
  DerivIrredStruct2 → ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
    Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
    (∀ u w : L[X][X], u.natDegree ≤ N - 1 → IsDerivEqPred G u w → w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
    (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0)

def IsDerivNatDegExistsPred2 : Prop :=
  NatDegStruct38 → ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
    G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p → ConvexMeasureNs1494 a (a * N : ℕ) G →
    derivative G ≠ 0 ∧
    ((∃ u w : K[X][X], CoreArithmeticDerivNs (N - 1) (a * N) u ∧ CoreArithmeticDerivNs (2 * N) (2 * a * N) w ∧ IsDerivEqPred G u w ∧
        (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
      (∃ x y : K[X][X], CoreArithmeticDerivNs (N - 1) (a * N) x ∧ CoreArithmeticDerivNs (N - 1) (a * N) y ∧ x * G + y * derivative G = 0 ∧
        (x ≠ 0 ∨ y ≠ 0)))

def polynomialRingsDef_518 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

def IsMvpolyPolyLogLePred : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ), 0 ≤ Λ →
    PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 → (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    (∀ i j, Real.log (max 1 (house ((matrixDef_396 a N (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (polynomialRingsDef_518 a N)) ∧
    (∀ i j, Real.log (max 1 (house ((matrixDef_508 a N (mvpolyPolyMvpolyDef_310 ArtinGaloisNs1534) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (polynomialRingsDef_518 a N))

end Arithmetic2.D
