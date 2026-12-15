module
public import Proofs.MatrixLinear.RothMvpolyPoly1302
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def IsMvpolyPolySqrtExistsPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d ν : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), WittSubspaceNs82 d F → 3 ≤ d → 1 ≤ ν →
    (d + ν + 2) ^ 5 < p → WittSubspaceNs1056.ArtinGaloisNs210 p 1 1 F → ¬ (p : ℤ) ∣ x * y * polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y →
    ∃ (E : ℝ) (B : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 2)),
      E ≤ (d + ν + 2) ^ 3 + Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ∧
      B ∈ IsSubmoduleAbsLePred p (wittPrimeDef_20 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (E - ((d + ν + 2) ^ 3 : ℕ)) ∧
      IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈ submoduleAbsDef_16 p (wittPrimeDef_20 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 E ∧
      IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈
        idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 2) 2 (wittIdealPrimeDef p 2 F) ν ∧
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 2) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) ![x, y])
        (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ ((d + ν + 2) ^ 3) * B) ≠ 0

def IsMvpolyPolyPrimeEqZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : PolynomialRingsStruct234 R → ℤ)
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n), 1 ≤ n → (∀ j, eval z (mvpolyPolyAbsDef_42 F R j) = 0) →
    P ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) * IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct234 R => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P = 0

def IsMvpolyPolyPrimeEqPred16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)),
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyPrimeDef_20 r F x y))
      (primeDef_244 p n (r ^ 2 + 1) A) = ev (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) ![x, y]) A

def IsSqrtLePred6 : Prop :=
  WittSubspaceNs1056.IsMvpolyPolyLogExistsPred10 → IsMvpolyPolySqrtExistsPred2 → IsMvpolyPolyPrimeLePred28 → IsMvpolyPolySubmoduleLePred4 → IsMvpolyPolySubmoduleLePred2 → IsMvpolyPolyPrimeEqZeroPred → IsMvpolyPolyPrimeEqPred16 → IsMatrixLinearLePred6 → IsPrimeCoprimeNeZeroPred2 → IsCoprimeNeZeroPred →
    IsMvpolyPolyPrimeDvdPred → ∀ (d k r ν e h : ℕ), 3 ≤ d → 3 ≤ ν → (d + ν + 2) ^ 5 ≤ k → 8 * d * (d + 1) ≤ k → 2 ≤ r →
      (r ^ 2 + 1) * ((d + ν + 2) ^ 3 + e) ≤ k → Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e →
      IsMvpolyPolyLogExistsPred6 2 d k r ((d + ν + 2) ^ 3) h e ν

def IsSqrtExistsPred14 : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ h e ν : ℕ, IsPolynomialRingsLePred118 2 d (polynomialRingsDef_190 2 d t) (polynomialRingsDef_418 2 d t) ((d + ν + 2) ^ 3) h e ν (κ + 1 / ((t : ℝ) + 1))
        (1 / ((t : ℝ) + 1)) ∧
      3 ≤ ν ∧ (d + ν + 2) ^ 5 ≤ polynomialRingsDef_190 2 d t ∧ 8 * d * (d + 1) ≤ polynomialRingsDef_190 2 d t ∧
      Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e

theorem polynomial_rings_prop_lem_1090 (hN : IsSqrtExistsPred14) (hA : IsSqrtLePred6) (hB : WittSubspaceNs1056.IsMvpolyPolyLogExistsPred10) (hR : IsMvpolyPolySqrtExistsPred2)
    (hS : IsMvpolyPolyPrimeLePred28) (hY : IsMvpolyPolySubmoduleLePred4) (hE : IsMvpolyPolySubmoduleLePred2) (IsConvexMeasureExistsPred82 : IsMvpolyPolyPrimeEqZeroPred) (hM : IsMvpolyPolyPrimeEqPred16) (h1 : IsMatrixLinearLePred6)
    (h2 : IsPrimeCoprimeNeZeroPred2) (h3 : IsCoprimeNeZeroPred) (h4 : IsMvpolyPolyPrimeDvdPred) : IsSqrtExistsPred8 := by
  intro d t hd κ hκ hβ
  obtain ⟨h, e, ν, hG, hν, h5, h_dvd_hyp_98, he⟩ := hN d t hd κ hκ hβ
  exact ⟨_, h, e, ν, hG, hA hB hR hS hY hE IsConvexMeasureExistsPred82 hM h1 h2 h3 h4 d _ _ ν e h hd hν h5 h_dvd_hyp_98 hG.2.2.2.2.2.2.2.2.2.2.2.1
    hG.2.2.2.2.2.2.2.2.2.1 he⟩

end Arithmetic2.Roth
