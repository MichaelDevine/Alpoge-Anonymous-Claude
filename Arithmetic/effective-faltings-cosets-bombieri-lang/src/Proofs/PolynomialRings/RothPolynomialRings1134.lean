module
public import Proofs.PolynomialRings.RothSum52
public import Proofs.PolynomialRings.RothPolynomialRings994

@[expose] public section

namespace Arithmetic2.Roth

def polynomialRingsDef_1134 (n d t : ℕ) : ℕ := 32 * n * d ^ 2 * (t + 1)

def polynomialRingsDef_1092 (S N : ℕ) : ℕ := (N + 1) ^ 2 ^ S

def polynomialRingsDef_482 (n d t : ℕ) : ℕ := (d - 1) * (n + 2) * (polynomialRingsDef_1134 n d t + 1)

def polynomialRingsDef_310 (n d t : ℕ) : ℕ := polynomialRingsDef_1092 (2 * (n - 1)) (polynomialRingsDef_1134 n d t) + polynomialRingsDef_482 n d t + 4 * n

def polynomialRingsDef_770 (n d t : ℕ) : ℕ := 6 * polynomialRingsDef_310 n d t + polynomialRingsDef_1134 n d t + 8 * (d + 2)

def polynomialRingsDef_388 (J₀ Q k : ℕ) : ℕ := (J₀ + Q + 1) * (k + 1) ^ 2

def polynomialRingsDef_1066 (C d : ℕ) : ℕ := (C + 1) * (d + 2) ^ 2

def polynomialRingsDef_696 (B : ℕ → ℕ) (n d t : ℕ) : ℕ := polynomialRingsDef_1066 (polynomialRingsDef_388 (B (polynomialRingsDef_770 n d t)) (B (polynomialRingsDef_770 n d t)) (polynomialRingsDef_770 n d t)) d

def polynomialRingsDef_792 (d t : ℕ) : ℕ := 12 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2

def polynomialRingsDef_224 (t : ℕ) : ℕ := 12 * t + 11

def mvpolyPolyPrimeDef_14 (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ := (d + 4) * (C (polynomialRingsDef_792 d t) d (polynomialRingsDef_224 t) + 8 * (d + 2) * (t + 1))

end Arithmetic2.Roth

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def IsMvpolyPolyPropPred188 : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]

def IsMvpolyPolyPropPred134 (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]

def IsMvpolyPolyPropPred64 (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁

def IsMvpolyPolyPropPred90 (p : ℕ) [Fact p.Prime] (n k K h : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (τ : Fin 3 → ℝ)
    (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (fun j => aeval (threeSiteGhzOrWittVar p (fun _ : Fin 3 => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (mvpolyPolyMvpolyDef_88 F j)) τ
      (IsMvpolyPolyPropPred64 γ₀ γ₁)
      (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (IsMvpolyPolyPropPred188 j f)) ^ IsMvpolyPolyPropPred134 K (3 * h) j f) 2,
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin 3 => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (matrixMatrixDef_34 F x y)) P ≠ 0

def IsMvpolyPolyLogExistsPred12 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ artinGaloisDef D ≤ k * (1 + Real.log (PolynomialRingsNs2010 F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
  ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 →
    τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    IsMvpolyPolyPropPred90 p n k K h F x y τ (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))

def IsPolynomialRingsLePred16 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧
    κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)

def IsPolynomialRingsExistsPred358 (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, IsPolynomialRingsLePred16 n d (polynomialRingsDef_770 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      IsMvpolyPolyLogExistsPred12 n d (polynomialRingsDef_770 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

def IsPolynomialRingsEqPred976 : Prop := IsPolynomialRingsExistsPred358 IsPolynomialRingsLePred96

def IsMvpolyPolyLePred12 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsSumEventuallyPred2 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def IsLogCoprimeAbsNeZeroPred (d : ℕ) (κ C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0 →
    C * (1 + Real.log (PolynomialRingsNs2010 F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ) * Real.log (min x y : ℝ) < Real.log |(polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y : ℝ)|

def IsMvpolyPolyNeZeroPred10 : Prop :=
  ∀ (n d k K h e t₀ J₀ Q : ℕ) (κ : ℝ), 3 ≤ d → IsPolynomialRingsLePred16 n d k K h e t₀ κ → IsMvpolyPolyLogExistsPred12 n d k K h e t₀ κ →
    PolynomialRingsNs32 (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0 → IsLogCoprimeAbsNeZeroPred d κ (polynomialRingsDef_388 J₀ Q k) F

def IsMvpolyPolyNeZeroPred14 : Prop :=
  ∀ (d C : ℕ) (κ : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0 → IsLogCoprimeAbsNeZeroPred d κ C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsSumEventuallyPred2 d κ 0 (polynomialRingsDef_1066 C d) F

def IsPolynomialRingsEqPred1420 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, IsMvpolyPolyLePred28 C → IsPolynomialRingsLePred4 (mvpolyPolyPrimeDef_14 C)

end Arithmetic2.Roth
