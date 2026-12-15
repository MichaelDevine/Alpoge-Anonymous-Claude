import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.VAbs186
import Proofs.ArtinGalois.FFramesFrame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.C

open Polynomial WeierstrassCurve.Affine

noncomputable section

def IsInjExistsPred34 : Prop :=
  ∀ (towerBound h_step_hyp_47390 : Type) [Field towerBound] [Field h_step_hyp_47390] [CharZero towerBound] [DecidableEq towerBound] [DecidableEq h_step_hyp_47390]
    (φ : towerBound →+* h_step_hyp_47390) (l : towerBound),
    ∃ m : (CoreArithmeticNs2748 l).toAffine.Point →+ (CoreArithmeticNs2748 (φ l)).toAffine.Point, Function.Injective m ∧
      ∀ (x y : towerBound) (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y),
        ∃ h' : (CoreArithmeticNs2748 (φ l)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h'

def AbelianHeightsStruct194 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    fr.lam ≠ 0 ∧ fr.lam ≠ 1

def BijStruct2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    (∀ (x y : AlgebraicClosure K), (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y →
        (CoreArithmeticNs2748 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) ∧
      (∀ P Q : ArtinGaloisNs1088 W, fr.IsConvexMeasureExistsPred2 (P + Q) = fr.IsConvexMeasureExistsPred2 P + fr.IsConvexMeasureExistsPred2 Q) ∧ Function.Bijective fr.IsConvexMeasureExistsPred2

def AbelianHeightsStruct46 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), (∀ i, σ (fr.e i) = fr.e i) →
    ∀ P : ArtinGaloisNs1088 W,
      wittSubspaceDef_1026 (fr.IsConvexMeasureExistsPred2 (galois_mem_lem_4 W σ P)) = σ (wittSubspaceDef_1026 (fr.IsConvexMeasureExistsPred2 P)) ∧
        F.absDef_186 (fr.IsConvexMeasureExistsPred2 (galois_mem_lem_4 W σ P)) = σ fr.s / fr.s * σ (F.absDef_186 (fr.IsConvexMeasureExistsPred2 P))

def AbelianHeightsStruct168 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    algebraMap K (AlgebraicClosure K) W.j = (CoreArithmeticNs2748 fr.lam).c₄ ^ 3 / (CoreArithmeticNs2748 fr.lam).Δ

def IsAbelianHeightsNeZeroPred10 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ S T : (CoreArithmeticNs2748 l).toAffine.Point, S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      wittSubspaceDef_1026 (S + T) * wittSubspaceDef_1026 (S - T) * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) ^ 2 = (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T - l) ^ 2 ∧
        (wittSubspaceDef_1026 (S + T) + wittSubspaceDef_1026 (S - T)) * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) ^ 2 =
          2 * (wittSubspaceDef_1026 S + wittSubspaceDef_1026 T) * (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T + l) + 4 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 S * wittSubspaceDef_1026 T

def IsDerivEqPred18 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] (l IsCoreArithmeticLtPred36 sqrtDef_2 : towerBound),
    2 * (IsCoreArithmeticLtPred36 + sqrtDef_2) * (IsCoreArithmeticLtPred36 * sqrtDef_2 + l) + 4 * polynomial_rings_le_lem_2 l * IsCoreArithmeticLtPred36 * sqrtDef_2 =
      2 * sqrtDef_2 * (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2 + 2 * (derivative (f l)).eval sqrtDef_2 * (IsCoreArithmeticLtPred36 - sqrtDef_2) + 4 * (f l).eval sqrtDef_2

def IsAbelianHeightsNeZeroPred40 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ T : (CoreArithmeticNs2748 l).toAffine.Point, T ≠ 0 → 2 • T ≠ 0 →
      (f l).eval (wittSubspaceDef_1026 T) ≠ 0 ∧ wittSubspaceDef_1026 (2 • T) = (wittSubspaceDef_1026 T ^ 2 - l) ^ 2 / (4 * (f l).eval (wittSubspaceDef_1026 T))

def IsAbelianHeightsNeZeroPred76 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound) (hl : l ≠ 0), l ≠ 1 →
    ∀ T : (CoreArithmeticNs2748 l).toAffine.Point, T ≠ 0 → T ≠ absDef_32 l hl → wittSubspaceDef_1026 (T + absDef_32 l hl) = l / wittSubspaceDef_1026 T

def IsPolyNeZeroPred : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ S T : (CoreArithmeticNs2748 l).toAffine.Point, S ≠ 0 → T ≠ 0 → wittSubspaceDef_1026 S * wittSubspaceDef_1026 T ≠ l →
      (S + T ≠ 0 → wittSubspaceDef_1026 (S + T) ≠ 0) ∧ (S - T ≠ 0 → wittSubspaceDef_1026 (S - T) ≠ 0) ∧
        Polynomial.C ((wittSubspaceDef_1026 S * wittSubspaceDef_1026 T - l) ^ 2) * (X - Polynomial.C (wittSubspaceDef_1026 (S + T))⁻¹) *
            (X - Polynomial.C (wittSubspaceDef_1026 (S - T))⁻¹) =
          Polynomial.C ((wittSubspaceDef_1026 S * wittSubspaceDef_1026 T - l) ^ 2) * X ^ 2 -
            Polynomial.C (2 * (wittSubspaceDef_1026 S + wittSubspaceDef_1026 T) * (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T + l) + 4 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 S * wittSubspaceDef_1026 T) * X +
            Polynomial.C ((wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) ^ 2)

def IsAbelianHeightsNeZeroPred54 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation towerBound Γ₀) (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (T : (CoreArithmeticNs2748 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (wittSubspaceDef_1026 T) * v (n : towerBound) ^ 2 ≤ max 1 (v l)

def IsNormNeZeroPred22 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (CoreArithmeticNs2748 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖wittSubspaceDef_1026 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

def IsValNeZeroPred10 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (O : ValuationSubring towerBound) (l : towerBound)
    (n : ℕ), 0 < n → O.valuation (2 * (n : towerBound)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (CoreArithmeticNs2748 l).toAffine.Point, n • T = 0 → T ≠ 0 →
      O.valuation (wittSubspaceDef_1026 T) ≤ 1 ∧ O.valuation (V.absDef_186 T) ≤ 1

def IsValNeZeroPred16 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (O : ValuationSubring towerBound) (l : towerBound)
    (n : ℕ), 0 < n → O.valuation (2 * (n : towerBound)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (CoreArithmeticNs2748 l).toAffine.Point, n • T = 0 → T ≠ 0 → 2 • T ≠ 0 →
      O.valuation (V.absDef_186 T) = 1

def IsValNeZeroPred8 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (O : ValuationSubring towerBound) (l : towerBound)
    (n : ℕ), 0 < n → O.valuation (2 * (n : towerBound)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ S T : (CoreArithmeticNs2748 l).toAffine.Point, n • S = 0 → n • T = 0 → S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      O.valuation (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) = 1

def PolynomialRingsNs2338 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (w : AddValuation towerBound (WithTop ℤ))
    (l : towerBound) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (K0 : Subfield towerBound) (e wl : ℕ),
      w (2 * (nat_deg_exists_lem l C : towerBound)) = 0 → w l = ((wl : ℤ) : WithTop ℤ) → 0 < wl → l ∈ K0 →
      (∀ i : ℕ, (CoreArithmeticNs3878 l C).coeff i ∈ K0) →
      (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) →
        ∃ C0 : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point,
          (∀ T, T ∈ C0 ↔ T ∈ C ∧ (T = 0 ∨ w (wittSubspaceDef_1026 T) = 0)) ∧ absDef_32 l hl ∉ C0 ∧
            nat_deg_exists_lem l C * e ≤ 4 * wl * Nat.card C0 ^ 2

def IsSumNeZeroPred6 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C], absDef_32 l hl ∉ C →
      V.artinGaloisDef_1432 l C = (nat_deg_exists_lem l C : towerBound) * l +
        ∑ᶠ T ∈ abelianHeightsDef_522 l C, (2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 (T + absDef_32 l hl) + 3 * wittSubspaceDef_1026 (T + absDef_32 l hl) ^ 2)

def IsCoeffNeZeroPred8 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C], absDef_32 l hl ∉ C →
      ∀ K0 : Subfield towerBound, l ∈ K0 → (∀ i : ℕ, (CoreArithmeticNs3878 l C).coeff i ∈ K0) → V.artinGaloisDef_1432 l C ∈ K0

def IsAbelianHeightsNeZeroPred48 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (w : AddValuation towerBound (WithTop ℤ))
    (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C],
      (∀ T ∈ abelianHeightsDef_522 l C, w (wittSubspaceDef_1026 T) = 0) → w (V.artinGaloisDef_1432 l C) = nat_deg_exists_lem l C • w l

end

end AbelianHeightsNs446.C
