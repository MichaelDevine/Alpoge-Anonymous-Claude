import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.C

open Polynomial WeierstrassCurve.Affine

noncomputable section

def auxDef_13623 : Prop :=
  ∀ (aux_sym_1797 h_step_41886 : Type) [Field aux_sym_1797] [Field h_step_41886] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] [DecidableEq h_step_41886]
    (φ : aux_sym_1797 →+* h_step_41886) (l : aux_sym_1797),
    ∃ m : (aux_sym_7379 l).toAffine.Point →+ (aux_sym_7379 (φ l)).toAffine.Point, Function.Injective m ∧
      ∀ (x y : aux_sym_1797) (h : (aux_sym_7379 l).toAffine.Nonsingular x y),
        ∃ h' : (aux_sym_7379 (φ l)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h'

def weierstrassNumberFieldDef_15 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    fr.lam ≠ 0 ∧ fr.lam ≠ 1

def weierstrassNumberFieldDef_10 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    (∀ (x y : AlgebraicClosure K), (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y →
        (aux_sym_7379 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) ∧
      (∀ P Q : aux_sym_3628 W, fr.aux_sym_283 (P + Q) = fr.aux_sym_283 P + fr.aux_sym_283 Q) ∧ Function.Bijective fr.aux_sym_283

def weierstrassNumberFieldAlgHomDef_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), (∀ i, σ (fr.e i) = fr.e i) →
    ∀ P : aux_sym_3628 W,
      aux_sym_10735 (fr.aux_sym_283 (aux_sym_7594 W σ P)) = σ (aux_sym_10735 (fr.aux_sym_283 P)) ∧
        F.aux_sym_3429 (fr.aux_sym_283 (aux_sym_7594 W σ P)) = σ fr.s / fr.s * σ (F.aux_sym_3429 (fr.aux_sym_283 P))

def weierstrassNumberFieldAlgHomDef_8 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    algebraMap K (AlgebraicClosure K) W.j = (aux_sym_7379 fr.lam).c₄ ^ 3 / (aux_sym_7379 fr.lam).Δ

def auxDef_1944 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ S T : (aux_sym_7379 l).toAffine.Point, S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      aux_sym_10735 (S + T) * aux_sym_10735 (S - T) * (aux_sym_10735 S - aux_sym_10735 T) ^ 2 = (aux_sym_10735 S * aux_sym_10735 T - l) ^ 2 ∧
        (aux_sym_10735 (S + T) + aux_sym_10735 (S - T)) * (aux_sym_10735 S - aux_sym_10735 T) ^ 2 =
          2 * (aux_sym_10735 S + aux_sym_10735 T) * (aux_sym_10735 S * aux_sym_10735 T + l) + 4 * aux_decl_67 l * aux_sym_10735 S * aux_sym_10735 T

def auxDef_13301 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] (l aux_sym_4665 aux_sym_1703 : aux_sym_1797),
    2 * (aux_sym_4665 + aux_sym_1703) * (aux_sym_4665 * aux_sym_1703 + l) + 4 * aux_decl_67 l * aux_sym_4665 * aux_sym_1703 =
      2 * aux_sym_1703 * (aux_sym_4665 - aux_sym_1703) ^ 2 + 2 * (derivative (f l)).eval aux_sym_1703 * (aux_sym_4665 - aux_sym_1703) + 4 * (f l).eval aux_sym_1703

def evalDef_12 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ T : (aux_sym_7379 l).toAffine.Point, T ≠ 0 → 2 • T ≠ 0 →
      (f l).eval (aux_sym_10735 T) ≠ 0 ∧ aux_sym_10735 (2 • T) = (aux_sym_10735 T ^ 2 - l) ^ 2 / (4 * (f l).eval (aux_sym_10735 T))

def auxDef_11028 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797) (hl : l ≠ 0), l ≠ 1 →
    ∀ T : (aux_sym_7379 l).toAffine.Point, T ≠ 0 → T ≠ aux_sym_390 l hl → aux_sym_10735 (T + aux_sym_390 l hl) = l / aux_sym_10735 T

def polyDef_80 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ S T : (aux_sym_7379 l).toAffine.Point, S ≠ 0 → T ≠ 0 → aux_sym_10735 S * aux_sym_10735 T ≠ l →
      (S + T ≠ 0 → aux_sym_10735 (S + T) ≠ 0) ∧ (S - T ≠ 0 → aux_sym_10735 (S - T) ≠ 0) ∧
        Polynomial.C ((aux_sym_10735 S * aux_sym_10735 T - l) ^ 2) * (X - Polynomial.C (aux_sym_10735 (S + T))⁻¹) *
            (X - Polynomial.C (aux_sym_10735 (S - T))⁻¹) =
          Polynomial.C ((aux_sym_10735 S * aux_sym_10735 T - l) ^ 2) * X ^ 2 -
            Polynomial.C (2 * (aux_sym_10735 S + aux_sym_10735 T) * (aux_sym_10735 S * aux_sym_10735 T + l) + 4 * aux_decl_67 l * aux_sym_10735 S * aux_sym_10735 T) * X +
            Polynomial.C ((aux_sym_10735 S - aux_sym_10735 T) ^ 2)

def valuationDef_19 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation aux_sym_1797 Γ₀) (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (T : (aux_sym_7379 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (aux_sym_10735 T) * v (n : aux_sym_1797) ^ 2 ≤ max 1 (v l)

def complexNormDef_40 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (aux_sym_7379 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖aux_sym_10735 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

def auxDef_10903 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (O : ValuationSubring aux_sym_1797) (l : aux_sym_1797)
    (n : ℕ), 0 < n → O.valuation (2 * (n : aux_sym_1797)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (aux_sym_7379 l).toAffine.Point, n • T = 0 → T ≠ 0 →
      O.valuation (aux_sym_10735 T) ≤ 1 ∧ O.valuation (V.aux_sym_3429 T) ≤ 1

def auxDef_14119 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (O : ValuationSubring aux_sym_1797) (l : aux_sym_1797)
    (n : ℕ), 0 < n → O.valuation (2 * (n : aux_sym_1797)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (aux_sym_7379 l).toAffine.Point, n • T = 0 → T ≠ 0 → 2 • T ≠ 0 →
      O.valuation (V.aux_sym_3429 T) = 1

def auxDef_10434 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (O : ValuationSubring aux_sym_1797) (l : aux_sym_1797)
    (n : ℕ), 0 < n → O.valuation (2 * (n : aux_sym_1797)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ S T : (aux_sym_7379 l).toAffine.Point, n • S = 0 → n • T = 0 → S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      O.valuation (aux_sym_10735 S - aux_sym_10735 T) = 1

def aux_sym_11020 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (w : AddValuation aux_sym_1797 (WithTop ℤ))
    (l : aux_sym_1797) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (K0 : Subfield aux_sym_1797) (e wl : ℕ),
      w (2 * (aux_sym_61 l C : aux_sym_1797)) = 0 → w l = ((wl : ℤ) : WithTop ℤ) → 0 < wl → l ∈ K0 →
      (∀ i : ℕ, (aux_sym_10647 l C).coeff i ∈ K0) →
      (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) →
        ∃ C0 : AddSubgroup (aux_sym_7379 l).toAffine.Point,
          (∀ T, T ∈ C0 ↔ T ∈ C ∧ (T = 0 ∨ w (aux_sym_10735 T) = 0)) ∧ aux_sym_390 l hl ∉ C0 ∧
            aux_sym_61 l C * e ≤ 4 * wl * Nat.card C0 ^ 2

def sumDef_61 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C], aux_sym_390 l hl ∉ C →
      V.aux_sym_9676 l C = (aux_sym_61 l C : aux_sym_1797) * l +
        ∑ᶠ T ∈ auxDef_8330 l C, (2 * aux_decl_67 l * aux_sym_10735 (T + aux_sym_390 l hl) + 3 * aux_sym_10735 (T + aux_sym_390 l hl) ^ 2)

def subfieldCoeffDef_2 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C], aux_sym_390 l hl ∉ C →
      ∀ K0 : Subfield aux_sym_1797, l ∈ K0 → (∀ i : ℕ, (aux_sym_10647 l C).coeff i ∈ K0) → V.aux_sym_9676 l C ∈ K0

def auxDef_7211 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (w : AddValuation aux_sym_1797 (WithTop ℤ))
    (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C],
      (∀ T ∈ auxDef_8330 l C, w (aux_sym_10735 T) = 0) → w (V.aux_sym_9676 l C) = aux_sym_61 l C • w l

end

end aux_sym_8266.C
