module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly12

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def finsetDef_423 (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    fun x => x.1 * x.2.2 = m ∧ x.2.1 < x.2.2

noncomputable def iSupDef_5 (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

def polyZmodPrimeDef_2 : Prop :=
  ∀ l : ℕ, l.Prime → ∃ F : Polynomial ℤ, F.natDegree = 2 * l ∧ F.leadingCoeff = -1 ∧
    F.map (Int.castRingHom (ZMod l)) = -(Polynomial.X ^ l - Polynomial.X) ^ 2 ∧
    ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ finsetDef_423 l, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (aux_sym_10519 τ) = ∏ x ∈ finsetDef_423 l, (aux_sym_10519 τ - aux_sym_10519 (pt x))

def polyComplexEvalDef_6 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ IsSquare m → ∃ F : Polynomial ℤ, IsUnit F.leadingCoeff ∧
    ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ finsetDef_423 m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (aux_sym_10519 τ) = ∏ x ∈ finsetDef_423 m, (aux_sym_10519 τ - aux_sym_10519 (pt x))

def matrixDetComplexDef_44 : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℤ), ¬ IsSquare A.det → ∀ τ : ℍ,
    (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1) → IsIntegral ℤ (aux_sym_10519 τ)

def complexLogSumDef_2 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ τ : ℍ, τ ∈ ModularGroup.fd → τ.im ≤ 2 → ∀ pt : ℕ × ℕ × ℕ → ℍ,
    (∀ x ∈ finsetDef_423 m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
    ∑ x ∈ finsetDef_423 m, iSupDef_5 (pt x) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m)

end AuxNs3019
