import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.PolynomialRings.PolynomialRingsNs360AlgebraicNumbers
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs494

open NumberField MvPolynomial

noncomputable section

def derivMvpolyPolyDef {K σ : Type} [Field K] (F : MvPolynomial (Option σ) ℤ) (x y : Option σ → K) (i : Option σ) : K :=
  y i * aeval x (pderiv i F) / (y none * aeval x (pderiv none F))

def MvpolyPolyDerivStruct38 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (l : k), l ≠ 0 → l ≠ 1 →
    ∀ (σ : Type) [Fintype σ] (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    ∃ (G : MvPolynomial σ ℤ) (A : ℝ) (B : ℕ), G ≠ 0 ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] (x y : Option σ → K),
        (∀ i, y i ^ 2 = x i * (x i - 1) * (x i - algebraMap k K l)) → aeval x F = 0 →
        y none * aeval x (pderiv none F) ≠ 0 → aeval (fun s => x (some s)) G ≠ 0 → ∀ i,
          AbelianHeightsNs446.affineHeight (derivMvpolyPolyDef F x y i) ≤ ε * ∑ j, AbelianHeightsNs446.affineHeight (x j) +
            A * (AbelianHeightsNs446.discrFinrankLogDef K + (Module.finrank ℚ K : ℝ) ^ B)

structure AbelianHeightsStruct160 where
  l : ℂ
  L : PeriodPair
  alg : IsAlgebraic ℚ l
  artin_galois_exists_lem_382 : l ≠ 0
  artin_galois_ne_zero_lem_546 : l ≠ 1
  g2 : L.g₂ = 4 / 3 * (l ^ 2 - l + 1)
  coreArithmeticDef_2204 : L.g₃ = 4 / 27 * ((l + 1) * (l - 2) * (2 * l - 1))

variable (E : AbelianHeightsStruct160)

def abelianHeightsDef_14 (z : ℂ) : ℂ := E.L.weierstrassP z + (1 + E.l) / 3

def derivDef_4 (z : ℂ) : ℂ := E.L.derivWeierstrassP z / 2

def core_arithmetic_eq_zero_lem_70 {n : ℕ} (z : Fin n → ℂ) : Fin (n + n) → ℂ := Fin.append (fun i => abelianHeightsDef_14 E (z i)) fun i => derivDef_4 E (z i)

def IsSumMemPred10 {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) (α : Fin n → ℂ) : Prop :=
  (∀ i, ∀ w ∈ E.L.lattice, α i * w ∈ E.L.lattice) ∧
    ∀ z : Fin n → ℂ, (∀ i, z i ∉ E.L.lattice) → core_arithmetic_eq_zero_lem_70 E z ∈ Y → ∑ i, α i * z i ∈ E.L.lattice

def mvpolyPolyIdealDef_108 {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {α : Fin n → ℂ | IsSumMemPred10 E Y α})

def Sub (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, X (Fin.natAdd n i) ^ 2 -
    X (Fin.castAdd n i) * (X (Fin.castAdd n i) - 1) * (X (Fin.castAdd n i) - C E.l) ∈ q

def defect (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : ℤ :=
  (n : ℤ) - (mvpolyPolyIdealDef_108 E (PolynomialRingsNs360.mvpolyPolyDef_1024 q) : ℤ) - (TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q : ℤ)

def IsMvpolyPolyIdealExistsPred86 : Prop :=
  MvpolyPolyDerivStruct38 → ∀ (E : AbelianHeightsStruct160) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (n + n)) ℂ)),
      (∀ q ∈ Qs, Sub E n q ∧ p ≤ q ∧ defect E n q < e) ∧
        ∀ q, Sub E n q → p ≤ q → defect E n q < e → ∃ q' ∈ Qs, q' ≤ q

def IsMvpolyPolyIdealLePred22 : Prop :=
  MvpolyPolyDerivStruct38 → ∀ (E : AbelianHeightsStruct160) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    {q | Sub E n q ∧ p ≤ q ∧ ∀ q', Sub E n q' → p ≤ q' → q' < q → defect E n q < defect E n q'}.Finite

def IsAbelianHeightsExistsPred244 : Prop := ∀ l : ℂ, IsAlgebraic ℚ l → l ≠ 0 → l ≠ 1 → ∃ E : AbelianHeightsStruct160, E.l = l

end

end AbelianHeightsNs494
