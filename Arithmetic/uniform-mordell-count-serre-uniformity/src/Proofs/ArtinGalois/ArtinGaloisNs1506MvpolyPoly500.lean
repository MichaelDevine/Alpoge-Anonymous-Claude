module
public import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506

open AbcStatement Real Module Matrix MvPolynomial
open scoped Classical

variable {p : ℕ}

abbrev mvpolyPolyDef_500 (p : ℕ) : Type := Option (Bool × (Fin 2 → ZMod 2) × (Fin 2 → ZMod p))

noncomputable def derivAbsDef (Λ : PeriodPair) : mvpolyPolyDef_500 p → ℂ
  | none => Λ.g₂ / 2
  | some (false, h, a) => Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a)
  | some (true, h, a) => Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a)

def mvpolyPolyMatrixDef_82 (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : Fin 3 → mvpolyPolyDef_500 p :=
  ![some (false, h, a), some (true, h, a), none]

noncomputable def mvpolyPolyMvpolyDef_100 (Q : ℕ → MvPolynomial (Fin 3) ℤ) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (a k : ℕ) [NeZero p] : MvPolynomial (mvpolyPolyDef_500 p) ℤ :=
  ∑ m : Matrix (Fin 2) (Fin 2) (ZMod p),
    (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none)) *
      ∑ r ∈ Finset.range (k + 1), C ((k.choose r * a ^ (k - r) : ℕ) : ℤ) *
        rename (mvpolyPolyMatrixDef_82 ![1, 0] (m 0)) (Q r) * rename (mvpolyPolyMatrixDef_82 ![0, 1] (m 1)) (Q (k - r))

def mvpolyPolyDef_242 (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : mvpolyPolyDef_500 p → mvpolyPolyDef_500 p
  | none => none
  | some (e, h, a) => some (e, h, a ᵥ* g)

def computable_eq_lem_26 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

def CoreArithmeticNs3536 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a : Fin 2 → ZMod p), 3 ≤ p →
    matrixZmodZmodDef_12 Λ ![1, 0] a ∉ Λ.lattice ∧ matrixZmodZmodDef_12 Λ ![0, 1] a ∉ Λ.lattice

def IsMatrixPrimeSumLePred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a : ℂ) (k : ℕ),
    3 ≤ p → matrixZmodDef_36 Λ c ![1, a] k = ∑ m, c m * ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℂ) * a ^ (k - r) * iteratedDeriv r Λ.weierstrassP (matrixZmodZmodDef_12 Λ ![1, 0] (m 0)) *
        iteratedDeriv (k - r) Λ.weierstrassP (matrixZmodZmodDef_12 Λ ![0, 1] (m 1))

def IsArtinGaloisEqPred1450 : Prop := CoreArithmeticNs3536 → IsMatrixPrimeSumLePred2

def IsMvpolyPolyMatrixLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → (∀ r, ∀ z ∉ Λ.lattice, iteratedDeriv r Λ.weierstrassP z =
      aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] (Q r)) →
    matrixZmodDef_36 Λ (∑ i, (b i : ℂ) • fun m => sumZmodDef_8 Λ (S i m)) ![1, (a : ℕ)] k =
      aeval (derivAbsDef Λ) (mvpolyPolyMvpolyDef_100 Q S b a k)

def IsArtinGaloisEqPred676 : Prop := CoreArithmeticNs3536 → IsMatrixPrimeSumLePred2 → IsMvpolyPolyMatrixLePred

def PrimePrimeStruct8 : Prop :=
  ∀ (σ τ : Type) (f : σ → τ),
    (∀ (ι : Type) (s : Finset ι) (P : ι → MvPolynomial σ ℤ), computable_eq_lem_26 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, computable_eq_lem_26 (P i)) ∧
    (∀ P Q : MvPolynomial σ ℤ, computable_eq_lem_26 (P * Q) ≤ computable_eq_lem_26 P * computable_eq_lem_26 Q) ∧
    (∀ P : MvPolynomial σ ℤ, computable_eq_lem_26 (rename f P) ≤ computable_eq_lem_26 P) ∧
    (∀ c : ℤ, computable_eq_lem_26 (C c : MvPolynomial σ ℤ) = c.natAbs) ∧ ∀ i : σ, computable_eq_lem_26 (X i : MvPolynomial σ ℤ) = 1

def IsMvpolyPolyMatrixLePred6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    (∀ r, (Q r).totalDegree ≤ r + 1 ∧ computable_eq_lem_26 (Q r) ≤ 7 ^ r * r.factorial) → N ≤ p ^ 4 →
    (∀ i, |b i| ≤ 2 ^ T) → a ≤ T → k < T →
      (mvpolyPolyMvpolyDef_100 Q S b a k).totalDegree ≤ T + 3 ∧
        computable_eq_lem_26 (mvpolyPolyMvpolyDef_100 Q S b a k) ≤ 7 * p ^ 10 * (14 * T ^ 2) ^ T

def IsArtinGaloisEqPred346 : Prop := PrimePrimeStruct8 → IsMvpolyPolyMatrixLePred6

def PolynomialRingsNs1956 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)), IsUnit g → (∀ i m, S i (m * g) = (S i m).image (· ᵥ* g)) →
      rename (mvpolyPolyDef_242 g) (mvpolyPolyMvpolyDef_100 Q S b a k) = mvpolyPolyMvpolyDef_100 Q S b a k

def IsArtinGaloisMemPred64 : Prop :=
  ∀ (L : IntermediateField ℚ Algebraic2) (x : Algebraic2), (∀ σ ∈ L.fixingSubgroup, σ x = x) → x ∈ L

def IsMvpolyPolyMatrixExistsPred144 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic2) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    IsMatrixZmodPropPred4 L j Λ A → (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
      ∃ γ : L, ((γ : Algebraic2) : ℂ) = aeval (derivAbsDef Λ) (mvpolyPolyMvpolyDef_100 Q S b a k)

def ArtinGaloisNs2464 : Prop := IsArtinGaloisMemPred64 → PolynomialRingsNs1956 → IsMvpolyPolyMatrixExistsPred144

def CoreArithmeticNs1414 : Prop :=
  ∀ (d p T : ℕ) (h : ℝ), 1 ≤ p → 1 ≤ T → T ≤ p ^ 2 → 0 ≤ h →
    d * Real.log (7 * p ^ 10 * (14 * T ^ 2) ^ T) + tensorLiouvilleDef_6 d h p / 10 * (T + 3) ≤ tensorLiouvilleDef_6 d h p ^ 2 * T / 10

def AbelianHeightsNs178 : Prop :=
  AbelianHeightsNs464 → IsMvpolyPolyFinrankExistsPred42 → IsMvpolyPolyMatrixLePred → IsMvpolyPolyMatrixLePred6 → IsMvpolyPolyMatrixExistsPred144 →
    CoreArithmeticNs1414 → IsMatrixPrimeAbsLePred

end Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506
