module
public import Proofs.AbelianHeights.CorollariesDefsLogHeightLog
public import Proofs.WittSubspace.EffectiveFormTangent2
public import Proofs.WittSubspace.MatrixLinearNs768MvpolyPolyInf

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Height Real Module MvPolynomial AbcStatement Arithmetic2.V.EffectiveForm ArtinGaloisNs490 AbelianHeightsDefsNs

def IsMvpolyPolyMvpolyExistsPred12 {N m : ℕ} (g : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N) : Prop :=
  (∀ p : MvPolynomial (Fin m) ℚ, rename I p ∈ P → p = 0) ∧
    ∀ a, ∃ H : MvPolynomial (Option (Fin m)) ℤ, H ≠ 0 ∧ Bounded2 g H ∧
      aeval (fun o : Option (Fin m) => o.elim (X a) fun j => X (I j)) H ∈ P

def IsMvpolyPolyIdealNePred2 (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsMvpolyPolyPrimeNePred P → IsMvpolyPolyMvpolyExistsPred12 g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), IsWittMvpolyPolyEqZeroPred2 P e →
      IsPrimeSpectrumInjNeZeroPred e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        Exceptional (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, logHeightFinrankDef (abelianHeightsDef_600 (S i) e (x i)) ≤ abelianHeightsDef_610 S e x +
            (1 / (g + 1) : ℝ) * logHeightFinrankDef (sumDef_458 e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def IsMvpolyPolyIdealNePred8 (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsMvpolyPolyPrimeNePred P → IsMvpolyPolyMvpolyExistsPred12 g P I →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), IsWittMvpolyPolyEqZeroPred2 P e →
      IsPrimeSpectrumInjNeZeroPred e → (∀ i a, x i ≠ e a) →
        Exceptional (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, logHeightFinrankDef (abelianHeightsDef_388 e (x i)) ≤ IsPrimeSpectrumIdealNormIdealExistsPred e x +
            (1 / (g + 1) : ℝ) * logHeightFinrankDef (sumDef_458 e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def IsMvpolyPolyIdealNePred4 (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsMvpolyPolyPrimeNePred P → IsMvpolyPolyMvpolyExistsPred12 g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      IsWittMvpolyPolyEqZeroPred2 P e → IsPrimeSpectrumInjNeZeroPred e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        Exceptional (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, logHeightFinrankDef (abelianHeightsDef_600 (S i) e (x i)) ≤ abelianHeightsDef_610 S e x +
            (1 / (g + 1) : ℝ) * logHeightFinrankDef (sumDef_458 e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def IsMvpolyPolyIdealNePred (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsMvpolyPolyPrimeNePred P → IsMvpolyPolyMvpolyExistsPred12 g P I →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      IsWittMvpolyPolyEqZeroPred2 P e → IsPrimeSpectrumInjNeZeroPred e → (∀ i a, x i ≠ e a) →
        Exceptional (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, logHeightFinrankDef (abelianHeightsDef_388 e (x i)) ≤ IsPrimeSpectrumIdealNormIdealExistsPred e x +
            (1 / (g + 1) : ℝ) * logHeightFinrankDef (sumDef_458 e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def polynomialRingsDef_448 (g : ℕ) : ℕ := (g + 3) ^ (g + 3)

def polynomialRingsDef_982 (B : ℕ → ℕ) (g : ℕ) : ℕ := B (polynomialRingsDef_448 g)

def polynomialRingsDef_346 (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := C (polynomialRingsDef_448 g) d

def polynomialRingsDef_304 (C : ℕ → ℕ) (g : ℕ) : ℕ := C (polynomialRingsDef_448 g)

def IsPolynomialRingsEqPred788 : Prop := ∀ B C, MatrixLinearNs1126 B C →
  IsMvpolyPolyIdealNePred2 (polynomialRingsDef_982 B) (polynomialRingsDef_346 C)

def IsPolynomialRingsEqPred610 : Prop := ∀ B C, IsMvpolyPolyIdealNePred2 B C → IsMvpolyPolyIdealNePred8 B C

def IsPolynomialRingsEqPred362 : Prop := ∀ B C, Arithmetic2.V.MatrixLinearNs768.IsMvpolyPolyLogHeightLePred6 B C →
  IsMvpolyPolyIdealNePred4 (polynomialRingsDef_982 B) (polynomialRingsDef_304 C)

def IsPolynomialRingsEqPred528 : Prop :=
  ∀ B C, IsMvpolyPolyIdealNePred4 B C → IsMvpolyPolyIdealNePred B C

def IsComputableEqPred36 : Prop :=
  Computable polynomialRingsDef_448 ∧ (∀ B : ℕ → ℕ, Computable B → Computable (polynomialRingsDef_982 B)) ∧
    ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (polynomialRingsDef_346 C)

end Corollaries
