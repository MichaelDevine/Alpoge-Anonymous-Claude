module
public import Proofs.AbelianHeights.ExplicitInequalitiesAbelianHeights96
public import Proofs.ArtinGalois.ExplicitInequalitiesArtinGaloisLe
public import Proofs.WittSubspace.MatrixLinearNs768MvpolyPolyInf

@[expose] public section

namespace Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities

open MvPolynomial

def absDef_278 (Q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => absDef_278 Q j + Q (absDef_278 Q j) * (Q (absDef_278 Q j) + 1)

def abelianHeightsDef_92 (m r : ℕ) : ℕ := (2 ^ (r + 1) + 1) ^ ((r + 1) ^ m)

def abelianHeightsDef_770 (m r : ℕ) : ℕ := abelianHeightsDef_92 m r * r

def abelianHeightsDef_382 (k n s e J : ℕ) : ℕ := (k + 3) * (n + 2) * (J + 1) + (k + 2) * (n + 2) + s + e

def abelianHeightsDef_552 (G : ℕ → ℕ) (k n s e J : ℕ) : ℕ := G (abelianHeightsDef_382 k n s e J) + e

def abelianHeightsDef (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N k e K : ℕ) : ℕ :=
  let m := abelianHeightsDef_508 N k K + 1
  let J := abelianHeightsDef_856 N k
  let Q := fun s => G (abelianHeightsDef_382 k m s e J)
  B e (abelianHeightsDef_118 N k e K (∑ j ∈ Finset.range (k + 1), abelianHeightsDef_552 G k m (absDef_278 Q j) e J)) +
    ∑ j ∈ Finset.range (k + 1), abelianHeightsDef_770 (k + 1 + m) (Q (absDef_278 Q j))

noncomputable section

open NumberField Height IsDedekindDomain Real Module Arithmetic2.AbelianHeightsRootsNs Arithmetic2.V.EffectiveForm

def IsMvpolyPolyExistsPred32 : Prop :=
  ∀ (Q : ℕ → ℕ) (k : ℕ) (F : Type) [Field F] [CharZero F] (ρ : Fin (k + 1) → F), ρ 0 = 1 →
    ∃ j ≤ k, ∃ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
      (∀ b, Bounded2 (absDef_278 Q j) (E b)) ∧ IsMvpolyPolyPropPred238 T E ρ ∧
        ∀ H : MvPolynomial T ℤ, Bounded2 (Q (absDef_278 Q j)) H → aeval (fun t : T => ρ t) H = 0 → H = 0

def PolynomialRingsNs2172 : Prop :=
  ∀ (k n r : ℕ) (F : Type) [Field F] (ρ : Fin (k + 1) → F) (T : Finset (Fin (k + 1))),
    (∀ H : MvPolynomial T ℤ, Bounded2 r H → aeval (fun t : T => ρ t) H = 0 → H = 0) →
    ∀ Y : Finset F, abelianHeightsDef_770 (k + 1 + n) r < Y.card → ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧
      ∀ H : MvPolynomial (T ⊕ Fin n) ℤ, Bounded2 r H → aeval (Sum.elim (fun t : T => ρ t) x) H = 0 → H = 0

def IsMvpolyPolyFinrankExistsPred44 (G : ℕ → ℕ) : Prop :=
  ∀ (k n s e J : ℕ) (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
    IsInjEqPred ρ → ∀ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, Bounded2 s (E b)) → IsMvpolyPolyPropPred238 T E ρ → ∀ x : Fin n → L, (∀ i, prodDef_158 ρ (x i) ≠ 0) →
      (∃ H : MvPolynomial (T ⊕ Fin n) ℤ, H ≠ 0 ∧ Bounded2 (G (abelianHeightsDef_382 k n s e J)) H ∧
        aeval (Sum.elim (fun t : T => ρ t) x) H = 0) ∨
      ∑ i, logHeightDef_10 ρ (x i) ≤ sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred6 ρ ∪ ⋃ i, IsPrimeSpectrumAbsExistsPred8 ρ (x i)) +
        1 / ((J : ℝ) + 1) * (∑ i, logHeight₁ (x i) + primeSpectrumLogHeightSumDef ρ) + log |(discr L : ℝ)| +
          abelianHeightsDef_552 G k n s e J

def IsAbelianHeightsEqPred948 : Prop := ∀ G : ℕ → ℕ, Arithmetic2.V.MatrixLinearNs768.IsMvpolyPolyInfPlaceLePred G G → IsMvpolyPolyFinrankExistsPred44 G

def IsAbelianHeightsEqPred622 : Prop :=
  ∀ (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ), IsMvpolyPolyFinrankExistsPred44 G → IsMvpolyPolyExistsPred32 → PolynomialRingsNs2172 → IsLogHeightDiscrFinrankExistsPred →
    Arithmetic2.PolynomialRingsNs518.ExplicitInequalities.IsLogHeightFinrankNcardLePred B → IsAbelianHeightsEqPred546 (abelianHeightsDef G B)

end

end Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities
