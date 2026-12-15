import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section
namespace Arithmetic2.LevelSeven
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial IntermediateField

section WittSubspaceNs958
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
def IsMvpolyPolyAbsExistsPred42 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, MvPolynomial.X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → MvPolynomial.eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + ε)
def coeffNatDegSumDef_18 (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)
def IsCoprimeSeparableNatDegExistsPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * coeffNatDegSumDef_18 f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (naturalRadical (b * coeffNatDegSumDef_18 f a b).natAbs : ℝ)
end WittSubspaceNs958

def IsPolynomialRingsPropPred2 {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0

def IsPrimeAbsDvdPred : Prop := {s : Fin 4 → ℤ | IsPolynomialRingsPropPred2 s ∧ Finset.univ.gcd s = 1 ∧ (∀ i, Odd (s i)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def IsPrimeCoprimeAbsEqZeroPred : Prop := {s : Fin 4 → ℤ | ∑ i, s i = 0 ∧ (∀ i j, i ≠ j → IsCoprime (s i) (s j)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def IsArtinGaloisLePred26 : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | IsPolynomialRingsPropPred2 s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∀ i j, k i = 8 → k j = 8 → i = j) ∨ ∀ i, Odd (s i))}.Finite

def Cone (T : Fin 4 → Set ℕ) : Prop := ∀ i, 0 ∈ T i ∧ ∀ n ∈ T i, (n = 0 ∨ 7 ≤ n) ∧ ∀ e, e * n ∈ T i
def ArtinGaloisNs1154 (M : ℕ) (T : Fin 4 → Set ℕ) : Set (Fin 4 → ℤ) := {s | IsPolynomialRingsPropPred2 s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → padicValInt l (s i) ∈ T i}
def CoreArithmeticNs3616 {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (S : Set (Fin 4 → ℤ)) : Prop :=
  IsPolynomialRingsPropPred2 u ∧ u 0 = 1 ∧ {r : Fin 4 → ℚ | (∃ s ∈ S, r = fun i => (s i : ℚ) / s 0) ∧
    ∃ O ∈ points_2 ℚ L, ∀ i, O.valuation (u i - algebraMap ℚ L (r i)) < 1}.Infinite
def ConvexMeasureNs78 {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (T : Fin 4 → Set ℕ) : Prop :=
  ∀ v : Valuation L Γ, Place ℚ v → ∀ i, (nat_deg_exists_lem v u i).toNat ∈ T i
def NatDegStruct20 (Q : ∀ {L : Type} [Field L] [Algebra ℚ L], (Fin 4 → L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] (f : ℚ[X]) (t y : L) (u : Fin 4 → L), Squarefree f → f.natDegree = 3 →
    ConvexMeasureNs64 f t y → Q u

def IsAbsSumLePred32 : Prop := NatDegStruct20 fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i ∧ k i ≤ 14) →
  (∀ i j, k i = 8 → k j = 8 → i = j) → (1 : ℚ) / 2 ≤ ∑ i, 1 / (k i : ℚ) →
  ConvexMeasureNs78 u (fun i => {n | k i ∣ n}) → ¬ CoreArithmeticNs3616 u Set.univ
def IsAbsEqZeroPred38 : Prop := NatDegStruct20 fun u => ConvexMeasureNs78 u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ CoreArithmeticNs3616 u {s | ∀ i, Odd (s i)}
def IsAbsSumEqZeroPred4 : Prop := NatDegStruct20 fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i) → ∑ i, 1 / (k i : ℚ) < 1 / 2 →
  ConvexMeasureNs78 u (fun i => {n | n = 0 ∨ k i ≤ n}) → ¬ CoreArithmeticNs3616 u Set.univ

def Plane : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (S : Set (Fin 4 → ℤ)), M ≠ 0 → Cone T → S ⊆ ArtinGaloisNs1154 M T →
  S.Infinite → ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (u : Fin 4 → L), ArtinGaloisNs1942 ℚ L ∧ CoreArithmeticNs3616 u S
def IsArtinGaloisNeZeroPred22 : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (L : Type) [Field L] [Algebra ℚ L] (t : L) (u : Fin 4 → L),
  M ≠ 0 → Cone T → ℚ⟮t⟯ = ⊤ → ¬ CoreArithmeticNs3616 u (ArtinGaloisNs1154 M T)
def WittSubspaceNs1140 : Prop := NatDegStruct20 fun u => ∀ (M : ℕ) (T : Fin 4 → Set ℕ), M ≠ 0 → Cone T → CoreArithmeticNs3616 u (ArtinGaloisNs1154 M T) →
  ConvexMeasureNs78 u T

def IsMatrixLinearEqPred710 : Prop := IsMvpolyPolyAbsExistsPred42 → Mordell → IsInjNatDegEqPred → Plane
def IsArtinGaloisEqPred88 : Prop := IsCoprimeSeparableNatDegExistsPred → IsFinrankCoeffValExistsPred → IsArtinGaloisNeZeroPred22
def IsMatrixLinearEqPred1848 : Prop := IsCoprimeSeparableNatDegExistsPred → WittSubspaceNs1140
def IsArtinGaloisEqPred1958 : Prop := IsCoreArithmeticEqPred2006 → IsWittSubspaceEqZeroPred18 → IsAbsSumLePred32
def IsArtinGaloisEqPred374 : Prop := IsCoreArithmeticEqPred2006 → IsNcardAbsExistsPred30 → IsWittSubspaceEqZeroPred2 → IsAbsEqZeroPred38
def IsArtinGaloisEqPred1752 : Prop := IsCoreArithmeticEqPred2006 → IsAbsSumEqZeroPred4
def IsArtinGaloisEqPred1086 : Prop := Plane → IsArtinGaloisNeZeroPred22 → WittSubspaceNs1140 → IsAbsEqZeroPred38 → IsPrimeAbsDvdPred ∧ IsPrimeCoprimeAbsEqZeroPred
def IsMatrixLinearExistsPred340 : Prop := Plane → IsArtinGaloisNeZeroPred22 → WittSubspaceNs1140 → IsAbsEqZeroPred38 → IsAbsSumLePred32 → IsAbsSumEqZeroPred4 → IsArtinGaloisLePred26

end Arithmetic2.LevelSeven
