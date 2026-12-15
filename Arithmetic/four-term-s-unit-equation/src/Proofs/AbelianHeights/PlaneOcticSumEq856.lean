import Proofs.AbelianHeights.FieldArtinGaloisLe

noncomputable section
namespace Arithmetic2.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304

section WittSubspaceWeightsNs4
variable {R : Type} [CommRing R]

def sum_eq_lem_856 (m p t : R) : R :=
  m ^ 4 - p * t * (5248 * m ^ 2 + 81920 * m * (p + t) + 262144 * (p ^ 2 + t ^ 2) + 192512 * p * t)

def abelianHeightsDef_30 (u : Fin 4 → R) : R := sum_eq_lem_856 ((u 0 - u 1) ^ 2 - 4 * (u 2 * u 3)) (u 0 * u 1) (u 2 * u 3)

def derivDef_2 (j : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 j.succ

def IsAbelianHeightsExistsPred284 (u : Fin 4 → R) : Prop := ∃ j, abelianHeightsDef_30 (u ∘ derivDef_2 j) = 0

variable (R) in
def polynomial_rings_eq_lem_5214 : Set (R × R) := {P | P.2 ^ 2 = P.1 ^ 3 + P.1 + 2}

def matrix_linear_eq_of_matrix_lem_4 (P : R × R) : Fin 4 → R :=
  ![(P.1 ^ 2 + 3 - 2 * P.2) ^ 2, (P.1 ^ 2 + 3 + 2 * P.2) ^ 2, -2 * (P.1 + 1) ^ 4, -32]

end WittSubspaceWeightsNs4

def CoreArithmeticEvalNs : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K),
  (∑ i, u i = 0 ∧ abelianHeightsDef_30 u = 0) ↔ ∃ c : K, u = c • ![1, 1, -2, 0] ∨ ∃ P ∈ polynomial_rings_eq_lem_5214 K, u = c • matrix_linear_eq_of_matrix_lem_4 P

def Birational : Prop := ∃ d : Polynomial ℚ, d ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (F : Subfield K),
  ∀ P ∈ polynomial_rings_eq_lem_5214 K, Polynomial.aeval P.1 d ≠ 0 → (∀ i, matrix_linear_eq_of_matrix_lem_4 P i ∈ F) → P.1 ∈ F ∧ P.2 ∈ F

def MvpolyPolyPrimeSpectrumStruct4 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  Irreducible (abelianHeightsDef_30 ![.X 0, .X 1, .X 2, -(.X 0 + .X 1 + .X 2)] : MvPolynomial (Fin 3) K) ∧
    Function.Injective fun j => {u : Fin 4 → K | ∑ i, u i = 0 ∧ abelianHeightsDef_30 (u ∘ derivDef_2 j) = 0}

def Full {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (a : Fin 4 → F) : Prop :=
  ∀ v ∉ S, ∀ k, (∀ j, v.valuation F (a j) ≤ v.valuation F (a k)) →
    ∀ i, v.valuation F (a i / a k) = 1 ∨ v.valuation F (a i / a k) ≤ WithZero.exp (-7 : ℤ)

def PrimeSpectrumLogHeightDiscrStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  ∀ a : Fin 4 → F, IsPolynomialRingsPropPred2 a → Full S a → IsAbelianHeightsExistsPred284 a ∨
    logHeight a ≤ ack 13 28 * count_2 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def PrimeSpectrumValAbsStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  (∀ v ∉ S, v.valuation F 2 = 1) → ({a : Fin 4 → F | a 0 = 1 ∧ IsPolynomialRingsPropPred2 a ∧ Full S a}.Infinite ↔ (polynomial_rings_eq_lem_5214 F).Infinite)

def PrimeSpectrumValAbsStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = WithZero.exp (-1 : ℤ)) →
    {P : Projectivization F (Fin 4 → F) | P.rep 0 ^ 8 + P.rep 1 ^ 8 = P.rep 2 ^ 8 + P.rep 3 ^ 8 ∧
      P.rep 0 ^ 8 + P.rep 1 ^ 8 ≠ 0 ∧ P.rep 0 ^ 8 ≠ P.rep 2 ^ 8 ∧ P.rep 0 ^ 8 ≠ P.rep 3 ^ 8}.Finite

def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count_2 fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe 29 N c x

section Curves
variable (k : Type) [Field k]

def PolynomialRingsNs910 {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Prop := ∃ i j, Transcendental k (a i / a j)

def cone_2 {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Set (Fin 4 → k) :=
  {x | ∀ (n : ℕ) (G : MvPolynomial (Fin 4) k), G.IsHomogeneous n → MvPolynomial.aeval a G = 0 →
    MvPolynomial.eval x G = 0}

def IsAbsSumExistsPred2 (N : ℕ) : Set (Set (Fin 4 → k)) := {C | ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L),
  MatrixLinearNs232 k L ∧ genus k L ≤ 1 ∧ PolynomialRingsNs910 k a ∧ ∑ i, a i ^ N = 0 ∧ C = cone_2 k a}

variable {k} in
def IsAbelianHeightsEqPred152 {L : Type} [Field L] [Algebra k L] (ζ η : k) (y : Fin 4 → L) : Prop := y 0 = ζ • y 1 ∧ y 2 = η • y 3

variable {k} in
def IsAbelianHeightsEqPred604 {L : Type} [Field L] [Algebra k L] (δ β γ : k) (y : Fin 4 → L) : Prop :=
  δ • y 0 ^ 2 - γ ^ 2 • y 1 ^ 2 = (δ * β) • (y 2 * y 3) ∧ δ • y 2 ^ 2 + β ^ 2 • y 3 ^ 2 = (δ * γ) • (y 0 * y 1)

def polynomial_rings_exists_of_prime_lem (N : ℕ) : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (ζ η : k), ζ ^ N = -1 ∧ η ^ N = -1 ∧ C = {x | IsAbelianHeightsEqPred152 ζ η (x ∘ derivDef_2 j)}}

def IsAbsExistsPred28 : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ C = {x | IsAbelianHeightsEqPred604 δ β γ (x ∘ derivDef_2 j)}}

end Curves

def AbelianHeightsStruct178 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (N : ℕ), 7 ≤ N →
  IsAbsSumExistsPred2 k N = if N = 8 then polynomial_rings_exists_of_prime_lem k N ∪ IsAbsExistsPred28 k else polynomial_rings_exists_of_prime_lem k N

def CoreArithmeticNs2632 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
  (∀ N, 0 < N → (polynomial_rings_exists_of_prime_lem k N).ncard = 3 * N ^ 2) ∧ (IsAbsExistsPred28 k).ncard = 384 ∧ Disjoint (polynomial_rings_exists_of_prime_lem k 8) (IsAbsExistsPred28 k)

end Arithmetic2.PlaneOctic
