import Proofs.PolynomialRings.PlaneModelAlgebraicNumbers
import Proofs.PolynomialRings.PolynomialRingsNs100MvpolyPolyDiscr

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

structure CoreArithmeticNs2430 (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] where
  t : Ω
  transcendental : Transcendental AlgebraicNumbers t
  finite : FiniteDimensional AlgebraicNumbers⟮t⟯ Ω
  d : Derivation AlgebraicNumbers Ω Ω
  prop_fld_1214 : d t = 1

namespace CoreArithmeticNs2430
variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω)

def degree_2 : ℕ := finrank AlgebraicNumbers⟮C.t⟯ Ω
def Over (v : Place Ω) (b : AlgebraicNumbers) (e : ℕ) : Prop :=
  0 < e ∧ v.1 (C.t - algebraMap AlgebraicNumbers Ω b) = exp (-e : ℤ)
def IsArtinGaloisLtPred14 : Prop := ∀ v : Place Ω, 1 < v.1 C.t → v.1 C.t = exp (1 : ℤ)
def IsHasDerivEqZeroPred (s : Ω) : Prop := IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) s ∧ AlgebraicNumbers⟮C.t, s⟯ = ⊤ ∧
  ∀ v b e, C.Over v b e → 2 ≤ e → v.1 (C.d s) = exp (e - 1 : ℤ)
def matrix_linear_eq_zero_of_det_lem (ρ : Ω) (N M : ℕ) (w : Ω) : Ω :=
  ((List.range N).flatMap fun e => (List.range M).map fun i => (e + 1, M - i)).foldl
    (fun u (p : ℕ × ℕ) => p.1 * ρ * C.d u + p.2 * C.d ρ * u) w
end CoreArithmeticNs2430

section Model
variable {K : Type} [Field K] [NumberField K]

def Sized2 (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop :=
  P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
  ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

def value_2 {L : Type} [Field L] (φ : K →+* L) (t y : L) (P : (𝓞 K)[X][X]) : L :=
  P.eval₂ (eval₂RingHom (φ.comp (algebraMap (𝓞 K) K)) t) y

variable (K) in
structure ArtinGaloisNs80 (δ : ℕ) (Λ : ℝ) where
  g : (𝓞 K)[X][X]
  B : (𝓞 K)[X][X]
  Δ : (𝓞 K)[X]
  R : (𝓞 K)[X]
  monic : g.Monic
  degree : g.natDegree ≤ δ
  weight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)
  artin_galois_eq_lem_1140 : g ∣ B * derivative g - C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : Sized2 g (2 * δ ^ 3) Λ ∧ Sized2 B (2 * δ ^ 3) Λ ∧ Sized2 (C Δ) (2 * δ ^ 3) Λ ∧
      Sized2 (C R) (2 * δ ^ 3) Λ

def ArtinGaloisNs80.ArtinGaloisNs1996 {δ : ℕ} {Λ : ℝ} (M : ArtinGaloisNs80 K δ Λ) (i : K →+* AlgebraicNumbers) {Ω : Type} [Field Ω]
    [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω)
    (y : Ω) : Prop :=
  value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y M.g = 0 ∧ AlgebraicNumbers⟮C.t, y⟯ = ⊤ ∧ C.degree_2 = M.g.natDegree
end Model

def NcardAbsStruct32 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω),
  (∀ v : Place Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧ (∀ v b e, C.Over v b e → e ≤ C.degree_2) ∧
  (∀ b, {v | ∃ e, C.Over v b e}.encard ≤ C.degree_2) ∧
  ∀ w : Ω, (∀ v : Place Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) w

def ArtinGaloisStruct418 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (v : Place Ω)
    (b : AlgebraicNumbers) (e : ℕ) (j : ℤ)
  (w : Ω), C.Over v b e → v.1 w = exp (-j) → v.1
      (e * (C.t - algebraMap AlgebraicNumbers Ω b) * C.d w - j * w) < v.1 w

def DerivStruct6 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (v : Place Ω) (b : AlgebraicNumbers)
    (e N M : ℕ)
  (R : AlgebraicNumbers[X]) (w : Ω), C.Over v b e → e ≤ N → R.eval b = 0 → (derivative R).eval b ≠ 0 →
    (v.1 w ≤ exp (M : ℤ) → v.1 (C.matrix_linear_eq_zero_of_det_lem (aeval C.t R) N M w) ≤ 1) ∧
    (v.1 w ≤ 1 → v.1 (C.matrix_linear_eq_zero_of_det_lem (aeval C.t R) N M w) = v.1 w)
def IsArtinGaloisEqPred762 : Prop := ArtinGaloisStruct418 → DerivStruct6

def ArtinGaloisNs3092 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : ArtinGaloisNs80 K δ Λ)
    (i : K →+* AlgebraicNumbers)
  (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (y : Ω) (v : Place Ω) (b : AlgebraicNumbers) (e : ℕ),
      M.ArtinGaloisNs1996 i C y →
    C.Over v b e → 2 ≤ e → value_2 i b 0 (.C M.Δ) = 0 ∧ ∃ c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers,
      v.1 ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) / value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
          (.C M.Δ)) = exp (-1 : ℤ)

def CardNatDegStruct : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (g : ℕ) (s : Ω)
    (S : Finset AlgebraicNumbers), 2 ≤ g →
  Genus Ω g → C.IsArtinGaloisLtPred14 → C.IsHasDerivEqZeroPred s → (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.degree_2 ∧ ∃ l ≤ S.card * C.degree_2, ∀ A B : AlgebraicNumbers[X], B ≠ 0 →
      (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
          2 * C.degree_2 < B.natDegree

def PolynomialRingsNs1190 : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (Ω : Type) [Field Ω]
    [Algebra AlgebraicNumbers Ω]
  (C : CoreArithmeticNs2430 Ω) (s : Ω) (a l : ℕ) (G : (ArtinGaloisNs1316 K)[X]), 1 ≤ a → 2 ≤ C.degree_2 → PolynomialRingsNs232 a C.degree_2 G →
      AlgebraicNumbers⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : AlgebraicNumbers[X], B ≠ 0 → (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B =
        aeval C.t A →
      2 * C.degree_2 < B.natDegree) →
    Data2 a C.degree_2 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))

def IsConvexMeasureExistsPred10 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∃ (M : ArtinGaloisNs80 K δ ((δ * finrank ℚ K + 2) ^ 14 * (H + 1))) (Ω : Type) (_ : Field Ω)
        (_ : Algebra AlgebraicNumbers Ω) (C : CoreArithmeticNs2430 Ω)
      (y : Ω) (g : ℕ), M.ArtinGaloisNs1996 i C y ∧ C.IsArtinGaloisLtPred14 ∧ 2 ≤ g ∧ Genus Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, value_2 (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcStatement.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement.ht t₀)

def ArtinGaloisStruct192 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ L : ℝ) (M : ArtinGaloisNs80 K δ Λ)
    (i : K →+* AlgebraicNumbers)
  (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.ArtinGaloisNs1996 i C y →
    Sized2 A (2 * δ ^ 3) L → ∃ A' : (𝓞 K)[X][X], Sized2 A' (14 * δ ^ 8) (L + (δ + 2) ^ 10 * (Λ + 1)) ∧
      let ev := value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
      C.matrix_linear_eq_zero_of_det_lem (ev (.C M.R)) δ (2 * δ ^ 4) (ev A / ev (.C M.Δ)) =
          ev A' / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1)

def ArtinGaloisStruct512 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : ArtinGaloisNs80 K δ Λ)
    (i : K →+* AlgebraicNumbers)
  (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (y : Ω), M.ArtinGaloisNs1996 i C y →
    ∃ A : (𝓞 K)[X][X], Sized2 A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1)) ∧
      let ev := value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
      C.IsHasDerivEqZeroPred (ev A / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1))
def IsArtinGaloisEqPred16 : Prop := NcardAbsStruct32 → ArtinGaloisStruct418 → DerivStruct6 → ArtinGaloisNs3092 → ArtinGaloisStruct192 →
    ArtinGaloisStruct512

def ArtinGaloisStruct124 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ m n : ℕ) (Λ L : ℝ)
    (M : ArtinGaloisNs80 K δ Λ)
  (i : K →+* AlgebraicNumbers) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (y : Ω) (A : (𝓞 K)[X][X]),
      M.ArtinGaloisNs1996 i C y →
    Sized2 A m L → n ≤ m →
    let ev := value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y
    IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) (ev A / ev (.C M.Δ) ^ n) →
    ∃ G : (ArtinGaloisNs1316 K)[X], PolynomialRingsNs232 (2 * δ * m) C.degree_2 G ∧ suppCoeffSumDef G ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) ∧
      G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t])
          (ev A / ev (.C M.Δ) ^ n) = 0 ∧
      ∀ t₀ y₀ : K, value_2 (RingHom.id K) t₀ y₀ M.g = 0 →
        AbcStatement.ht t₀ ≤ Λ + 1 ∨ ∃ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = 0

def IsMvpolyPolyFinrankExistsPred82 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (ArtinGaloisNs1316 K)[X]) (α β : K) (lam : ArtinGaloisNs1316 K), Data2 (28 * δ ^ 9) N G' α β lam ∧
      suppCoeffSumDef G' + AbcStatement.ht α + AbcStatement.ht β + hP_2 lam ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤
          (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcStatement.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement.ht t)
def IsArtinGaloisEqPred1834 : Prop :=
  IsConvexMeasureExistsPred10 → ArtinGaloisNs3092 → ArtinGaloisStruct512 → ArtinGaloisStruct124 → CardNatDegStruct → PolynomialRingsNs1190 → IsMvpolyPolyFinrankExistsPred82

end ExplicitBounds.ArtinGaloisNs1930
