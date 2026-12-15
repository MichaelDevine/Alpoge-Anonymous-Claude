module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical

@[expose] public section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def IsMvpolyPolyAbsExistsPred42 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + ε)

def MvpolyPolyDerivStruct16 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, eval x F = 0 → eval x G = 0

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair
variable (P : Pair)

def artin_galois_eq_lem_7100 (b : Fin (P.M + 1)) : Subalgebra ℚ P.K := Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

def ArtinGaloisRegularNs (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b)) (y : P.K) : Prop :=
  ∃ s : P.artin_galois_eq_lem_7100 b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.artin_galois_eq_lem_7100 b

def IsPrimeExistsPred4 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.ArtinGaloisRegularNs b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.ArtinGaloisRegularNs b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)

noncomputable def matrixDetDef_90 (u : Fin P.n → P.K) : P.K := (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (u i) / u i).det

def IsSumProdExistsPred2 (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.ArtinGaloisRegularNs b q (c a)) ∧ (∀ a e i, P.IsPrimeExistsPred4 b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.matrixDetDef_90 (u a e)

noncomputable def IsPrimeSpectrumIdealNormIdealLtPred4 {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

structure PolynomialRingsNs1768 {N : ℕ} (f : Fin N → P.K) where
  A : Subalgebra ℚ P.K
  fg : A.FG
  matrix_linear_mem_lem_1556 : ∀ i, P.x i ∈ A
  artin_galois_mem_lem_482 : ∀ i, f i ∈ A

def LogHeightDiscrFinrankStruct20 (m k : ℕ) {N : ℕ} {f : Fin N → P.K} (U : P.PolynomialRingsNs1768 f) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
    logHeight (fun i => φ ⟨f i, U.artin_galois_mem_lem_482 i⟩) / d ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩) +
      (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩) / d) + err (log |(discr F : ℝ)|)
end Pair

def IsAbelianHeightsExistsPred142 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsSumProdExistsPred2 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.PolynomialRingsNs1768 f) (C : ℝ), P.LogHeightDiscrFinrankStruct20 m k U d ε fun L => C * (1 + L)

def IsAbelianHeightsExistsPred188 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsSumProdExistsPred2 m k (f i)) →
  ∀ ε > 0, ∃ U : P.PolynomialRingsNs1768 f, ∀ d, ∃ C : ℝ, P.LogHeightDiscrFinrankStruct20 m k U d ε fun L => C * (1 + L)

def IsAbelianHeightsExistsPred258 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsSumProdExistsPred2 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.PolynomialRingsNs1768 f) (C : ℝ), P.LogHeightDiscrFinrankStruct20 m k U d ε fun L => m * (L / d) + C

def IsSumLePred70 : Prop := ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.IsSumProdExistsPred2 m 0 (f i)) →
  AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), ∃ U : P.PolynomialRingsNs1768 f,
    ∀ φ : U.A →ₐ[ℚ] F, B < P.IsPrimeSpectrumIdealNormIdealLtPred4 fun i => φ ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩

end AbcStatement
