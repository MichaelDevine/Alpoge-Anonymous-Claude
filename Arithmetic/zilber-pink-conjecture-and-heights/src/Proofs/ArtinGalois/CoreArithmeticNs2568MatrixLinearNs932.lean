import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit
import Proofs.LinearRecurrence.PolynomialRingsNs606DiscrPrimeExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix NumberField
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open E (AlgClosureLoc10 MatrixLinearNs2246)
open PolynomialRingsNs606 (MatrixLinearNs2716 CoreArithmeticNs4008 CoreArithmeticNs638 WittSubspaceNs24 CoreArithmeticNs6 MatrixLinearNs1280 coreArithmeticDef_62 prod_eq_of_matrix_sum_lem)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open W (IsPolynomialRingsNeZeroPred)

section
variable {n n' : ℕ} (L : MatrixMatrixSumStruct n) (L' : MatrixMatrixSumStruct n') {K : Type} [Field K]
structure MatrixLinearNs932 (T : Submodule K (IsPolynomialRingsEqPred490 n K)) where
  m : ℕ
  z : Fin m → IsPolynomialRingsEqPred490 n K
  π : Fin m → CoreArithmeticNs1920 n K
  α : Fin m → IsPolynomialRingsEqPred490 n K →ₗ[K] K
  matrix_linear_eq_lem_8260 : Fin m → Fin m
  A : Fin m → Fin m → ℤ
  dec : ∀ y, y - ∑ i, π i *ᵥ y ∈ T ∧ ∀ i, π i *ᵥ y ∈ Submodule.span K {z i}
  matrix_linear_iff_of_submodule_lem_24 : ∀ i, z i ≠ 0 ∧ π i *ᵥ z i = z i ∧ (∀ j, j ≠ i → π j *ᵥ z i = 0) ∧ ∀ s ∈ T, π i *ᵥ s = 0
  norm_le_of_matrix_abs_lem_2 : ∀ s ∈ T, (∀ s' ∈ T, ad L K s *ᵥ s' = 0) ∧ ∀ i, ad L K s *ᵥ z i = α i s • z i ∧ α (matrix_linear_eq_lem_8260 i) s = -α i s
  inj : ∀ i j, (∀ s ∈ T, α i s = α j s) → i = j
  co : ∀ i, ad L K (z i) *ᵥ z (matrix_linear_eq_lem_8260 i) ∈ T ∧ A i i = 2 ∧ ∀ j, α j (ad L K (z i) *ᵥ z (matrix_linear_eq_lem_8260 i)) = A i j ∧ |A i j| ≤ n
def CoreArithmeticNs3798 (e : CoreArithmeticNs1920 n K) : Prop := e * e = e ∧ eᵀ * matrix_linear_mem_lem_2370 L K = matrix_linear_mem_lem_2370 L K * e ∧ (∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) ∧
  (∃ a, ad L K (e *ᵥ a) * e ≠ 0) ∧ ∀ V ≤ LinearMap.range e.mulVecLin, (∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V) →
    V = ⊥ ∨ V = LinearMap.range e.mulVecLin
def PolynomialRingsNs8 (e : CoreArithmeticNs1920 n K) (e' : CoreArithmeticNs1920 n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop := CoreArithmeticNs3798 L e ∧ CoreArithmeticNs3798 L' e' ∧ ψ * e = ψ ∧
  LinearMap.range ψ.mulVecLin = LinearMap.range e'.mulVecLin ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
variable {L} {T T' : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T) (v : Val K)
def MatrixLinearNs932.c (i : Fin R.m) : IsPolynomialRingsEqPred490 n K := ad L K (R.z i) *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)
def MatrixLinearNs932.PolynomialRingsNs1906 (e : CoreArithmeticNs1920 n K) : Prop := (∀ s ∈ T, ad L K s * e = e * ad L K s) ∧ (∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.matrix_linear_eq_lem_8260 i →
  ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0) ∧ 2 ≤ Module.finrank K ↥(LinearMap.range e.mulVecLin ⊓ T)
def MatrixLinearNs932.ArtinGaloisNs636 (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := ∀ i y s, 0 ≤ s → ConvexMeasureSitesNs v s (φ *ᵥ y) → ConvexMeasureSitesNs v (b * s) (φ *ᵥ R.π i *ᵥ y)
def MatrixLinearNs932.CoreArithmeticNs3620 (e : CoreArithmeticNs1920 n K) (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := (∀ i, e *ᵥ R.z i = R.z i → ∀ j k,
  v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) k) ≤ b) ∧
  ∀ s ∈ T, ∀ r, 0 ≤ r → (∀ i, e *ᵥ R.z i = R.z i → v.ν (R.α i s) ≤ r) → ConvexMeasureSitesNs v (b * r) (φ *ᵥ e *ᵥ s)
variable (L)
def Is (e : CoreArithmeticNs1920 n K) (ψ : Matrix (Fin n') (Fin n) K) (𝒜 : Subgroup (GL (Fin n) K)) : Prop := 𝒜 ≤ IsMvpolyPolyTotDegEqZeroPred2 L v 1 ⊓ sum_iff_lem {e} ∧
  ∀ g ∈ 𝒜, ∀ y s, ConvexMeasureSitesNs v s (ψ *ᵥ y) → ConvexMeasureSitesNs v s (ψ *ᵥ g.1 *ᵥ y)
def ConvexMeasureNs1308 (c : ℕ) (e : CoreArithmeticNs1920 n K) (ψ : Matrix (Fin n') (Fin n) K) (T : Submodule K (IsPolynomialRingsEqPred490 n K)) (a : IsPolynomialRingsEqPred490 n K) : Prop :=
  a ∈ T ∧ a ≠ 0 ∧ e *ᵥ a = a ∧ MatrixLinearNs2588 L c a ∧ ∀ σ : K ≃+* K, (∀ x, v.ν (σ x) = v.ν x) → e.map σ = e → ψ.map σ = ψ →
    (∀ s, σ ∘ s ∈ T ↔ s ∈ T) → σ ∘ a = a
variable {L} [CharZero K] (R' : MatrixLinearNs932 L T')
structure MatrixLinearNs1610 (c : ℕ) (b : ℝ) (e : CoreArithmeticNs1920 n K) (e' : CoreArithmeticNs1920 n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop where
  ok : ConvexMeasureSitesNs2 L v c b ∧ ConvexMeasureSitesNs2 L' v c b
  mvpolyPolyIdealDef_138 : PolynomialRingsNs8 L L' e e' ψ ∧ R.PolynomialRingsNs1906 e ∧ R'.PolynomialRingsNs1906 e
  IsMvpolyPolyCardExistsPred10 : MatrixLinearNs2280 v b e ∧ MatrixLinearNs2280 v b e' ∧ (∀ i, MatrixLinearNs2280 v b (R.π i)) ∧ (∀ i, MatrixLinearNs2280 v b (R'.π i)) ∧ R.ArtinGaloisNs636 v ψ b ∧ R'.ArtinGaloisNs636 v ψ b
structure MatrixLinearNs1262 (T' : Submodule K (IsPolynomialRingsEqPred490 n K)) (c : ℕ) (e : CoreArithmeticNs1920 n K) (μ h x E F hw : IsPolynomialRingsEqPred490 n K) (B : Prop) : Prop where
  ty : SchemesCurvesNs588 L c e h x E F B
  mem : h ∈ T ∧ x ∈ T ∧ E ∈ Set.range R.z ∧ F ∈ Set.range R.z ∧ (x - e *ᵥ x = μ - e *ᵥ μ ∨ e *ᵥ x = x)
  w : hw ∈ T' ∧ e *ᵥ hw = hw ∧ hw ≠ 0 ∧ MatrixLinearNs2588 L c hw
variable (L) in
def ArtinGaloisNs1958 (T : Submodule K (IsPolynomialRingsEqPred490 n K)) (c : ℕ) (e : CoreArithmeticNs1920 n K) (ψ : Matrix (Fin n') (Fin n) K) (h hw : IsPolynomialRingsEqPred490 n K) (r : ℝ) : Prop :=
  (∀ i, MatrixLinearExpansionNs v r (lo L hw i) (lo L h i) ∧ MatrixLinearExpansionNs v r (lo L h i) (lo L hw i)) ∧ (∃ a, ConvexMeasureNs1308 L v c e ψ T a) ∧
  ∀ 𝒜, Is L v e ψ 𝒜 → (CoreArithmeticNs2718 L v h r).relIndex 𝒜 ≠ 0 ∧ (CoreArithmeticNs2718 L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n
end

def IsContExistsPred12 : Prop := ∀ n n' (L : MatrixMatrixSumStruct n) (L' : MatrixMatrixSumStruct n') (K : Type) [Field K] [CharZero K] T (R : MatrixLinearNs932 L T) (e : CoreArithmeticNs1920 n K) e' ψ,
  (matrix_linear_mem_lem_2370 L K).det ≠ 0 → (matrix_linear_mem_lem_2370 L' K).det ≠ 0 → PolynomialRingsNs8 L L' e e' ψ → R.PolynomialRingsNs1906 e → (∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0) ∧
  (∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 L' K *ᵥ ψ *ᵥ b =
    q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace) ∧ (∀ s ∈ T, e *ᵥ s ∈ T) ∧ ∀ i, (e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0) ∧
    ((∀ s ∈ T, R.α i (e *ᵥ s) = 0) → ad L K (R.z i) * e = 0) ∧ (e *ᵥ R.z i = R.z i → e *ᵥ R.z (R.matrix_linear_eq_lem_8260 i) = R.z (R.matrix_linear_eq_lem_8260 i) ∧
      MatrixLinearNs2588 L 2 (R.c i) ∧ ∀ j, j ≠ i → j ≠ R.matrix_linear_eq_lem_8260 i → |R.A i j| ≤ 1)
def IsMatrixLinearEqPred658 (P : ℕ → ℕ → ∀ {n n' : ℕ} {L : MatrixMatrixSumStruct n} (_ : MatrixMatrixSumStruct n') {K : Type} [Field K] [CharZero K] {T T' : Submodule K (IsPolynomialRingsEqPred490 n K)},
    MatrixLinearNs932 L T → MatrixLinearNs932 L T' → Val K → ℝ → CoreArithmeticNs1920 n K → Matrix (Fin n') (Fin n) K → Prop) : Prop := ∀ n n', ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (L : MatrixMatrixSumStruct n) (L' : MatrixMatrixSumStruct n') (K : Type) [Field K] [CharZero K] T T' (R : MatrixLinearNs932 L T) (R' : MatrixLinearNs932 L T') (v : Val K) b e e' ψ,
    MatrixLinearNs1610 L' R v R' c b e e' ψ → P c C L' R R' v b e ψ
def MatrixLinearNs1840 : Prop := IsMatrixLinearEqPred658 fun c C _ _ L _ _ _ _ T _ R _ v b e ψ => R.CoreArithmeticNs3620 v e ψ (b ^ C) ∧ R.CoreArithmeticNs3620 v e e (b ^ C) ∧
  ∀ a ∈ T, MatrixLinearNs2588 L c a → ConvexMeasureSitesNs v (b ^ C) a
def IsArtinGaloisExistsPred400 : Prop := IsMatrixLinearEqPred658 fun c C _ _ L _ _ _ _ T T' _ _ v b e ψ => ∀ i j, b ^ C < v.ν (ψ i j) → ∃ a r, ConvexMeasureNs1308 L v c e ψ T a ∧ 0 < r ∧
  r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ let V := LinearMap.range e.mulVecLin
  let Q := fun a' => ∃ u u', CoreArithmeticNs1252 L v c V a r u ∧ CoreArithmeticNs1252 L v c V (-a) (b ^ C) u' ∧ a' = (u * u').1 *ᵥ a
  (∃ a' ∈ T', Q a') ∧ ∀ 𝒜, Is L v e ψ 𝒜 → ∀ g ∈ 𝒜, Q (g.1 *ᵥ a)
def MatrixLinearNs1186 : Prop := ∀ n, ∃ c₀, ∀ c, c₀ ≤ c → ∀ (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K] T (R : MatrixLinearNs932 L T) (e : CoreArithmeticNs1920 n K) μ a,
  (matrix_linear_mem_lem_2370 L K).det ≠ 0 → CoreArithmeticNs3798 L e → R.PolynomialRingsNs1906 e → μ ∈ T → MatrixLinearNs2588 L 1 μ → e *ᵥ μ ≠ 0 → a ∈ T → a ≠ 0 → e *ᵥ a = a → MatrixLinearNs2588 L c a →
  ∃ h x E F B, MatrixLinearNs1262 R T c e μ h x E F h B ∧ ∀ i, ∀ y ∈ wt L a i, e *ᵥ y = y → (i = 0 → y ∈ wt L h 0) ∧ (i ≤ 0 → y ∈ lo L h 0)
def IsMvpolyPolyDerivIffPred2 : Prop := IsMatrixLinearEqPred658 fun c C _ _ L _ _ _ _ T T' R _ v b e ψ => ∀ μ ∈ T, MatrixLinearNs2588 L 1 μ → e *ᵥ μ ≠ 0 → ∀ i j, b ^ C < v.ν (ψ i j) →
  ∃ h x E F hw B r, MatrixLinearNs1262 R T' c e μ h x E F hw B ∧ 0 < r ∧ r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ ArtinGaloisNs1958 L v T c e ψ h hw r

structure CoreArithmeticNs226 (l : ℕ) [Fact l.Prime] extends Val ℂ where
  κ : ℚ_[l] →+* ℂ
  nm : ∀ a, ν (κ a) = ‖a‖
  iso : ∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → ∀ z, ν (σ z) = ν z
  fix : ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → σ z = z) → z ∈ κ.range
  val_lt_lem_128 : ∀ (σ : ℂ ≃+* ℂ) (F : AlgClosureLoc10), FiniteDimensional ℚ F → (∀ z ∈ F, ν (σ z) < 1 ↔ ν z < 1) →
    ∃ ρ : ℂ ≃+* ℂ, (∀ a, ρ (κ a) = κ a) ∧ ∀ z ∈ F, ρ z = σ z
def CoreArithmeticNs226.ArtinGaloisNs78 {l : ℕ} [Fact l.Prime] (v : CoreArithmeticNs226 l) (σ : ℂ ≃+* ℂ) : Prop := ∀ a, σ (v.κ a) = v.κ a
def CoreArithmeticNs3388 (F : AlgClosureLoc10) (σ τ : ℂ ≃+* ℂ) : Prop := ∀ z ∈ F, σ z = τ z
def IsFinrankLogPrimeExistsPred : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (CoreArithmeticNs226 l) ∧ (∀ (v : Val ℂ) z, IsIntegral ℤ z → v.ν z ≤ 1) ∧
  ∀ (d a : ℕ) (z : ℂ), (minpoly ℚ z).natDegree ≤ d → IsIntegral ℤ ((l : ℂ) ^ (a + 1) * z) → ¬ IsIntegral ℤ ((l : ℂ) ^ a * z) →
    ∃ v : CoreArithmeticNs226 l, (l : ℝ) ^ (a + 1) ≤ v.ν z ^ (2 * d)
def IsFinrankPrimeNormExistsPred2 : Prop := ∀ (F : AlgClosureLoc10) [NumberField F] (ξ : F) (s : ℚ) (R : ℝ), ξ ≠ 0 → s ≠ 0 → (∀ τ : F →+* ℂ, ‖τ ξ‖ ≤ R) →
  (∀ (l : ℕ) [Fact l.Prime], ∃ v : CoreArithmeticNs226 l, ∏ τ : F →+* ℂ, v.ν (τ ξ) ≤ ‖(s : ℚ_[l])‖) → |(s : ℝ)| ≤ R ^ Module.finrank ℚ F
def IsFinrankCardNcardLePred : Prop := ∀ d, ∃ c : ℕ, ∀ (F : AlgClosureLoc10) [NumberField F] (N : ℕ), Module.finrank ℚ F ≤ d → 0 < N →
  {χ : ℂ | χ ∈ F ∧ IsIntegral ℤ (N * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1}.encard ≤ (c * N.divisors.card ^ c : ℕ)
def MatrixLinearNs2724 : Prop := ∃ c : ℕ, ∀ f, ∃ F : AlgClosureLoc10, FiniteDimensional ℚ F ∧ f ≤ Module.finrank ℚ F ∧
  (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ ∀ (l : ℕ) [Fact l.Prime] (v : CoreArithmeticNs226 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧
    ∀ σ, v.ArtinGaloisNs78 σ → ∃ τ ∈ s, CoreArithmeticNs3388 F σ τ
def IsTotDegExistsPred4 : Prop := ∀ d, ∃ c : ℕ, ∀ (F K : AlgClosureLoc10) [NumberField F] [NumberField K] (S : Set ℂ) (H : ℕ), Module.finrank ℚ F ≤ d →
  F = IntermediateField.adjoin ℚ S → K ≤ F → (∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) → (discr K).natAbs ≤ (H + 2) ^ c
def IsFinrankPrimeValExistsPred : Prop := ∀ d, ∃ c : ℕ, ∀ (F : AlgClosureLoc10) [NumberField F] (q : ℕ) (𝓛 : Finset Nat.Primes) (a : Nat.Primes → ℕ)
  (v : ∀ l : Nat.Primes, CoreArithmeticNs226 l), Module.finrank ℚ F ≤ d → 0 < q → (∀ l ∈ 𝓛, ¬ l.1 ∣ q) → ∃ (π : ℂ) (m : ℕ), π ∈ F ∧ 0 < m ∧
    m ≤ (q + (discr F).natAbs + 2) ^ c ∧ m.Coprime q ∧ IsIntegral ℤ ((π - 1) / q) ∧ ∀ l (σ : ℂ ≃+* ℂ) (k : ℕ),
      (k = a l ∧ l ∈ 𝓛 ∧ ∃ ρ, (v l).ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 F σ ρ) ∨ (k = 0 ∧ ¬ (l ∈ 𝓛 ∧ ∃ ρ, (v l).ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 F σ ρ)) →
        (v l).ν m ≤ (v l).ν (σ π) * l.1 ^ k ∧ (v l).ν (σ π) * l.1 ^ k ≤ 1
def IsCardLePred102 : Prop := ∀ k : ℕ, ∃ c : ℕ, ∀ N : ℕ, 0 < N → N.divisors.card ^ k ≤ c * N ∧ 2 ^ N.primeFactors.card ≤ N.divisors.card

def PolynomialRingsNs1866 {a b : Type} (q : ℕ) (A : Matrix a b ℂ) : Prop := ∀ i, MatrixLinearNs2716 (((q : ℂ) • A) i)
def IsMatrixMemPred6 {a b : Type} (F : AlgClosureLoc10) (A : Matrix a b ℂ) : Prop := ∀ i j, A i j ∈ F
structure ArtinGaloisNs2632 {D : PolynomialRingsNs280} (x : IsPolynomialRingsEqPred490 D.n ℝ) {𝔱 : MatrixLinearNs1520 D.n} (δ : CoreArithmeticNs1920 D.n ℚ) (R : MatrixLinearNs932 D.L (core_arithmetic_le_lem 𝔱)) (F : AlgClosureLoc10) (q : ℕ) : Prop where
  pt : D.ConvexMeasureNs1540 𝔱 x ∧ 0 < q ∧ Lie.CombinatoricsGraphNs366 F
  pr : ∀ i, R.π i ∈ Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 δ} ∧ PolynomialRingsNs1866 q (R.π i) ∧ IsMatrixMemPred6 F (R.π i) ∧ (∀ j, R.z i j ∈ F) ∧
    (R.π i).map star = R.π (R.matrix_linear_eq_lem_8260 i) ∧ ∀ σ : ℂ ≃+* ℂ, ∃ j, (R.π i).map σ = R.π j
  matrixLinearDef_1292 : ∀ c, ∀ a ∈ core_arithmetic_le_lem 𝔱, MatrixLinearNs2588 D.L c a → star a = -a ∧ ∀ j, a j ∈ F
def IsPolyLogSuppNeZeroPred : Prop := ∀ D : PolynomialRingsNs280, IsPolynomialRingsNeZeroPred D → ∃ c : ℕ, ∀ y U t (E : ℕ) x 𝔱 δ, WittSubspaceNs24 D y U t E x 𝔱 δ → ∃ (R : MatrixLinearNs932 D.L (core_arithmetic_le_lem 𝔱)) (q : ℕ),
  q ≤ (E + 2) ^ c ∧ ArtinGaloisNs2632 x δ R (.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) q ∧ (minpoly ℚ δ).natDegree ≤ D.n ∧
    ∀ χ ∈ (minpoly ℚ δ).rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1
structure combinatoricsGraphDef_198 (D : PolynomialRingsNs280) (U 𝔱 : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (e ε : CoreArithmeticNs1920 D.n ℂ) (μ : IsPolynomialRingsEqPred490 D.n ℂ) (w : GL (Fin D.n) ℂ) (q : ℕ) : Prop where
  fa : ε * ε = ε ∧ ε * e = e ∧ ε ∈ cen D.L ℂ ∧ ∀ ω ∈ cen D.L ℂ, ∃ z : ℂ, ε * ω = z • ε
  mu : μ ∈ core_arithmetic_le_lem 𝔱 ∧ ε *ᵥ μ = μ ∧ MatrixLinearNs2588 D.L 1 μ ∧ e *ᵥ μ ≠ 0 ∧ μ - e *ᵥ μ ∈ core_arithmetic_le_lem (prod_eq_of_matrix_sum_lem D U t) ∧ prod_eq_of_matrix_sum_lem D U t ≤ 𝔱
  ww : w ∈ G D.L ℂ ∧ w.1 * e = e ∧ (∀ a ∈ core_arithmetic_le_lem 𝔱, w ∈ abs_exists_lem a) ∧ 0 < q ∧ PolynomialRingsNs1866 q w.1 ∧ PolynomialRingsNs1866 q w⁻¹.1 ∧
    (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧ ∀ k ∈ G D.L ℂ, (k ∈ sum_iff_lem {e} → (∀ a ∈ core_arithmetic_le_lem (prod_eq_of_matrix_sum_lem D U t), k ∈ abs_exists_lem a) → k ∈ sum_iff_lem {w.1}) ∧
      ∀ a, a ≠ 0 → e *ᵥ a = a → k ∈ sum_iff_lem {w.1} ⊓ abs_exists_lem a → k ∈ sum_iff_lem {e}
def IsArtinGaloisExistsPred156 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y U t (B E q : ℕ) e x 𝔱 δ (R : MatrixLinearNs932 D.L (core_arithmetic_le_lem 𝔱)) F, CoreArithmeticNs4008 D y U t B → CoreArithmeticNs638 D U e →
  WittSubspaceNs24 D y U t E x 𝔱 δ → ArtinGaloisNs2632 x δ R F q → R.PolynomialRingsNs1906 e ∧ IsMatrixMemPred6 F e ∧ e.map star = e ∧ ∃ ε μ w q', q' ≤ (B + q + 2) ^ c ∧ combinatoricsGraphDef_198 D U 𝔱 t e ε μ w q'
def IsSubmoduleAbsExistsPred60 : Prop := ∀ D D' : PolynomialRingsNs280, ∃ (c : ℕ) (F₀ : AlgClosureLoc10), FiniteDimensional ℚ F₀ ∧ (∀ z ∈ F₀, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F₀ ∧ star z = z) ∧
  ∀ y y' U U' β e e' ψ (N N' : ℕ), D.CoreArithmeticNs236 U y → D'.CoreArithmeticNs236 U' y' → CoreArithmeticNs6 ψ U U' β e e' → D.SchemesCurvesNs30 (coreArithmeticDef_62 D U) N → D'.SchemesCurvesNs30 (coreArithmeticDef_62 D' U') N' →
    PolynomialRingsNs8 D.L D'.L e e' ψ ∧ (∀ σ : ℂ ≃+* ℂ, CoreArithmeticNs3388 F₀ σ (.refl ℂ) → e.map σ = e → ψ.map σ = ψ) ∧ ∀ T (R : MatrixLinearNs932 D.L T), R.PolynomialRingsNs1906 e →
      0 < c ∧ PolynomialRingsNs1866 (c * N ^ 2) e ∧ PolynomialRingsNs1866 (c * N' ^ 2) e'
end PureShimura.CoreArithmeticNs2568
