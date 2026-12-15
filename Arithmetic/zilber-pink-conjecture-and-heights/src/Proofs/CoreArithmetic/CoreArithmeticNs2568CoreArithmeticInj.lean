import Proofs.ArtinGalois.CoreArithmeticNs2568MatrixLinearNs932
import Proofs.PolynomialRings.PolynomialRingsNs606NormNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix NumberField
open L (MatrixLinearNs2814 matrixDef_210)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open E (AlgClosureLoc10 MatrixLinearNs2246)
open PolynomialRingsNs606 (MatrixLinearNs2716 CoreArithmeticNs4008 CoreArithmeticNs638 WittSubspaceNs24 CoreArithmeticNs6 MatrixLinearNs1280 coreArithmeticDef_62 prod_eq_of_matrix_sum_lem IsMatrixExistsPred156 IsMvpolyPolyEqZeroPred22 CoreArithmeticNs42 IsMatrixLtPred28 ConvexMeasureCellNs8 IsSumExistsPred4 PolynomialRingsNs2190 MatrixLinearNs1204 IsSubmoduleLogCardExistsPred MatrixLinearNs898)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 euclid_norm_eq_lem_8 ArtinGaloisNs72)
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 CoreArithmeticNs40 artin_galois_iff_lem_86)

abbrev CoreArithmeticInjNs2 := Nat.Primes
abbrev MatrixLinearNs1452 (n : ℕ) := GL (Fin n) ℚ
section
variable {n : ℕ}
def convexMeasureDef_662 (l : ℕ) [Fact l.Prime] : MatrixLinearNs1452 n →* PolynomialRingsNs2040 n l := GeneralLinearGroup.map (Rat.castHom ℚ_[l])
def submoduleZmodDef_2 : matrixLinearDef_768 n →* MatrixLinearNs1452 n := GeneralLinearGroup.map (Int.castRingHom ℚ)
def mvpoly_poly_eq_zero_of_prime_val_lem {l : ℕ} [Fact l.Prime] (v : CoreArithmeticNs226 l) : PolynomialRingsNs2040 n l →* GL (Fin n) ℂ := GeneralLinearGroup.map v.κ
def matrixMatrixDef_208 {a b : Type} (R : Type) [CommRing R] (A : Matrix a b ℤ) : Matrix a b R := A.map Int.cast
def MatrixLinearNs44 (L : MatrixMatrixSumStruct n) (a : IsPolynomialRingsEqPred490 n ℂ) (u : ℂ) (g : CoreArithmeticNs1920 n ℂ) : Prop := ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = u ^ i • y
end
def Q (D : PolynomialRingsNs280) : Subgroup (MatrixLinearNs1452 D.n) := G D.L ℚ ⊓ .closure {g | D.Hom D g.1}
def IsCoprimeNormIffPred : Prop := ∀ D : PolynomialRingsNs280, (∀ g ∈ G D.L ℚ, (∀ l : CoreArithmeticInjNs2, convexMeasureDef_662 l g ∈ G D.L ℚ_[l]) ∧ (g ∈ Q D ↔ D.MatrixLinearNs62 D g.1) ∧
    ((∃ x ∈ D.X, coreArithmeticDef_224 g.1 x ∈ D.X) → g ∈ Q D)) ∧
  (∀ (M : ℕ) g, 0 < M → ((∀ l : CoreArithmeticInjNs2, AbelianHeightsNs314 (polynomialRingsDef_1212 l) ‖(M : ℚ_[l])‖⁻¹ (convexMeasureDef_662 l g)) ↔ CoreArithmeticNs3878 M g.1) ∧ (3 ∣ M →
    (g ∈ (D.core_arithmetic_eq_of_matrix_lem_476 M).map submoduleZmodDef_2 ↔ g ∈ Q D ∧ ∀ l : CoreArithmeticInjNs2, convexMeasureDef_662 l g ∈ IsMvpolyPolyTotDegEqZeroPred2 D.L (polynomialRingsDef_1212 l) ‖(M : ℚ_[l])‖))) ∧
  ∀ (q : ℕ) α, D.Hom D α → q.Coprime 3 → PolynomialRingsNs1684.Eqv q 3 α 1 → ∃ g ∈ Q D, g.1 = α
def CoreArithmeticNs1770 : Prop := ∀ D, IsPolynomialRingsNeZeroPred D → ∀ (T : Finset CoreArithmeticInjNs2) (g : ∀ l : CoreArithmeticInjNs2, PolynomialRingsNs2040 D.n l) (M : ℕ), 0 < M → (∀ l ∈ T, g l ∈ IsSubmoduleAbsExistsPred80 D.L ℚ_[l]) →
  (∀ l ∉ T, g l = 1) → ∃ q ∈ Q D, ∀ l : CoreArithmeticInjNs2, (g l)⁻¹ * convexMeasureDef_662 l q ∈ IsMvpolyPolyTotDegEqZeroPred2 D.L (polynomialRingsDef_1212 l) ‖(M : ℚ_[l])‖

structure CoreArithmeticNs3436 (D : PolynomialRingsNs280) (M : ℕ) (δ w : MatrixLinearNs1452 D.n) where
  (K' P : ∀ l : CoreArithmeticInjNs2, Subgroup (PolynomialRingsNs2040 D.n l))
  t : ∀ l : CoreArithmeticInjNs2, PolynomialRingsNs2040 D.n l
  e : ∀ l : CoreArithmeticInjNs2, CoreArithmeticNs1920 D.n ℚ_[l]
  (I J : CoreArithmeticInjNs2 → ℕ)
  T : Finset CoreArithmeticInjNs2
  pos : IsPolynomialRingsNeZeroPred D ∧ 0 < M ∧ 3 ∣ M ∧ ∀ l, l ∈ T ↔ l.1 ∣ M
  lo : ∀ l, CoreArithmeticNs3500 D.L (K' l) (P l) (convexMeasureDef_662 l δ) (convexMeasureDef_662 l w) (t l) (e l) (M.factorization l) (I l) (J l)
  q0 : ∃ q ∈ Q D, ∀ l, (t l)⁻¹ * convexMeasureDef_662 l q ∈ K' l
section
variable {D : PolynomialRingsNs280} {M : ℕ} {δ w : MatrixLinearNs1452 D.n} (g : CoreArithmeticNs3436 D M δ w)
def CoreArithmeticNs3436.Γ : Subgroup (matrixLinearDef_768 D.n) := D.core_arithmetic_eq_of_matrix_lem_476 3 ⊓ ⨅ l, (g.K' l).comap ((convexMeasureDef_662 l).comp submoduleZmodDef_2)
def CoreArithmeticNs3436.MatrixLinearNs1282 : Set (MatrixLinearNs1452 D.n) := {q | q ∈ Q D ∧ ∀ l, ∃ k ∈ g.P l, (k * g.t l)⁻¹ * convexMeasureDef_662 l q ∈ g.K' l}
def CoreArithmeticNs3436.CoreArithmeticNs82 (R : Finset (MatrixLinearNs1452 D.n)) : Prop := ↑R ⊆ g.MatrixLinearNs1282 ∧ ∀ q ∈ R, ∀ q' ∈ R, (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧
  (convexMeasureDef_662 l q')⁻¹ * d * convexMeasureDef_662 l q ∈ PolynomialRingsNs1298 D.L l) → q = q'
end
def MatrixLinearStruct202 : Prop := ∀ (D : PolynomialRingsNs280) M δ w (g : CoreArithmeticNs3436 D M δ w), ConvexMeasureCellNs8 D g.Γ M ∧ (∀ q ∈ g.MatrixLinearNs1282, CoreArithmeticNs3878 M q.1) ∧ ∃ R R' : Finset (MatrixLinearNs1452 D.n),
  R' ⊆ R ∧ ↑R ⊆ g.MatrixLinearNs1282 ∧ R.card ≤ 2 * M ^ (3 * D.n ^ 2) ∧ (∀ q ∈ g.MatrixLinearNs1282, ∃ q' ∈ R, q'⁻¹ * q ∈ g.Γ.map submoduleZmodDef_2) ∧ g.CoreArithmeticNs82 R' ∧
    R'.card = ∏ l ∈ g.T, g.J l
def IsCardAbsExistsPred6 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : MatrixLinearNs1452 D.n × MatrixLinearNs1452 D.n → Set (MatrixLinearNs1452 D.n)), D.n ≤ n →
  CoreArithmeticNs40 D 3 k z Δ → ConvexMeasureCellNs8 D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ CoreArithmeticNs3878 N a.1) ∧
          ∀ γ ∈ (D.core_arithmetic_eq_of_matrix_lem_476 3).map submoduleZmodDef_2, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (MatrixLinearNs1452 D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map submoduleZmodDef_2) →
  IsSumExistsPred4 D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, coreArithmeticDef_224 δ.1.1 x = x ∧ coreArithmeticDef_224 δ.2.1 x = x ∧ y = coreArithmeticDef_224 g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def IsAbsProdExistsPred10 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : CoreArithmeticNs3436 D M δ w), D.n ≤ n → CoreArithmeticNs40 D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ CoreArithmeticNs3878 N a.1 ∧ coreArithmeticDef_224 a.1 x = x) →
  IsSumExistsPred4 D g.Γ {y | ∃ q ∈ g.MatrixLinearNs1282, y = coreArithmeticDef_224 q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)

structure MatrixLinearNs2072 (D D₁ : PolynomialRingsNs280) (F : AlgClosureLoc10) (ε : CoreArithmeticNs1920 D.n ℂ) (q : ℕ) where
  ι : Matrix (Fin D₁.n) (Fin D.n) ℤ
  J : Matrix (Fin D₁.n) (Fin D.n) ℂ
  J' : Matrix (Fin D.n) (Fin D₁.n) ℂ
  m : ℕ
  O : Fin m → CoreArithmeticNs1920 D₁.n ℤ
  X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ
  s : Finset (ℂ ≃+* ℂ)
  complexAnalyticDef_134 : IsPolynomialRingsNeZeroPred D₁ ∧ 0 < q ∧ IsMatrixPrimeNormExistsPred4 D D₁ (matrixMatrixDef_208 ℚ ι) 1 q ∧ (matrix_linear_mem_lem_2370 D₁.L ℤ).det ∣ q ∧ ∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∃ ω' ∈ W.IsMvpolyPolyExistsPred54 D₁, matrixMatrixDef_208 ℚ ι * ω = ω' * matrixMatrixDef_208 ℚ ι
  one : ∑ i, O i * ι * X i = 1 ∧ ∀ i, E.IsMvpolyPolyExistsPred54 D₁ ⊤ (O i)
  combinatoricsGraphDef_306 : J' * J = ε ∧ J * ε = J ∧ ε * J' = J' ∧ J * J' * matrixMatrixDef_208 ℂ ι = J ∧ J * J' ∈ cen D₁.L ℂ ∧ (∀ ω ∈ cen D₁.L ℂ, ∃ z : ℂ, ω * J = z • J) ∧
    ∀ a, ad D₁.L ℂ (J *ᵥ a) = J * ad D.L ℂ a * J'
  rat : IsMatrixMemPred6 F J ∧ IsMatrixMemPred6 F J' ∧ PolynomialRingsNs1866 q J ∧ PolynomialRingsNs1866 q J' ∧ (∀ σ : ℂ ≃+* ℂ, (¬ CoreArithmeticNs3388 F σ (.refl ℂ) → J' * J.map σ = 0) ∧ ∃! τ, τ ∈ s ∧ CoreArithmeticNs3388 F σ τ) ∧
    ∑ σ ∈ s, (J * J').map σ = 1
def SchemesCurvesNs116 (F : AlgClosureLoc10) : Prop := FiniteDimensional ℚ F ∧ ∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z
def IsDiscrFinrankExistsPred2 : Prop := ∀ D, IsPolynomialRingsNeZeroPred D → ∀ f, ∃ c : ℕ, ∀ (F : AlgClosureLoc10) [NumberField F] (ε : CoreArithmeticNs1920 D.n ℂ), SchemesCurvesNs116 F → Module.finrank ℚ F ≤ f → IsMatrixMemPred6 F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ cen D.L ℂ → (∀ ω ∈ cen D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : PolynomialRingsNs280) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (MatrixLinearNs2072 D D₁ F ε q)
section
variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q)
def MatrixLinearNs2072.ext (R : Type) [CommRing R] (k : CoreArithmeticNs1920 D.n R) : CoreArithmeticNs1920 D₁.n R := ∑ i, matrixMatrixDef_208 R (b.O i * b.ι) * k * matrixMatrixDef_208 R (b.X i)
def MatrixLinearNs2072.CoreArithmeticNs3786 (A : MatrixLinearNs1452 D₁.n) (A₀ : CoreArithmeticNs1920 D.n ℂ) : Prop := A ∈ G D₁.L ℚ ∧ b.J' * polynomial_rings_eq_of_matrix_lem_166 A.1 = A₀ * b.J'
def MatrixLinearNs2072.mvpoly_poly_eq_lem_4 (R : Finset (MatrixLinearNs1452 D₁.n)) : Finset (MatrixLinearNs898 D D₁) := R.image fun a => a⁻¹.1 * matrixMatrixDef_208 ℚ b.ι
structure MatrixLinearNs2072.PolynomialRingsNs1332 {l : ℕ} [Fact l.Prime] (v : CoreArithmeticNs226 l) (L : AlgClosureLoc10) (e₀ : CoreArithmeticNs1920 D.n ℂ) (h₀ x₀ : IsPolynomialRingsEqPred490 D.n ℂ) (e₁ e : CoreArithmeticNs1920 D₁.n ℚ_[l])
    (h h' x : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]) : Prop where
  on : b.J' * e₁.map v.κ = b.J' ∧ b.J' * e.map v.κ = e₀ * b.J' ∧ b.J' *ᵥ (v.κ ∘ h) = h₀ ∧ b.J' *ᵥ (v.κ ∘ x) = x₀
  off : ∀ σ : ℂ ≃+* ℂ, (¬ ∃ ρ, v.ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 F σ ρ) → b.J'.map σ * e₁.map v.κ = 0 ∧
    (CoreArithmeticNs3388 L σ (.refl ℂ) → b.J'.map σ *ᵥ (v.κ ∘ h') = h₀) ∧ (b.J'.map σ *ᵥ (v.κ ∘ h') = 0 ∨
      ∃ ρ, v.ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 (L ⊓ F) σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h') = ρ ∘ h₀)
end
def IsPolynomialRingsEqPred1150 (P : ∀ {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ}, MatrixLinearNs2072 D D₁ F ε q → Prop) : Prop :=
  ∀ D D₁ F ε q (b : MatrixLinearNs2072 D D₁ F ε q), ε ∈ cen D.L ℂ → P b
def IsMatrixExistsPred210 : Prop := IsPolynomialRingsEqPred1150 fun {D D₁ F ε _} b => (∀ (K : Type) [Field K] (κ : K →+* ℂ), ∃ Φ : G D.L K →* G D₁.L K, ∀ k,
    (Φ k).1.1 = b.ext K k.1.1 ∧ (Φ k).1.1 * matrixMatrixDef_208 K b.ι = matrixMatrixDef_208 K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ) ∧
  (∀ A₀ ∈ G D.L ℂ, IsMatrixMemPred6 F A₀.1 → ∃ A, b.CoreArithmeticNs3786 A A₀.1) ∧ ∀ (σ : ℂ ≃+* ℂ), ∀ k ∈ G D₁.L ℂ, ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ

structure ArtinGaloisNs846 (D D' : PolynomialRingsNs280) where
  (y x x' : IsPolynomialRingsEqPred490 D.n ℝ)
  (U 𝔱 val_fld_846 : MatrixLinearNs1520 D.n)
  t : IsPolynomialRingsEqPred490 D.n ℤ
  U' : MatrixLinearNs1520 D'.n
  β : MatrixLinearNs898 D D'
  e : CoreArithmeticNs1920 D.n ℂ
  e' : CoreArithmeticNs1920 D'.n ℂ
  ψ : Matrix (Fin D'.n) (Fin D.n) ℂ
  (p p' N : ℕ)
  F : AlgClosureLoc10
structure CoreArithmeticNs1540 {D D' : PolynomialRingsNs280} (i : ArtinGaloisNs846 D D') (c q : ℕ) where
  (δ δ' : CoreArithmeticNs1920 D.n ℚ)
  R : MatrixLinearNs932 D.L (core_arithmetic_le_lem i.𝔱)
  R' : MatrixLinearNs932 D.L (core_arithmetic_le_lem i.val_fld_846)
  (L L' : AlgClosureLoc10)
  ε : CoreArithmeticNs1920 D.n ℂ
  μ : IsPolynomialRingsEqPred490 D.n ℂ
  w : GL (Fin D.n) ℂ
  u : ℂ
  hy : IsPolynomialRingsNeZeroPred D ∧ D.CoreArithmeticNs236 i.U i.y ∧ CoreArithmeticNs6 i.ψ i.U i.U' i.β i.e i.e' ∧ i.p.Prime ∧ i.p'.Prime ∧ (i.p * i.p').Coprime 3 ∧
    i.p * i.p' ∣ q ∧ IsMvpolyPolyEqZeroPred22 D i.F i.e i.val_fld_846 ∧ IsLeast {N | IsMatrixExistsPred156 i.ψ (i.p * i.p') N} i.N
  IsMvpolyPolyCoeffNeZeroPred : ArtinGaloisNs2632 i.x δ R L q ∧ ArtinGaloisNs2632 i.x' δ' R' L' q ∧ Module.finrank ℚ ↥(L ⊔ L') ≤ c
  det_le_lem_16 : combinatoricsGraphDef_198 D i.U i.𝔱 i.t i.e ε μ w q ∧ prod_eq_of_matrix_sum_lem D i.U i.t ≤ i.val_fld_846 ∧ PolynomialRingsNs8 D.L D'.L i.e i.e' i.ψ ∧ R.PolynomialRingsNs1906 i.e ∧ R'.PolynomialRingsNs1906 i.e ∧ PolynomialRingsNs1866 q i.e
  pd : ∀ v : Val ℂ, v.ν (i.p * i.p') = 1 → MatrixLinearNs1610 D'.L R v R' c (v.ν q)⁻¹ i.e i.e' i.ψ
  fl : SchemesCurvesNs116 i.F ∧ (∀ z ∈ L, star z = z → z ∈ i.F) ∧ IsMatrixMemPred6 (L ⊓ i.F) i.e ∧ IsMatrixMemPred6 (L ⊓ i.F) ε ∧ IsMatrixMemPred6 (L ⊓ i.F) i.ψ ∧
    (∀ (l : CoreArithmeticInjNs2) (v : CoreArithmeticNs226 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧ ∀ σ, v.ArtinGaloisNs78 σ → ∃ τ ∈ s, CoreArithmeticNs3388 i.F σ τ) ∧
    ∃ (_ : NumberField i.F) (_ : NumberField ↥(L ⊔ i.F)), (discr i.F).natAbs + (discr ↥(L ⊔ i.F)).natAbs ≤ q
  un : u ∈ L ∧ u * star u = 1 ∧ IsIntegral ℤ (q * u) ∧ ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1
def IsArtinGaloisExistsPred562 : Prop := ∀ D D' : PolynomialRingsNs280, IsPolynomialRingsNeZeroPred D → ∃ c₀, ∀ c, c₀ ≤ c → ∀ f, ∃ n C : ℕ, ∀ P : Polynomial ℚ, ∃ (K : AlgClosureLoc10) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → WittSubspaceNs24 D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' val_fld_846 δ' N, CoreArithmeticNs4008 D y U t B → MatrixLinearNs2246 D' U' y' →
      (∃ N ≤ B, D'.SchemesCurvesNs30 (coreArithmeticDef_62 D' U') N) → CoreArithmeticNs6 ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → MatrixLinearNs1280 ψ p E δ →
      WittSubspaceNs24 D y U t E x' val_fld_846 δ' → MatrixLinearNs1280 ψ p' E δ' → IsMvpolyPolyEqZeroPred22 D K e val_fld_846 → IsLeast {N | IsMatrixExistsPred156 ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (CoreArithmeticNs1540 ⟨y, x, x', U, 𝔱, val_fld_846, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
section
variable {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q : ℕ}
structure CoreArithmeticNs1994 (s : CoreArithmeticNs1540 i c q) where
  (h x E F hw : IsPolynomialRingsEqPred490 D.n ℂ)
  B : Prop
  𝓛 : Finset CoreArithmeticInjNs2
  a : CoreArithmeticInjNs2 → ℕ
  v : ∀ l : CoreArithmeticInjNs2, CoreArithmeticNs226 l
  r : CoreArithmeticInjNs2 → ℝ
  submoduleDef_184 : MatrixLinearNs1262 s.R (core_arithmetic_le_lem i.val_fld_846) c i.e s.μ h x E F hw B
  pl : ∀ l ∈ 𝓛, ¬ l.1 ∣ i.p * i.p' ∧ 0 < a l ∧ l.1 ^ a l ∣ i.N ∧ 0 < r l ∧ r l * l.1 ^ (2 * a l - 2) < 1 ∧
    r l ^ c ^ 3 * l.1 ^ a l ≤ 1 ∧ ArtinGaloisNs1958 D.L (v l).toVal (core_arithmetic_le_lem i.𝔱) c i.e i.ψ h hw (r l)
def CoreArithmeticNs1994.N {s : CoreArithmeticNs1540 i c q} (τ : CoreArithmeticNs1994 s) : ℕ := ∏ l ∈ τ.𝓛, l.1 ^ τ.a l
structure MatrixLinearNs2634 {s : CoreArithmeticNs1540 i c q} (τ : CoreArithmeticNs1994 s) (c₁ C C' q₁ : ℕ) where
  D₁ : PolynomialRingsNs280
  b : MatrixLinearNs2072 D D₁ i.F s.ε q₁
  M : ℕ
  (δ w : MatrixLinearNs1452 D₁.n)
  g : CoreArithmeticNs3436 D₁ M δ w
  d : ∀ l ∈ τ.𝓛, ArtinGaloisNs1516 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (convexMeasureDef_662 l δ) (convexMeasureDef_662 l w) (g.t l)
  num : q ∣ q₁ ∧ D₁.n + c ≤ c₁ ∧ Module.finrank ℚ i.F ≤ c₁ ∧ M.Coprime (i.p * i.p') ∧ M ∣ q₁ ^ C' * τ.N ^ 2
  abs_lt_lem_58 : δ ≠ 1 ∧ b.CoreArithmeticNs3786 w s.w.1 ∧ ∀ a ∈ [δ, w], a ∈ Q D₁ ∧ CoreArithmeticNs3878 q₁ a.1 ∧ coreArithmeticDef_224 a.1 (coreArithmeticDef_224 (matrixMatrixDef_208 ℚ b.ι) i.x) = coreArithmeticDef_224 (matrixMatrixDef_208 ℚ b.ι) i.x
  on : ∀ l (m : l ∈ τ.𝓛), l ∈ g.T ∧ g.K' l = (d l m).K' ∧ g.P l = (d l m).P C ∧ g.e l = (d l m).e ∧
    g.I l * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * g.J l ∧ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 ∧
    b.PolynomialRingsNs1332 (τ.v l) s.L i.e τ.h τ.x (d l m).e₁ (d l m).e (d l m).h (d l m).h' (d l m).x
  off : ∀ l ∉ τ.𝓛, g.K' l = PolynomialRingsNs1298 D₁.L l ∧ g.P l = IsMvpolyPolyTotDegEqZeroPred2 D₁.L (polynomialRingsDef_1212 l) (l.1 ^ (3 * M.factorization l))⁻¹ ∧ g.e l = 0 ∧ g.I l = 1 ∧ g.J l = 1
end
def IsMatrixLinearEqPred320 (P : ℕ → ∀ {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q : ℕ}, CoreArithmeticNs1540 i c q → Prop) : Prop := ∀ D D' : PolynomialRingsNs280, ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (i : ArtinGaloisNs846 D D') q (s : CoreArithmeticNs1540 i c q), P C s
def IsCoreArithmeticExistsPred42 : Prop := IsMatrixLinearEqPred320 fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : CoreArithmeticNs1994 s, i.N ≤ (q * τ.N) ^ C
def PolynomialRingsStruct412 : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : PolynomialRingsNs280) (i : ArtinGaloisNs846 D D') c q q₁ (s : CoreArithmeticNs1540 i c q) (τ : CoreArithmeticNs1994 s) (b : MatrixLinearNs2072 D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (matrix_linear_mem_lem_2370 D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.CoreArithmeticNs3786 w s.w.1 → b.CoreArithmeticNs3786 δ δ₀ → MatrixLinearNs44 D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).ArtinGaloisNs78 ρ → CoreArithmeticNs3388 i.F ρ (.refl ℂ) → CoreArithmeticNs3388 s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : ArtinGaloisNs1516 D₁.L l c₁ (τ.a l) β τ.B (convexMeasureDef_662 l δ) (convexMeasureDef_662 l w) t₀), d.t₀ = t₀ ∧ b.PolynomialRingsNs1332 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def normSumDef_14 : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : PolynomialRingsNs280) (i : ArtinGaloisNs846 D D') c q q₁ (s : CoreArithmeticNs1540 i c q) (τ : CoreArithmeticNs1994 s) (b : MatrixLinearNs2072 D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).ArtinGaloisNs78 ρ → CoreArithmeticNs3388 i.F ρ (.refl ℂ) → CoreArithmeticNs3388 s.L ρ (.refl ℂ)) →
  ∃ (δ w t : MatrixLinearNs1452 D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.CoreArithmeticNs3786 w s.w.1 ∧ b.CoreArithmeticNs3786 δ δ₀ ∧ MatrixLinearNs44 D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ CoreArithmeticNs3878 (q₁ ^ C) a.1 ∧ coreArithmeticDef_224 a.1 (coreArithmeticDef_224 (matrixMatrixDef_208 ℚ b.ι) i.x) = coreArithmeticDef_224 (matrixMatrixDef_208 ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ sum_iff_lem {δ.1, w.1} ∧
    ∀ l : CoreArithmeticInjNs2, (l.1 ∣ i.p * i.p' → AbelianHeightsNs314 (polynomialRingsDef_1212 l) 1 (convexMeasureDef_662 l t)) ∧ (l ∉ τ.𝓛 → AbelianHeightsNs314 (polynomialRingsDef_1212 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (convexMeasureDef_662 l t)) ∧ (l ∈ τ.𝓛 →
      AbelianHeightsNs314 (polynomialRingsDef_1212 l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (convexMeasureDef_662 l t) ∧ ∀ β t₀ (d : ArtinGaloisNs1516 D₁.L l c₁ (τ.a l) β τ.B (convexMeasureDef_662 l δ) (convexMeasureDef_662 l w) t₀),
        b.PolynomialRingsNs1332 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → AbelianHeightsNs314 (polynomialRingsDef_1212 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * convexMeasureDef_662 l t))
def IsFinrankExistsPred100 : Prop := ∀ D D' : PolynomialRingsNs280, ∀ c f, ∃ c₁ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ (i : ArtinGaloisNs846 D D') q (s : CoreArithmeticNs1540 i c q) (τ : CoreArithmeticNs1994 s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : CoreArithmeticNs1994 s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (MatrixLinearNs2634 τ' c₁ C C' q₁)
def IsSubmodulePropPred4 (P : ℕ → ∀ {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q : ℕ} {s : CoreArithmeticNs1540 i c q} {τ : CoreArithmeticNs1994 s} {c₁ C C' q₁ : ℕ}, MatrixLinearNs2634 τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, ∃ C₀, ∀ C C', C₀ ≤ C → ∃ k, ∀ (D D' : PolynomialRingsNs280) (i : ArtinGaloisNs846 D D') q (s : CoreArithmeticNs1540 i c q) (τ : CoreArithmeticNs1994 s) q₁ (κ : MatrixLinearNs2634 τ c₁ C C' q₁), P k κ
end PureShimura.CoreArithmeticNs2568
