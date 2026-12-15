module
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

def NoRatPairing : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f

def RatInjective (N : ℕ) : Prop := ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n

abbrev BinaryPolynomial : Type := ℚ[X][X]

def ev (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := f.evalEval z.1 z.2

structure Plane (K : Type) [Field K] [CharZero K] where
  x : K
  y : K
  D₁ : Derivation ℚ K K
  D₂ : Derivation ℚ K K
  independent : AlgebraicIndependent ℚ ![x, y]
  core_arithmetic_prop_lem_1492 : ∀ z : K, IsAlgebraic ℚ⟮x, y⟯ z
  dual : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1

section Defs
variable {K : Type} [Field K] [CharZero K]

def Plane.matrix_linear_eq_lem_128 (P : Plane K) (u v : K) : K := P.D₁ u * P.D₂ v - P.D₂ u * P.D₁ v

def Plane.polynomial_rings_eq_lem_74 (P : Plane K) (g : BinaryPolynomial) : K := aevalAeval P.x P.y g

def WittSubspaceNs64 (O : ValuationSubring K) (z : K) : Prop := ∀ p : ℚ[X], p ≠ 0 → O.valuation (aeval z p) = 1

def DivisorialModels (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ z, WittSubspaceNs64 O z

def Plane.ArtinGaloisRegularNs (P : Plane K) (O : ValuationSubring K) (m : ℕ) (φ : K) : Prop :=
  ∃ u ∈ O, ∃ v ∈ O, ∃ c ∈ O, φ = c * P.matrix_linear_eq_lem_128 u v ^ m

def Plane.IsMvpolyPolySumNeZeroPred (P : Plane K) (O : ValuationSubring K) (φ : K) : Prop := ∃ (n : ℕ) (c u v : Fin n → K),
  (∀ i, O.valuation (c i) < 1) ∧ φ = ∑ i, c i * (P.matrix_linear_eq_lem_128 (u i) (v i) / (u i * v i))
end Defs

def mvpoly_poly_tot_deg_le_lem (G : BinaryPolynomial) : BinaryPolynomial := ∑ n ∈ G.support, monomial n (derivative (G.coeff n))

def Smooth2 (G : BinaryPolynomial) : Prop := ∃ p q r : BinaryPolynomial, p * mvpoly_poly_tot_deg_le_lem G + q * derivative G + r * G = 1

def IsContExistsPred2 (G A : BinaryPolynomial) : Prop := A.natDegree < G.natDegree ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω]
  (O : ValuationSubring Ω) (x ρ : Ω), (∀ q : ℚ, (q : Ω) ∈ O) → x ∉ O → aevalAeval x ρ G = 0 →
    O.valuation (x * aevalAeval x ρ A / aevalAeval x ρ (derivative G)) < 1

def CoreArithmeticNs3170 (f : BinaryPolynomial) (a : ℚ) : Prop := Smooth2 (f - C (C a)) ∧ ∃ A₁ A₂ : BinaryPolynomial, IsContExistsPred2 (f - C (C a)) A₁ ∧
  IsContExistsPred2 (f - C (C a)) A₂ ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (x ρ : Ω), aevalAeval x ρ f = (a : Ω) ∧
    Transcendental ℚ (aevalAeval x ρ A₂ / aevalAeval x ρ A₁)

abbrev E : Type := FractionRing BinaryPolynomial

def ι (g : BinaryPolynomial) : E := algebraMap BinaryPolynomial E g

def Closed2 (f : BinaryPolynomial) : Prop := ∀ z : E, IsAlgebraic ℚ⟮ι f⟯ z → z ∈ ℚ⟮ι f⟯

def IsSubmoduleEqPred28 (f : BinaryPolynomial) (O : ValuationSubring E) : Prop := (∀ c ∈ ℚ⟮ι f⟯, c ∈ O) ∧ ι (C X) ∉ O

def LogHeightFinrankSurjStruct (f : BinaryPolynomial) (φ : Fin f.natDegree → BinaryPolynomial) : Prop := LinearIndependent ℚ⟮ι f⟯ (fun i => ι (φ i)) ∧
  (∃ i, φ i = C X) ∧ ∀ i O, IsSubmoduleEqPred28 f O → ι (φ i) / ι (C X) ∈ O

def IsDerivValLtPred (f A : BinaryPolynomial) : Prop := ∀ O, IsSubmoduleEqPred28 f O → O.valuation (ι (C X) * ι A / ι (derivative f)) < 1

def IsAbsExistsPred144 (f : BinaryPolynomial) (a b : ℚ) (H : BinaryPolynomial) : Prop := ∀ c : ℚ, c ≠ 0 →
  {z : ℚ × ℚ | ev H z ≠ 0 ∧ ∃ s : ℚ, c * s ^ 3 * (ev f z - b) = ev f z - a}.Finite

def MvpolyPolyAbsStruct44 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : Plane K) (s : K) (m : ℕ) (φ : Fin 3 → K),
  ℚ⟮P.x, P.y, s⟯ = ⊤ → AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0] →
  (∀ i O, DivisorialModels O → P.ArtinGaloisRegularNs O m (φ i)) → ∃ H : BinaryPolynomial, H ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F],
    {p : Fin 3 → F | (∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 →
      MvPolynomial.aeval p R = 0) ∧ aevalAeval (p 0) (p 1) H ≠ 0}.Finite

def PolynomialRingsStruct156 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M)
  (K₀ : IntermediateField ℚ M) (D : Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → (∀ g ∈ K₀, D g / g ∈ O) →
    ∀ z : M, IsAlgebraic K₀ z → D z / z ∈ O

def IsMatrixMatrixEqPred : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (x : K), Transcendental k x →
  FiniteDimensional k⟮x⟯ K → (∀ z : K, IsAlgebraic k z → ∃ c : k, algebraMap k K c = z) →
  (∃ φ : Fin (Module.finrank k⟮x⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = x) ∧ ∀ i,
    IsIntegral (Algebra.adjoin k {x}) (φ i) ∧ IsIntegral (Algebra.adjoin k {x⁻¹}) (φ i / x)) ∨
  ∃ α : Fin 2 → K, LinearIndependent k α ∧ ∀ i, (∀ g : K, IsIntegral (Algebra.adjoin k {x}) g →
    (Algebra.trace k⟮x⟯ K (α i * g) : K) ∈ Algebra.adjoin k {x}) ∧ ∀ O : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ O) → x ∉ O → O.valuation (x * α i) < 1

def CoreArithmeticNs2126 (A : ℕ) : Prop := ∀ (r : ℕ) (x : Fin r → ℤ), r = 3 ∨ r = 4 → ∑ i, x i = 0 →
  (∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) → Finset.univ.gcd x = 1 →
    ∀ i, |(x i : ℝ)| ≤ Real.exp A * (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ 4

def IsPolynomialRingsEqPred576 : Prop := ∀ A : ℕ, CoreArithmeticNs2126 A → RatInjective (24 + 2 * A)

def CoreArithmeticNs502 : Prop := ∀ f : MvPolynomial (Fin 2) ℚ, (Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) →
  ∃ g : BinaryPolynomial, g.Monic ∧ 2 ≤ g.natDegree ∧ Function.Bijective (ev g)

def WittSubspaceNs154 : Prop := ∀ R : BinaryPolynomial, R.Monic → (R.map (evalRingHom 0)).Separable →
  ∃ η : Fin R.natDegree → PowerSeries ℂ, (∀ i, aevalAeval PowerSeries.X (η i) R = 0) ∧ ∀ M : ℕ, ∃ B δ : ℝ, 0 < δ ∧
    ∀ s θ : ℂ, ‖s‖ ≤ δ → aevalAeval s θ R = 0 → ∃ i, ‖θ - (PowerSeries.trunc M (η i)).eval s‖ ≤ B * ‖s‖ ^ M ∧
      ∀ θ' : ℂ, aevalAeval s θ' R = 0 → ‖θ' - θ‖ ≤ δ → θ' = θ

def CoreArithmeticNs106 : Prop := ∀ (η : PowerSeries ℂ) (e D W : ℕ), 0 < D → (∃ j, e < j ∧ PowerSeries.coeff j η ≠ 0) →
  ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T ⊆ Finset.Icc n (n + W), (∀ l ∈ T, ∃ m : ℤ,
    ‖(m : ℂ) / (D * l ^ e) - (PowerSeries.trunc M η).eval (1 / l : ℂ)‖ ≤ B * (1 / l : ℝ) ^ M) → T.card ≤ e + 1

def IsAbsNeZeroPred : Prop := ∀ R : BinaryPolynomial, R.Monic → (∀ q : ℚ[X], R.eval q ≠ 0) → {s : ℚ | ∀ θ, R.evalEval s θ ≠ 0}.Infinite

def CoreArithmeticNs2496 : Prop := WittSubspaceNs154 → CoreArithmeticNs106 → IsAbsNeZeroPred

def ArtinGaloisNs2830 : Prop := IsAbsNeZeroPred → ∀ f : BinaryPolynomial, Function.Surjective (ev f) → Closed2 f

def TensorLiouvilleLocalNs : Prop := ∀ f : BinaryPolynomial, f.Monic → 1 ≤ f.natDegree → Closed2 f → (∃ φ, LogHeightFinrankSurjStruct f φ) ∨
  ∃ A : Fin 2 → BinaryPolynomial, LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) ∧ ∀ i, IsDerivValLtPred f (A i)

def WittSubspaceNs1152 : Prop := IsMatrixMatrixEqPred → TensorLiouvilleLocalNs

def MatrixLinearNs758 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℕ) (φ : Fin n → K),
  (∀ c : Fin n → K, (∀ i, D (c i) = 0) → ∑ i, c i * φ i = 0 → c = 0) ↔
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det ≠ 0

def SchemesCurvesConstructionNs : Prop := ∀ f : BinaryPolynomial, 1 ≤ f.natDegree → Closed2 f → ∃ D : Derivation ℚ E E, D (ι (C X)) = 1 ∧
  (∀ g, D (ι g) * ι (derivative f) = ι (mvpoly_poly_tot_deg_le_lem g * derivative f - derivative g * mvpoly_poly_tot_deg_le_lem f)) ∧ ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯

def IsMatrixLinearLePred26 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (k : IntermediateField ℚ K) (n : ℕ)
  (φ : Fin (n + 1) → K), (∀ z, D z = 0 ↔ z ∈ k) → LinearIndependent k φ → ∃ c : Fin (n + 1) → K,
    (∀ j < n, ∑ i, c i * D^[j] (φ i) = 0) ∧ ∑ i, c i * D^[n] (φ i) ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω]
      (γ : Fin (n + 1) → Ω), γ ≠ 0 → (∀ i, IsAlgebraic k (γ i)) → ∑ i, algebraMap K Ω (c i) * γ i ≠ 0

def ArtinGaloisNs1386 : Prop := MatrixLinearNs758 → IsMatrixLinearLePred26

def ArtinGaloisNs1356 : Prop := ∀ (f φ : BinaryPolynomial), f.Monic → 1 ≤ f.natDegree → (∀ O, IsSubmoduleEqPred28 f O → ι φ / ι (C X) ∈ O) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : E, algebraMap E Ω c ∈ O) → x ∉ O → aevalAeval x ρ f = algebraMap E Ω (ι f) →
      ∃ γ : Ω, IsAlgebraic ℚ⟮ι f⟯ γ ∧ O.valuation (aevalAeval x ρ φ / x - γ) < 1

def MatrixLinearNs2730 : Prop := ∀ (K : Type) [Field K] [CharZero K] (F Φ : K[X][X]), F.Monic →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : K, algebraMap K Ω c ∈ O) → x ∉ O → aevalAeval x ρ F = 0 → O.valuation (aevalAeval x ρ Φ / x) = 1) →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = F.natDegree

def WittSubspaceNs48 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K), ∃ τ : K →+* PowerSeries K,
  ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial

def MatrixLinearNs1750 : Prop := ∀ (K : Type) [Field K] (F Φ : K[X][X]) (x : K) (η : PowerSeries K) (n : ℕ),
  aevalAeval (PowerSeries.C x + PowerSeries.X) η F = 0 →
  (derivative F).evalEval x (PowerSeries.constantCoeff η) ≠ 0 →
  (aevalAeval (PowerSeries.C x + PowerSeries.X) η Φ).order = n →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 →
  ∃ x' y' : K, F.evalEval x' y' = 0 ∧ (x', y') ≠ (x, PowerSeries.constantCoeff η)

def IsInjNatDegEqPred : Prop := ∀ (f : BinaryPolynomial) (φ : Fin f.natDegree → BinaryPolynomial), f.Monic → Closed2 f → LogHeightFinrankSurjStruct f φ →
  ¬ Function.Injective (ev f)

def ArtinGaloisNs2418 : Prop := SchemesCurvesConstructionNs → IsMatrixLinearLePred26 → ArtinGaloisNs1356 → MatrixLinearNs2730 → WittSubspaceNs48 → MatrixLinearNs1750 → IsInjNatDegEqPred

def MatrixLinearAttributeNs : Prop := ∀ f : BinaryPolynomial, {a : ℚ | ¬ Smooth2 (f - C (C a))}.Finite

def ConvexMeasureNs18 : Prop := ∀ G : BinaryPolynomial, G.Monic → Smooth2 G → ∃ (w : ℚ[X]) (p q : BinaryPolynomial), w ≠ 0 ∧ p * G + q * derivative G = C w

def ArtinGaloisNs1770 : Prop := ∀ f A : BinaryPolynomial, f.Monic → 1 ≤ f.natDegree → IsDerivValLtPred f A →
  {a : ℚ | ¬ IsContExistsPred2 (f - C (C a)) (A %ₘ (f - C (C a)))}.Finite

def IsLinIndepNatDegAbsLePred : Prop := ∀ (f : BinaryPolynomial) (A : Fin 2 → BinaryPolynomial), f.Monic → 1 ≤ f.natDegree → Closed2 f →
  LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) → (∀ i, IsDerivValLtPred f (A i)) → {a : ℚ | ¬ CoreArithmeticNs3170 f a}.Finite

def PolynomialRingsNs1988 : Prop := SchemesCurvesConstructionNs → MatrixLinearAttributeNs → ConvexMeasureNs18 → ArtinGaloisNs1770 → IsLinIndepNatDegAbsLePred

def Lift : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : Plane K) (O : ValuationSubring K),
  ∃ (P' : Plane (AlgebraicClosure K)) (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧
    P'.y = algebraMap K _ P.y ∧ O'.comap (algebraMap K _) = O ∧ ∀ z, P'.D₁ (algebraMap K _ z) = algebraMap K _ (P.D₁ z) ∧
      P'.D₂ (algebraMap K _ z) = algebraMap K _ (P.D₂ z)

def ArtinGaloisNs3092 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : Plane K) (O : ValuationSubring K) (z : K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → O ≠ ⊤ → WittSubspaceNs64 O z → ∃ π : K, π ≠ 0 ∧ O.valuation π < 1 ∧
    (∀ w, O.valuation w < 1 → w / π ∈ O) ∧ ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w

def Frame : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : Plane K) (O : ValuationSubring K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → DivisorialModels O → ∃ u ∈ O, ∃ v ∈ O, ∃ (P' : Plane (AlgebraicClosure K))
    (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧ P'.y = algebraMap K _ P.y ∧
      O'.comap (algebraMap K _) = O ∧ ∀ φ : K, P'.IsMvpolyPolySumNeZeroPred O' (algebraMap K _ φ) → ∃ c ∈ O, φ = c * P.matrix_linear_eq_lem_128 u v

def ArtinGaloisGaussNs : Prop := PolynomialRingsStruct156 → Lift → ArtinGaloisNs3092 → Frame

def IsMatrixLinearEqZeroPred40 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (P : Plane M) (O : ValuationSubring M)
  (G A : BinaryPolynomial), G.Monic → Smooth2 G → IsContExistsPred2 G A → (∀ q : ℚ, (q : M) ∈ O) → ¬ WittSubspaceNs64 O P.x → P.IsMvpolyPolySumNeZeroPred O (P.polynomial_rings_eq_lem_74 A / P.polynomial_rings_eq_lem_74 G)

def CombinatoricsGraphValNs : Prop := ConvexMeasureNs18 → IsMatrixLinearEqZeroPred40

def ValStruct32 : Prop := ∀ (M : Type) [Field M] [CharZero M] (P : Plane M) (O : ValuationSubring M) (G A : BinaryPolynomial),
  G.Monic → Smooth2 G → IsContExistsPred2 G A → O ≠ ⊤ → WittSubspaceNs64 O P.x → 1 ≤ O.valuation (P.polynomial_rings_eq_lem_74 G) → P.IsMvpolyPolySumNeZeroPred O (P.polynomial_rings_eq_lem_74 A / P.polynomial_rings_eq_lem_74 G)

def ArtinGaloisValuationNs6 : Prop := ConvexMeasureNs18 → ValStruct32

def PolynomialRingsStruct236 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : Plane K) (s : K) (f A₁ A₂ B : BinaryPolynomial) (a b : ℚ),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → f.Monic → a ≠ b → s ^ 3 * (P.polynomial_rings_eq_lem_74 f - b) = P.polynomial_rings_eq_lem_74 f - a → Smooth2 (f - C (C a)) →
  Smooth2 (f - C (C b)) → IsContExistsPred2 (f - C (C a)) A₁ → IsContExistsPred2 (f - C (C a)) A₂ → IsContExistsPred2 (f - C (C b)) B →
  ∀ O, DivisorialModels O → P.ArtinGaloisRegularNs O 3 (P.polynomial_rings_eq_lem_74 (A₁ * A₂ * B) / ((P.polynomial_rings_eq_lem_74 f - a) ^ 2 * (P.polynomial_rings_eq_lem_74 f - b)))

def ArtinGaloisNs906 : Prop := ConvexMeasureNs18 → Frame → IsMatrixLinearEqZeroPred40 → ValStruct32 → PolynomialRingsStruct236

def CombinatoricsGraphNs30 : Prop := ∀ (f : BinaryPolynomial) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → Smooth2 (f - C (C a)) →
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (P : Plane K) (s : K), ℚ⟮P.x, P.y, s⟯ = ⊤ ∧
    FiniteDimensional ℚ⟮P.x, P.y⟯ K ∧ s ^ 3 * (P.polynomial_rings_eq_lem_74 f - b) = P.polynomial_rings_eq_lem_74 f - a ∧ ∀ (F : Type) [Field F] [CharZero F]
      (p : Fin 3 → F), p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a →
        ∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 → MvPolynomial.aeval p R = 0

def PolynomialRingsNs88 : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] (P : Plane K) (x ρ : Ω)
  (U V W : BinaryPolynomial), U ≠ 0 → aevalAeval x ρ U = 0 → Transcendental ℚ (aevalAeval x ρ V / aevalAeval x ρ W) →
    AlgebraicIndependent ℚ ![P.polynomial_rings_eq_lem_74 U / P.polynomial_rings_eq_lem_74 W, P.polynomial_rings_eq_lem_74 V / P.polynomial_rings_eq_lem_74 W]

def FinrankSubmoduleStruct8 : Prop := ∀ (f : BinaryPolynomial) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → CoreArithmeticNs3170 f a → CoreArithmeticNs3170 f b →
  ∃ H : BinaryPolynomial, H ≠ 0 ∧ IsAbsExistsPred144 f a b H

def ArtinGaloisNs2582 : Prop := MvpolyPolyAbsStruct44 → PolynomialRingsStruct236 → CombinatoricsGraphNs30 → PolynomialRingsNs88 → FinrankSubmoduleStruct8

def CoreArithmeticNs148 : Prop := ∀ (f G : BinaryPolynomial) (a b : ℚ), Irreducible G → a ≠ b → (ev f '' {z | ev G z = 0}).Finite ∨
  (ev f '' {z | ev G z = 0})ᶜ.Finite ∨ ∃ R : BinaryPolynomial, R.Monic ∧ Irreducible R ∧ 2 ≤ R.natDegree ∧
    {z | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0}.Finite

def ArtinGaloisNs1822 : Prop := ∀ (R : BinaryPolynomial) (c c' : ℚ) (q q' : ℚ[X]), R.Monic → Irreducible R → 2 ≤ R.natDegree → c ≠ 0 →
  c' ≠ 0 → aevalAeval (C c * X ^ 3) q R = 0 → aevalAeval (C c' * X ^ 3) q' R = 0 → ∃ r : ℚ, c = c' * r ^ 3

def MatrixLinearNs24 : Prop := ∀ (f H : BinaryPolynomial) (a b : ℚ), a ≠ b → H ≠ 0 → IsAbsExistsPred144 f a b H → ¬ Function.Bijective (ev f)

def PolynomialRingsNs1002 : Prop := IsAbsNeZeroPred → CoreArithmeticNs148 → ArtinGaloisNs1822 → MatrixLinearNs24

structure WittSubspaceNs1034 : Prop where
  wittSubspaceDef_454 : CoreArithmeticNs502
  witt_subspace_eq_lem_2160 : WittSubspaceNs154
  contNormDef : CoreArithmeticNs106
  linear_recurrence_eq_lem_776 : CoreArithmeticNs2496
  artin_galois_eq_lem_1938 : ArtinGaloisNs2830
  witt_subspace_eq_lem_192 : WittSubspaceNs1152
  matrix_linear_eq_lem_8932 : MatrixLinearNs758
  combinatoricsGraphDef_480 : SchemesCurvesConstructionNs
  matrix_eq_lem_1484 : ArtinGaloisNs1386
  artin_galois_eq_lem_9512 : ArtinGaloisNs1356
  matrix_linear_eq_lem_12008 : MatrixLinearNs2730
  taylor : WittSubspaceNs48
  matrix_linear_eq_lem_10254 : MatrixLinearNs1750
  artin_galois_eq_lem_8106 : ArtinGaloisNs2418
  matrix_linear_eq_lem_10988 : MatrixLinearAttributeNs
  simple : ConvexMeasureNs18
  specialise : ArtinGaloisNs1770
  polynomial_rings_eq_lem_5794 : PolynomialRingsNs1988
  lift : Lift
  artin_galois_eq_lem_5300 : ArtinGaloisNs3092
  finPlaceAbsDef : ArtinGaloisGaussNs
  core_arithmetic_eq_lem_10720 : CombinatoricsGraphValNs
  artin_galois_eq_lem_4046 : ArtinGaloisValuationNs6
  artin_galois_eq_lem_214 : ArtinGaloisNs906
  cover : CombinatoricsGraphNs30
  independent : PolynomialRingsNs88
  matrix_linear_eq_lem_4504 : ArtinGaloisNs2582
  contDef_14 : CoreArithmeticNs148
  artin_galois_eq_lem_7262 : ArtinGaloisNs1822
  derivDef_126 : PolynomialRingsNs1002

theorem WittSubspaceNs1034.top (h : WittSubspaceNs1034) (L : MvpolyPolyAbsStruct44) (I : PolynomialRingsStruct156) (R : IsMatrixMatrixEqPred) : NoRatPairing := by
  intro f hf
  obtain ⟨g, hm, hd, hb⟩ := h.wittSubspaceDef_454 f hf
  have hd' : 1 ≤ g.natDegree := by omega
  have hH := h.linear_recurrence_eq_lem_776 h.witt_subspace_eq_lem_2160 h.contNormDef
  have hc := h.artin_galois_eq_lem_1938 hH g hb.2
  rcases h.witt_subspace_eq_lem_192 R g hm hd' hc with ⟨φ, hφ⟩ | ⟨A, hA, hA'⟩
  · exact h.artin_galois_eq_lem_8106 h.combinatoricsGraphDef_480 (h.matrix_eq_lem_1484 h.matrix_linear_eq_lem_8932) h.artin_galois_eq_lem_9512 h.matrix_linear_eq_lem_12008 h.taylor h.matrix_linear_eq_lem_10254
      g φ hm hc hφ hb.1
  · have hfin := h.polynomial_rings_eq_lem_5794 h.combinatoricsGraphDef_480 h.matrix_linear_eq_lem_10988 h.simple h.specialise g A hm hd' hc hA hA'
    obtain ⟨a, ha⟩ := hfin.exists_notMem
    obtain ⟨b, hb'⟩ := (hfin.insert a).exists_notMem
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq, not_or, not_not] at ha hb'
    obtain ⟨H, h0, h_lt_hyp_1960⟩ := h.matrix_linear_eq_lem_4504 L (h.artin_galois_eq_lem_214 h.simple (h.finPlaceAbsDef I h.lift h.artin_galois_eq_lem_5300)
      (h.core_arithmetic_eq_lem_10720 h.simple) (h.artin_galois_eq_lem_4046 h.simple)) h.cover h.independent g a b hm hd' (Ne.symm hb'.1) ha hb'.2
    exact h.derivDef_126 hH h.contDef_14 h.artin_galois_eq_lem_7262 g H a b (Ne.symm hb'.1) h0 h_lt_hyp_1960 hb

end Arithmetic2.Deduction.RationalValues
