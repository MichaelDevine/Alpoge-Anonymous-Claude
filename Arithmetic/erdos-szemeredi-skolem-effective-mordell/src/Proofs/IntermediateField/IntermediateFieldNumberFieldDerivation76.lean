module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial IntermediateField

def NoRatPairingInternal : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f

def RatInjectiveInternal (N : ℕ) : Prop := ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n

abbrev aux_sym_3199 : Type := ℚ[X][X]

def ev (f : aux_sym_3199) (z : ℚ × ℚ) : ℚ := f.evalEval z.1 z.2

structure AuxNs1909 (K : Type) [Field K] [CharZero K] where
  x : K
  y : K
  D₁ : Derivation ℚ K K
  D₂ : Derivation ℚ K K
  independent : AlgebraicIndependent ℚ ![x, y]
  aux_sym_4310 : ∀ z : K, IsAlgebraic ℚ⟮x, y⟯ z
  dual : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1

section Defs
variable {K : Type} [Field K] [CharZero K]

def AuxNs1909.aux_sym_211 (P : AuxNs1909 K) (u v : K) : K := P.D₁ u * P.D₂ v - P.D₂ u * P.D₁ v

def AuxNs1909.aux_sym_262 (P : AuxNs1909 K) (g : aux_sym_3199) : K := aevalAeval P.x P.y g

def aux_sym_311 (O : ValuationSubring K) (z : K) : Prop := ∀ p : ℚ[X], p ≠ 0 → O.valuation (aeval z p) = 1

def aux_sym_6159 (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ z, aux_sym_311 O z

def AuxNs1909.AuxNs2595 (P : AuxNs1909 K) (O : ValuationSubring K) (m : ℕ) (φ : K) : Prop :=
  ∃ u ∈ O, ∃ v ∈ O, ∃ c ∈ O, φ = c * P.aux_sym_211 u v ^ m

def AuxNs1909.aux_sym_368 (P : AuxNs1909 K) (O : ValuationSubring K) (φ : K) : Prop := ∃ (n : ℕ) (c u v : Fin n → K),
  (∀ i, O.valuation (c i) < 1) ∧ φ = ∑ i, c i * (P.aux_sym_211 (u i) (v i) / (u i * v i))
end Defs

def aux_decl_278 (G : aux_sym_3199) : aux_sym_3199 := ∑ n ∈ G.support, monomial n (derivative (G.coeff n))

def auxDef_101 (G : aux_sym_3199) : Prop := ∃ p q r : aux_sym_3199, p * aux_decl_278 G + q * derivative G + r * G = 1

def auxDef_163 (G A : aux_sym_3199) : Prop := A.natDegree < G.natDegree ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω]
  (O : ValuationSubring Ω) (x ρ : Ω), (∀ q : ℚ, (q : Ω) ∈ O) → x ∉ O → aevalAeval x ρ G = 0 →
    O.valuation (x * aevalAeval x ρ A / aevalAeval x ρ (derivative G)) < 1

def aux_sym_8606 (f : aux_sym_3199) (a : ℚ) : Prop := auxDef_101 (f - C (C a)) ∧ ∃ A₁ A₂ : aux_sym_3199, auxDef_163 (f - C (C a)) A₁ ∧
  auxDef_163 (f - C (C a)) A₂ ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (x ρ : Ω), aevalAeval x ρ f = (a : Ω) ∧
    Transcendental ℚ (aevalAeval x ρ A₂ / aevalAeval x ρ A₁)

abbrev E : Type := FractionRing aux_sym_3199

def ι (g : aux_sym_3199) : E := algebraMap aux_sym_3199 E g

def aux_sym_223 (f : aux_sym_3199) : Prop := ∀ z : E, IsAlgebraic ℚ⟮ι f⟯ z → z ∈ ℚ⟮ι f⟯

def auxDef_12910 (f : aux_sym_3199) (O : ValuationSubring E) : Prop := (∀ c ∈ ℚ⟮ι f⟯, c ∈ O) ∧ ι (C X) ∉ O

def auxDef_4379 (f : aux_sym_3199) (φ : Fin f.natDegree → aux_sym_3199) : Prop := LinearIndependent ℚ⟮ι f⟯ (fun i => ι (φ i)) ∧
  (∃ i, φ i = C X) ∧ ∀ i O, auxDef_12910 f O → ι (φ i) / ι (C X) ∈ O

def auxDef_8450 (f A : aux_sym_3199) : Prop := ∀ O, auxDef_12910 f O → O.valuation (ι (C X) * ι A / ι (derivative f)) < 1

def auxDef_5136 (f : aux_sym_3199) (a b : ℚ) (H : aux_sym_3199) : Prop := ∀ c : ℚ, c ≠ 0 →
  {z : ℚ × ℚ | ev H z ≠ 0 ∧ ∃ s : ℚ, c * s ^ 3 * (ev f z - b) = ev f z - a}.Finite

def numberFieldMvpolyAevalDef_8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : AuxNs1909 K) (s : K) (m : ℕ) (φ : Fin 3 → K),
  ℚ⟮P.x, P.y, s⟯ = ⊤ → AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0] →
  (∀ i O, aux_sym_6159 O → P.AuxNs2595 O m (φ i)) → ∃ H : aux_sym_3199, H ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F],
    {p : Fin 3 → F | (∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 →
      MvPolynomial.aeval p R = 0) ∧ aevalAeval (p 0) (p 1) H ≠ 0}.Finite

def auxDef_4627 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M)
  (K₀ : IntermediateField ℚ M) (D : Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → (∀ g ∈ K₀, D g / g ∈ O) →
    ∀ z : M, IsAlgebraic K₀ z → D z / z ∈ O

def auxDef_65 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (x : K), Transcendental k x →
  FiniteDimensional k⟮x⟯ K → (∀ z : K, IsAlgebraic k z → ∃ c : k, algebraMap k K c = z) →
  (∃ φ : Fin (Module.finrank k⟮x⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = x) ∧ ∀ i,
    IsIntegral (Algebra.adjoin k {x}) (φ i) ∧ IsIntegral (Algebra.adjoin k {x⁻¹}) (φ i / x)) ∨
  ∃ α : Fin 2 → K, LinearIndependent k α ∧ ∀ i, (∀ g : K, IsIntegral (Algebra.adjoin k {x}) g →
    (Algebra.trace k⟮x⟯ K (α i * g) : K) ∈ Algebra.adjoin k {x}) ∧ ∀ O : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ O) → x ∉ O → O.valuation (x * α i) < 1

def AuxNs3655 (A : ℕ) : Prop := ∀ (r : ℕ) (x : Fin r → ℤ), r = 3 ∨ r = 4 → ∑ i, x i = 0 →
  (∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) → Finset.univ.gcd x = 1 →
    ∀ i, |(x i : ℝ)| ≤ Real.exp A * (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ 4

def auxDef_5246 : Prop := ∀ A : ℕ, AuxNs3655 A → RatInjectiveInternal (24 + 2 * A)

def AuxNs972 : Prop := ∀ f : MvPolynomial (Fin 2) ℚ, (Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) →
  ∃ g : aux_sym_3199, g.Monic ∧ 2 ≤ g.natDegree ∧ Function.Bijective (ev g)

def AuxNs989 : Prop := ∀ R : aux_sym_3199, R.Monic → (R.map (evalRingHom 0)).Separable →
  ∃ η : Fin R.natDegree → PowerSeries ℂ, (∀ i, aevalAeval PowerSeries.X (η i) R = 0) ∧ ∀ M : ℕ, ∃ B δ : ℝ, 0 < δ ∧
    ∀ s θ : ℂ, ‖s‖ ≤ δ → aevalAeval s θ R = 0 → ∃ i, ‖θ - (PowerSeries.trunc M (η i)).eval s‖ ≤ B * ‖s‖ ^ M ∧
      ∀ θ' : ℂ, aevalAeval s θ' R = 0 → ‖θ' - θ‖ ≤ δ → θ' = θ

def AuxNs218 : Prop := ∀ (η : PowerSeries ℂ) (e D W : ℕ), 0 < D → (∃ j, e < j ∧ PowerSeries.coeff j η ≠ 0) →
  ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T ⊆ Finset.Icc n (n + W), (∀ l ∈ T, ∃ m : ℤ,
    ‖(m : ℂ) / (D * l ^ e) - (PowerSeries.trunc M η).eval (1 / l : ℂ)‖ ≤ B * (1 / l : ℝ) ^ M) → T.card ≤ e + 1

def polyEvalDef_2 : Prop := ∀ R : aux_sym_3199, R.Monic → (∀ q : ℚ[X], R.eval q ≠ 0) → {s : ℚ | ∀ θ, R.evalEval s θ ≠ 0}.Infinite

def AuxNs4265 : Prop := AuxNs989 → AuxNs218 → polyEvalDef_2

def AuxNs6128 : Prop := polyEvalDef_2 → ∀ f : aux_sym_3199, Function.Surjective (ev f) → aux_sym_223 f

def AuxNs6074 : Prop := ∀ f : aux_sym_3199, f.Monic → 1 ≤ f.natDegree → aux_sym_223 f → (∃ φ, auxDef_4379 f φ) ∨
  ∃ A : Fin 2 → aux_sym_3199, LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) ∧ ∀ i, auxDef_8450 f (A i)

def AuxNs6576 : Prop := auxDef_65 → AuxNs6074

def AuxNs1902 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℕ) (φ : Fin n → K),
  (∀ c : Fin n → K, (∀ i, D (c i) = 0) → ∑ i, c i * φ i = 0 → c = 0) ↔
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det ≠ 0

def AuxNs6887 : Prop := ∀ f : aux_sym_3199, 1 ≤ f.natDegree → aux_sym_223 f → ∃ D : Derivation ℚ E E, D (ι (C X)) = 1 ∧
  (∀ g, D (ι g) * ι (derivative f) = ι (aux_decl_278 g * derivative f - derivative g * aux_decl_278 f)) ∧ ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯

def derivationDef_24 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (k : IntermediateField ℚ K) (n : ℕ)
  (φ : Fin (n + 1) → K), (∀ z, D z = 0 ↔ z ∈ k) → LinearIndependent k φ → ∃ c : Fin (n + 1) → K,
    (∀ j < n, ∑ i, c i * D^[j] (φ i) = 0) ∧ ∑ i, c i * D^[n] (φ i) ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω]
      (γ : Fin (n + 1) → Ω), γ ≠ 0 → (∀ i, IsAlgebraic k (γ i)) → ∑ i, algebraMap K Ω (c i) * γ i ≠ 0

def AuxNs3150 : Prop := AuxNs1902 → derivationDef_24

def AuxNs3088 : Prop := ∀ (f φ : aux_sym_3199), f.Monic → 1 ≤ f.natDegree → (∀ O, auxDef_12910 f O → ι φ / ι (C X) ∈ O) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : E, algebraMap E Ω c ∈ O) → x ∉ O → aevalAeval x ρ f = algebraMap E Ω (ι f) →
      ∃ γ : Ω, IsAlgebraic ℚ⟮ι f⟯ γ ∧ O.valuation (aevalAeval x ρ φ / x - γ) < 1

def AuxNs6413 : Prop := ∀ (K : Type) [Field K] [CharZero K] (F Φ : K[X][X]), F.Monic →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : K, algebraMap K Ω c ∈ O) → x ∉ O → aevalAeval x ρ F = 0 → O.valuation (aevalAeval x ρ Φ / x) = 1) →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = F.natDegree

def AuxNs272 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K), ∃ τ : K →+* PowerSeries K,
  ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial

def AuxNs4375 : Prop := ∀ (K : Type) [Field K] (F Φ : K[X][X]) (x : K) (η : PowerSeries K) (n : ℕ),
  aevalAeval (PowerSeries.C x + PowerSeries.X) η F = 0 →
  (derivative F).evalEval x (PowerSeries.constantCoeff η) ≠ 0 →
  (aevalAeval (PowerSeries.C x + PowerSeries.X) η Φ).order = n →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 →
  ∃ x' y' : K, F.evalEval x' y' = 0 ∧ (x', y') ≠ (x, PowerSeries.constantCoeff η)

def auxDef_860 : Prop := ∀ (f : aux_sym_3199) (φ : Fin f.natDegree → aux_sym_3199), f.Monic → aux_sym_223 f → auxDef_4379 f φ →
  ¬ Function.Injective (ev f)

def AuxNs5307 : Prop := AuxNs6887 → derivationDef_24 → AuxNs3088 → AuxNs6413 → AuxNs272 → AuxNs4375 → auxDef_860

def AuxNs3702 : Prop := ∀ f : aux_sym_3199, {a : ℚ | ¬ auxDef_101 (f - C (C a))}.Finite

def AuxNs46 : Prop := ∀ G : aux_sym_3199, G.Monic → auxDef_101 G → ∃ (w : ℚ[X]) (p q : aux_sym_3199), w ≠ 0 ∧ p * G + q * derivative G = C w

def AuxNs3918 : Prop := ∀ f A : aux_sym_3199, f.Monic → 1 ≤ f.natDegree → auxDef_8450 f A →
  {a : ℚ | ¬ auxDef_163 (f - C (C a)) (A %ₘ (f - C (C a)))}.Finite

def polyLinIndepDef : Prop := ∀ (f : aux_sym_3199) (A : Fin 2 → aux_sym_3199), f.Monic → 1 ≤ f.natDegree → aux_sym_223 f →
  LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) → (∀ i, auxDef_8450 f (A i)) → {a : ℚ | ¬ aux_sym_8606 f a}.Finite

def AuxNs5928 : Prop := AuxNs6887 → AuxNs3702 → AuxNs46 → AuxNs3918 → polyLinIndepDef

def Lift : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : AuxNs1909 K) (O : ValuationSubring K),
  ∃ (P' : AuxNs1909 (AlgebraicClosure K)) (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧
    P'.y = algebraMap K _ P.y ∧ O'.comap (algebraMap K _) = O ∧ ∀ z, P'.D₁ (algebraMap K _ z) = algebraMap K _ (P.D₁ z) ∧
      P'.D₂ (algebraMap K _ z) = algebraMap K _ (P.D₂ z)

def AuxNs6724 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : AuxNs1909 K) (O : ValuationSubring K) (z : K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → O ≠ ⊤ → aux_sym_311 O z → ∃ π : K, π ≠ 0 ∧ O.valuation π < 1 ∧
    (∀ w, O.valuation w < 1 → w / π ∈ O) ∧ ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w

def Frame : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : AuxNs1909 K) (O : ValuationSubring K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → aux_sym_6159 O → ∃ u ∈ O, ∃ v ∈ O, ∃ (P' : AuxNs1909 (AlgebraicClosure K))
    (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧ P'.y = algebraMap K _ P.y ∧
      O'.comap (algebraMap K _) = O ∧ ∀ φ : K, P'.aux_sym_368 O' (algebraMap K _ φ) → ∃ c ∈ O, φ = c * P.aux_sym_211 u v

def AuxNs4619 : Prop := auxDef_4627 → Lift → AuxNs6724 → Frame

def auxDef_11051 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (P : AuxNs1909 M) (O : ValuationSubring M)
  (G A : aux_sym_3199), G.Monic → auxDef_101 G → auxDef_163 G A → (∀ q : ℚ, (q : M) ∈ O) → ¬ aux_sym_311 O P.x → P.aux_sym_368 O (P.aux_sym_262 A / P.aux_sym_262 G)

def AuxNs1490 : Prop := AuxNs46 → auxDef_11051

def polyDef_97 : Prop := ∀ (M : Type) [Field M] [CharZero M] (P : AuxNs1909 M) (O : ValuationSubring M) (G A : aux_sym_3199),
  G.Monic → auxDef_101 G → auxDef_163 G A → O ≠ ⊤ → aux_sym_311 O P.x → 1 ≤ O.valuation (P.aux_sym_262 G) → P.aux_sym_368 O (P.aux_sym_262 A / P.aux_sym_262 G)

def AuxNs4583 : Prop := AuxNs46 → polyDef_97

def polyDef_116 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : AuxNs1909 K) (s : K) (f A₁ A₂ B : aux_sym_3199) (a b : ℚ),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → f.Monic → a ≠ b → s ^ 3 * (P.aux_sym_262 f - b) = P.aux_sym_262 f - a → auxDef_101 (f - C (C a)) →
  auxDef_101 (f - C (C b)) → auxDef_163 (f - C (C a)) A₁ → auxDef_163 (f - C (C a)) A₂ → auxDef_163 (f - C (C b)) B →
  ∀ O, aux_sym_6159 O → P.AuxNs2595 O 3 (P.aux_sym_262 (A₁ * A₂ * B) / ((P.aux_sym_262 f - a) ^ 2 * (P.aux_sym_262 f - b)))

def AuxNs2152 : Prop := AuxNs46 → Frame → auxDef_11051 → polyDef_97 → polyDef_116

def aux_sym_280 : Prop := ∀ (f : aux_sym_3199) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → auxDef_101 (f - C (C a)) →
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (P : AuxNs1909 K) (s : K), ℚ⟮P.x, P.y, s⟯ = ⊤ ∧
    FiniteDimensional ℚ⟮P.x, P.y⟯ K ∧ s ^ 3 * (P.aux_sym_262 f - b) = P.aux_sym_262 f - a ∧ ∀ (F : Type) [Field F] [CharZero F]
      (p : Fin 3 → F), p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a →
        ∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 → MvPolynomial.aeval p R = 0

def AuxNs348 : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] (P : AuxNs1909 K) (x ρ : Ω)
  (U V W : aux_sym_3199), U ≠ 0 → aevalAeval x ρ U = 0 → Transcendental ℚ (aevalAeval x ρ V / aevalAeval x ρ W) →
    AlgebraicIndependent ℚ ![P.aux_sym_262 U / P.aux_sym_262 W, P.aux_sym_262 V / P.aux_sym_262 W]

def auxDef_5626 : Prop := ∀ (f : aux_sym_3199) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → aux_sym_8606 f a → aux_sym_8606 f b →
  ∃ H : aux_sym_3199, H ≠ 0 ∧ auxDef_5136 f a b H

def AuxNs5639 : Prop := numberFieldMvpolyAevalDef_8 → polyDef_116 → aux_sym_280 → AuxNs348 → auxDef_5626

def AuxNs294 : Prop := ∀ (f G : aux_sym_3199) (a b : ℚ), Irreducible G → a ≠ b → (ev f '' {z | ev G z = 0}).Finite ∨
  (ev f '' {z | ev G z = 0})ᶜ.Finite ∨ ∃ R : aux_sym_3199, R.Monic ∧ Irreducible R ∧ 2 ≤ R.natDegree ∧
    {z | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0}.Finite

def AuxNs4027 : Prop := ∀ (R : aux_sym_3199) (c c' : ℚ) (q q' : ℚ[X]), R.Monic → Irreducible R → 2 ≤ R.natDegree → c ≠ 0 →
  c' ≠ 0 → aevalAeval (C c * X ^ 3) q R = 0 → aevalAeval (C c' * X ^ 3) q' R = 0 → ∃ r : ℚ, c = c' * r ^ 3

def AuxNs60 : Prop := ∀ (f H : aux_sym_3199) (a b : ℚ), a ≠ b → H ≠ 0 → auxDef_5136 f a b H → ¬ Function.Bijective (ev f)

def AuxNs3006 : Prop := polyEvalDef_2 → AuxNs294 → AuxNs4027 → AuxNs60

structure AuxNs5867 : Prop where
  aux_sym_4519 : AuxNs972
  aux_sym_6760 : AuxNs989
  aux_sym_6851 : AuxNs218
  aux_sym_8501 : AuxNs4265
  aux_sym_2258 : AuxNs6128
  aux_sym_885 : AuxNs6576
  aux_sym_7010 : AuxNs1902
  aux_sym_7453 : AuxNs6887
  aux_sym_5473 : AuxNs3150
  aux_sym_9963 : AuxNs3088
  aux_sym_9468 : AuxNs6413
  taylor : AuxNs272
  aux_sym_8045 : AuxNs4375
  aux_sym_8573 : AuxNs5307
  aux_sym_8629 : AuxNs3702
  simple : AuxNs46
  aux_sym_9076 : AuxNs3918
  aux_sym_8593 : AuxNs5928
  lift : Lift
  aux_sym_5772 : AuxNs6724
  aux_sym_5633 : AuxNs4619
  aux_sym_4768 : AuxNs1490
  aux_sym_4467 : AuxNs4583
  aux_sym_507 : AuxNs2152
  cover : aux_sym_280
  independent : AuxNs348
  aux_sym_3687 : AuxNs5639
  aux_sym_2013 : AuxNs294
  aux_sym_7750 : AuxNs4027
  aux_sym_10157 : AuxNs3006

theorem AuxNs5867.top (h : AuxNs5867) (L : numberFieldMvpolyAevalDef_8) (I : auxDef_4627) (R : auxDef_65) : NoRatPairingInternal := by
  intro f hf
  obtain ⟨g, hm, hd, hb⟩ := h.aux_sym_4519 f hf
  have hd' : 1 ≤ g.natDegree := by omega
  have hH := h.aux_sym_8501 h.aux_sym_6760 h.aux_sym_6851
  have hc := h.aux_sym_2258 hH g hb.2
  rcases h.aux_sym_885 R g hm hd' hc with ⟨φ, hφ⟩ | ⟨A, hA, hA'⟩
  · exact h.aux_sym_8573 h.aux_sym_7453 (h.aux_sym_5473 h.aux_sym_7010) h.aux_sym_9963 h.aux_sym_9468 h.taylor h.aux_sym_8045
      g φ hm hc hφ hb.1
  · have hfin := h.aux_sym_8593 h.aux_sym_7453 h.aux_sym_8629 h.simple h.aux_sym_9076 g A hm hd' hc hA hA'
    obtain ⟨a, ha⟩ := hfin.exists_notMem
    obtain ⟨b, hb'⟩ := (hfin.insert a).exists_notMem
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq, not_or, not_not] at ha hb'
    obtain ⟨H, h0, h_step_47210⟩ := h.aux_sym_3687 L (h.aux_sym_507 h.simple (h.aux_sym_5633 I h.lift h.aux_sym_5772)
      (h.aux_sym_4768 h.simple) (h.aux_sym_4467 h.simple)) h.cover h.independent g a b hm hd' (Ne.symm hb'.1) ha hb'.2
    exact h.aux_sym_10157 hH h.aux_sym_2013 h.aux_sym_7750 g H a b (Ne.symm hb'.1) h0 h_step_47210 hb

end aux_sym_5167.AuxNs288.AuxNs2543
