module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly105

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open NumberField Module Polynomial IntermediateField
open AuxNs3019.AuxNs6255 AuxNs3019.AuxNs2440

def powerSeriesEvalDef_2 : Prop :=
  ∀ (k : Type) [Field k] (g : (PowerSeries k)[X]) (b : k),
    PowerSeries.constantCoeff (g.eval (PowerSeries.C b)) = 0 →
      PowerSeries.constantCoeff (g.derivative.eval (PowerSeries.C b)) ≠ 0 →
        ∃ s : PowerSeries k, PowerSeries.constantCoeff s = b ∧ g.eval s = 0

def auxDef_13930 : Prop := powerSeriesEvalDef_2 → polyPowerSeriesLaurentDef

def powerSeriesLaurentAlgHomDef_2 : Prop :=
  ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (φ : K →ₐ[k] LaurentSeries k) (f : K) (r : E)
    (s : PowerSeries k) (q : k), K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E f →
      φ f = (s : LaurentSeries k) → PowerSeries.constantCoeff s = q ^ 2 → q ≠ 0 →
        ∃ ψ : E →ₐ[k] LaurentSeries k, ∀ x : K, ψ (algebraMap K E x) = φ x

def auxDef_12232 : Prop := powerSeriesEvalDef_2 → powerSeriesLaurentAlgHomDef_2

def powerSeriesLaurentAlgHomDef : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (ψ : E →ₐ[k] LaurentSeries k),
    (∀ x : E, IsAlgebraic k x → ∃ c : k, algebraMap k E c = x) ∧
      ∃ O ∈ aux_decl_252 k E, ∀ (x : E) (s : PowerSeries k), ψ x = (s : LaurentSeries k) →
        O.valuation (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1

def AuxNs1403 : Prop :=
  ∀ (k : Type) [Field k] (G : k[X][X]), Irreducible G → 0 < G.natDegree →
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), AuxNs6188 G t y

def polyDef_162 {k : Type} [Field k] (G : k[X][X]) (x : k) : Prop :=
  (G.map (evalRingHom x)).natDegree = G.natDegree ∧ (G.map (evalRingHom x)).Separable

def AuxNs6429 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]) (n : ℕ), Irreducible G → 2 ≤ G.natDegree →
    auxDef_682 G n → (∀ x : k, {y : k | G.evalEval x y = 0}.encard ≤ n) ∧
      (∀ y : k, {x : k | G.evalEval x y = 0}.encard ≤ n) ∧
      {x : k | ¬ polyDef_162 G x}.encard ≤ (3 * n ^ 2 : ℕ)

def polyAlgHomAevalDef_4 : Prop :=
  ∀ (k K E : Type) [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] (G : k[X][X]) (t y : K) (x : k) (h : k[X]), AuxNs6188 G t y →
      Irreducible G → 0 < h.natDegree → h ∣ G.map (evalRingHom x) →
        ∃ O : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ O) ∧ algebraMap K E y ∈ O ∧
          O.valuation (algebraMap K E t - algebraMap k E x) < 1 ∧
          O.valuation (aeval (algebraMap K E y) h) < 1

def auxDef_6565 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K),
    (∀ l, IsIntegral (Algebra.adjoin k {𝓑.t}) (𝓑.ω l)) ∧
      ∃ Δ : k[X], Δ ≠ 0 ∧ Δ.natDegree ≤ 2 * ∑ l, 𝓑.d l ∧ ∀ s : K,
        (∀ l, (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) ∈ Algebra.adjoin k {𝓑.t}) →
          ∃ c : Fin (𝓑.m + 1) → k[X], aeval 𝓑.t Δ * s = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l

def polyTraceAlgHomDef : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (p : k[X]),
    Transcendental k t → FiniteDimensional k⟮t⟯ K →
      (∀ s : K, (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
          (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}) →
        IsIntegral (Algebra.adjoin k {t}) (aeval t p * s)) →
      ∀ (c : k) (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) →
        O.valuation y < 1 → O.valuation (t - algebraMap k K c) < O.valuation y → p.eval c = 0

def auxDef_9558 : Prop :=
  auxDef_5886 → kaehlerSubmoduleLinIndepDef_2 → auxDef_6565 → polyTraceAlgHomDef → auxDef_1181

def kaehlerDef_6 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K), Transcendental k t →
    FiniteDimensional k⟮t⟯ K → Function.Surjective fun s : K => s • KaehlerDifferential.D k K t

def submoduleCardDef_4 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (ι : Type) [Fintype ι]
    (b : ι → K) (N : ℕ), Transcendental k t → Submodule.span k⟮t⟯ (Set.range b) = ⊤ →
      (∀ i, IsIntegral (Algebra.adjoin k {t}) (b i)) →
      (∀ i, IsIntegral (Algebra.adjoin k {t⁻¹}) (b i / t ^ N)) → aux_sym_2928 k K ≤ Fintype.card ι * N

def auxDef_5147 : Prop := AuxNs1765 → kaehlerDef_6 → submoduleCardDef_4

def auxDef_7241 {k K : Type} [Field k] [Field K] [Algebra k K] (φ : k[X][X]) (t y : K) : K :=
  φ.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y

def polySubmoduleAlgHomDef_2 : Prop :=
  ∀ (k K E : Type) [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] (G : k[X][X]) (t y f : K) (r : E) (n : ℕ), AuxNs6188 G t y →
      G.natDegree ≤ n → K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E f →
        Transcendental k (algebraMap K E t) ∧
          Submodule.span k⟮algebraMap K E t⟯ (Set.range fun p : Fin n × Fin 2 =>
            algebraMap K E y ^ (p.1 : ℕ) * r ^ (p.2 : ℕ)) = ⊤

def polyAevalDef_19 : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (G φ : k[X][X]) (t y r : E) (n i j : ℕ),
    t ≠ 0 → G ≠ 0 → auxDef_682 G n → auxDef_682 φ n → auxDef_7241 G t y = 0 → r ^ 2 = auxDef_7241 φ t y →
      i < n → j < 2 →
        IsIntegral (Algebra.adjoin k {t})
            ((aeval t G.leadingCoeff * y) ^ i * (aeval t G.leadingCoeff ^ n * r) ^ j) ∧
          IsIntegral (Algebra.adjoin k {t⁻¹})
            ((aeval t G.leadingCoeff * y) ^ i * (aeval t G.leadingCoeff ^ n * r) ^ j /
              t ^ (2 * n ^ 2))

def polyAlgHomDef_14 : Prop :=
  ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (G φ : k[X][X]) (t y : K) (r : E), AuxNs6188 G t y →
      auxDef_682 G n → auxDef_682 φ n → K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E (auxDef_7241 φ t y) →
        aux_sym_2928 k E ≤ 4 * n ^ 3

def auxDef_5881 : Prop := polySubmoduleAlgHomDef_2 → polyAevalDef_19 → submoduleCardDef_4 → polyAlgHomDef_14

def AuxNs3128 {k : Type} [Field k] {b : ℕ} (G : k[X][X]) (p : Fin b → k × k) : Prop :=
  (∀ i, G.evalEval (p i).1 (p i).2 = 0 ∧ polyDef_162 G (p i).1) ∧
    ∀ i j, i ≠ j → G.evalEval (p i).1 (p j).2 ≠ 0

def algHomDef_54 : Prop :=
  ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (G : k[X][X]) (t y : K) (r : E)
    (p : Fin (4 * n + 1) → k × k), AuxNs6188 G t y → Irreducible G → 2 ≤ G.natDegree →
      G.natDegree ≤ n → AuxNs3128 G p → AuxNs699 k E → K⟮r⟯ = ⊤ →
        r ^ 2 = algebraMap K E
          (∏ i, (t - algebraMap k K (p i).1) * (y - algebraMap k K (p i).2)) → 2 ≤ aux_sym_2928 k E

def auxDef_6165 : Prop := polySubmoduleAlgHomDef_2 → polyAlgHomAevalDef_4 → auxDef_1181 → algHomDef_54

def numberFieldFinrankDef_66 (c d U : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    AuxNs699 F K → 2 ≤ aux_sym_2928 F K → aux_sym_2928 F K ≤ c → (aux_decl_252 F K).encard ≤ U

def numberFieldPolyFinrankDef_36 (n d U : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : F[X][X]) (p : Fin (4 * n + 1) → F × F),
    finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → auxDef_682 G n → AuxNs3128 G p →
      {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U

def auxDef_3110 : Prop :=
  AuxNs1403 → polyPowerSeriesLaurentDef → powerSeriesLaurentAlgHomDef_2 → powerSeriesLaurentAlgHomDef → polySubmoduleAlgHomDef_2 → algHomDef_54 →
    polyAlgHomDef_14 → ∀ n d U : ℕ, numberFieldFinrankDef_66 (4 * (4 * n + 1) ^ 3) d U →
      numberFieldPolyFinrankDef_36 n d U

def numberFieldPolyFinrankDef_24 (n d N : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : F[X][X]) (T : Set (F × F)), finrank ℚ F = d →
    Irreducible G → 2 ≤ G.natDegree → auxDef_682 G n → (∀ p ∈ T, G.evalEval p.1 p.2 = 0) →
      (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def auxDef_11596 (n U : ℕ) : ℕ := 3 * n ^ 3 + (4 * n + 1) * (2 * n ^ 2) + U

def auxDef_4176 : Prop :=
  AuxNs6429 → ∀ n d U : ℕ, numberFieldPolyFinrankDef_36 n d U → numberFieldPolyFinrankDef_24 n d (auxDef_11596 n U)

end AuxNs3019.AuxNs4487
