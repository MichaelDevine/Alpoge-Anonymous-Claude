module
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly99
public import Proofs.NumberField.NumberFieldMvpolyPoly66

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs2440
open NumberField IsDedekindDomain Module Real aux_sym_4157 IntermediateField
open AuxNs3019.AuxNs6255 AuxNs3019.AuxNs1254

def euclideanDef_11 : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def euclideanDef_7 : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def auxDef_255 : Prop := numberFieldMvpolyFinrankDef_82 auxDef_11253 → numberFieldPolyFinrankDef_16 → auxDef_4572 → euclideanDef_11 ∧ euclideanDef_7

section Defs
variable {K : Type} [Field K] [NumberField K]

def algHomDef_186 (σ : K ≃ₐ[ℚ] K) (S : Set K) : Prop := ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, (z - w) * σ (z - w) = (q : K) ^ 2

def algHomDef_250 (σ : K ≃ₐ[ℚ] K) (S : Set K) (B : ℕ) : Prop := ∀ a b c d : K, (a, b, c, d) ≠ (0, 0, 0, 0) →
  {z ∈ S | a * z * σ z + b * z + c * σ z + d = 0}.encard ≤ B

def aux_sym_243 (a b c z : K) : K := (a - c) * (z - b) / ((a - b) * (z - c))

def aux_sym_127 {N : ℕ} (e e' : Fin N → K) (Q : HeightOneSpectrum (𝓞 K) → Prop) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : AuxNs2605 e v ∧ AuxNs2605 e' v ∧ Q v), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ K

def aux_sym_5624 {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ := finrankDef_6 (auxDef_5872 e x) -
  aux_sym_127 e e' fun v => 1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1

def expDef_48 {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ :=
  aux_sym_127 e e' fun v => ∃ a, v.valuation K (x - e a) = WithZero.exp (-1 : ℤ)
end Defs

def numberFieldFinrankAlgHomDef_24 : Prop := ∀ B, ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → σ ≠ 1 → algHomDef_186 σ S → algHomDef_250 σ S B → S.encard ≤ N

def auxDef_5234 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
  a ≠ b → a ≠ c → b ≠ c → Set.InjOn (aux_sym_243 a b c) {c}ᶜ ∧
    (∀ z, z ≠ c → ht z ≤ ht (aux_sym_243 a b c z) + C * (1 + ht a + ht b + ht c)) ∧
    (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
      aux_sym_243 (aux_sym_243 a b c a') (aux_sym_243 a b c b') (aux_sym_243 a b c c') (aux_sym_243 a b c z) = aux_sym_243 a' b' c' z) ∧
    (a ∈ S → b ∈ S → c ∈ S → algHomDef_186 σ S → algHomDef_186 σ (aux_sym_243 a b c '' (S \ {c}))) ∧
    ∀ B, algHomDef_250 σ S B → algHomDef_250 σ (aux_sym_243 a b c '' (S \ {c})) B

def numberFieldMvpolyFinrankDef_110 : Prop := ∃ C : ℝ, ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∃ C' : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ C * a * (ht z + J) + C'

def numberFieldMvpolyAlgHomDef_7 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (M : ℕ) (e : Fin M → K) (z : K)
  (P : MvPolynomial (Fin 2) ℤ), (∀ i, IsSquare ((z - e i) * σ (z - e i))) →
    (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) → MvPolynomial.aeval ![z, σ z] P ≠ 0 →
      expDef_48 e (σ ∘ e) z ≤ ht (MvPolynomial.aeval ![z, σ z] P) + ht z

def numberFieldLogDef_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (M : ℕ) (e e' : Fin M → K) (x : K), 6 ≤ M →
  auxDef_10889 e → (∀ a, x ≠ e a) → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ht (aux_sym_243 (e a) (e b) (e c) x) ≤ aux_sym_5624 e e' x + 3 * expDef_48 e e' x / M + log 2

def numberFieldFinrankLogDef_110 : Prop := ∀ (M d : ℕ), ∀ η > (0 : ℝ), ∃ (R : ℕ) (C : ℝ), ∀ (K : Type) [Field K] [NumberField K]
  (e e' : Fin M → K) (T : Set K), finrank ℚ K = d → auxDef_10889 e → auxDef_10889 e' → R < T.encard →
    ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      aux_sym_5624 e e' x ≤ η * (ht x + aux_sym_7000 e + aux_sym_7000 e' + log |(discr K : ℝ)|) + C

def aux_decl_852 : Prop := ∀ B, ∃ n N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → algHomDef_186 σ S → algHomDef_250 σ S B → N < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
      {z ∈ aux_sym_243 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def polyPowerSeriesLaurentDef : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K)
  (a b : k), AuxNs6188 G t y → G.evalEval a b = 0 → G.derivative.evalEval a b ≠ 0 →
    ∃ (φ : K →ₐ[k] LaurentSeries k) (s : PowerSeries k), PowerSeries.constantCoeff s = b ∧ φ y = (s : LaurentSeries k) ∧
      φ t = ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)

def auxDef_1181 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (A : Finset k),
  AuxNs699 k K → Transcendental k t → 2 * finrank k⟮t⟯ K < A.card →
    (∀ c ∈ A, ∃ (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) ∧ O.valuation y < 1 ∧
      O.valuation (t - algebraMap k K c) < O.valuation y) → 2 ≤ aux_sym_2928 k K

def polyAlgHomAevalDef_3 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    AuxNs6188 G t y → auxDef_682 G n → auxDef_682 φ n → AuxNs699 k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) → aux_sym_2928 k E ≤ c

def numberFieldPolyFinrankDef_50 : Prop := ∀ n d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F] (G : Polynomial (Polynomial F))
  (T : Set (F × F)), finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → auxDef_682 G n →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0) → (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def euclideanDef : Prop := ∃ B : ℕ, ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S → T ⊆ S → B < T.encard →
  (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def auxDef_14275 : Prop := auxDef_8817 → numberFieldLogDef_2
def auxDef_11809 : Prop := numberFieldMvpolyFinrankDef_82 auxDef_11253 → numberFieldDef_205 → numberFieldFinrankLogDef_110
def auxDef_10538 : Prop := auxDef_5234 → numberFieldMvpolyFinrankDef_110 → numberFieldMvpolyAlgHomDef_7 → numberFieldLogDef_2 → numberFieldFinrankLogDef_110 →
  aux_sym_5167.AuxNs5392.AuxNs287 → aux_sym_5167.AuxNs5392.numberFieldDef_3 → aux_decl_852
def auxDef_10930 : Prop := AuxNs6020 → AuxNs1765 → kaehlerSubmoduleLinIndepDef_2 → auxDef_1181
def auxDef_13340 : Prop := AuxNs1765 → polyAlgHomAevalDef_3
def auxDef_4355 : Prop := polyPowerSeriesLaurentDef → auxDef_1181 → polyAlgHomAevalDef_3 → auxDef_4572 → numberFieldPolyFinrankDef_50
def auxDef_3451 : Prop := auxDef_5234 → aux_decl_852 → numberFieldPolyFinrankDef_50 → numberFieldFinrankAlgHomDef_24
def auxDef_11714 : Prop := numberFieldPolyFinrankDef_16 → euclideanDef
def auxDef_13521 : Prop := complexDef_365 → numberFieldRingHomAlgHomDef_24 → numberFieldFinrankAlgHomDef_24 → euclideanDef → euclideanDef_11
def auxDef_13520 : Prop := euclideanDef_11 → euclideanDef_7

end AuxNs3019.AuxNs2440
