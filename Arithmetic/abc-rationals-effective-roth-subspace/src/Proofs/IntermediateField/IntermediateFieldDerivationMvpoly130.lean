import Proofs.Galois.GaloisNumberFieldMvpoly13

section

noncomputable section
namespace aux_sym_4781.aux_sym_8528
open MvPolynomial IntermediateField

abbrev mvpolyDef_89 (s : ℕ) := MvPolynomial (Fin s) ℤ

abbrev localizationDef_13 (s : ℕ) := FractionRing (mvpolyDef_89 s)

abbrev auxDef_5737 (s : ℕ) := AlgebraicClosure (localizationDef_13 s)

abbrev auxDef_9537 (s : ℕ) := integralClosure (mvpolyDef_89 s) (auxDef_5737 s)

abbrev intermediateFieldDef_17 (s : ℕ) := IntermediateField (localizationDef_13 s) (auxDef_5737 s)

abbrev ringHomDef {s : ℕ} : mvpolyDef_89 s →+* auxDef_9537 s := algebraMap (mvpolyDef_89 s) (auxDef_9537 s)

def mvpolyAlgHomDef_19 {s : ℕ} (K : intermediateFieldDef_17 s) (i : Fin s) : K :=
  algebraMap (localizationDef_13 s) K (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (MvPolynomial.X i))

def AuxNs211 (X b : ℕ) {s : ℕ} (y : auxDef_9537 s) : Prop :=
  ∀ (χ : auxDef_9537 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (ringHomDef (MvPolynomial.X i))‖ ≤ r) →
    ‖χ y‖ ≤ (X * r) ^ b

def aux_sym_907 (X b : ℕ) {s : ℕ} {K : intermediateFieldDef_17 s} (f : K) : Prop :=
  ∃ y z : auxDef_9537 s, (y : auxDef_5737 s) ∈ K ∧ (z : auxDef_5737 s) ∈ K ∧ AuxNs211 X b y ∧ AuxNs211 X b z ∧
    z ≠ 0 ∧ (f : auxDef_5737 s) * z = y

structure AuxNs2465 {s : ℕ} (K : intermediateFieldDef_17 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (mvpolyAlgHomDef_19 K j) = if i = j then 1 else 0

def AuxNs2465.matrixDetDef_14 {s : ℕ} {K : intermediateFieldDef_17 s} (𝒟 : AuxNs2465 K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

def mvpolyAevalDef_75 : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (aux_sym_270 X a P → a ≤ b → aux_sym_270 X b P) ∧ (aux_sym_270 X b P → aux_sym_270 X b (-P)) ∧
    (aux_sym_270 X a P → aux_sym_270 X b P' → aux_sym_270 X (max a b + 1) (P + P')) ∧
    (aux_sym_270 X a P → aux_sym_270 X b P' → aux_sym_270 X (a + b) (P * P')) ∧
    (∀ i, aux_sym_270 X b P → aux_sym_270 X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), aux_sym_270 X a P → (∀ i, aux_sym_270 X b (Q i)) →
      aux_sym_270 X (a + a * b) (aeval Q P)

def auxDef_4380 : Prop :=
  ∀ (s X a b : ℕ) (y y' : auxDef_9537 s), 2 ≤ X →
    (AuxNs211 X a y → a ≤ b → AuxNs211 X b y) ∧ (AuxNs211 X b y → AuxNs211 X b (-y)) ∧
    (AuxNs211 X a y → AuxNs211 X b y' → AuxNs211 X (max a b + 1) (y + y')) ∧
    (AuxNs211 X a y → AuxNs211 X b y' → AuxNs211 X (a + b) (y * y')) ∧
    (∀ P : mvpolyDef_89 s, aux_sym_270 X b P → AuxNs211 X b (ringHomDef P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → auxDef_9537 s), aux_sym_270 X a P →
      (∀ i, AuxNs211 X b (v i)) → AuxNs211 X (a + a * b) (aeval v P)) ∧
    ∀ (φ : auxDef_5737 s ≃ₐ[localizationDef_13 s] auxDef_5737 s) (hφ : IsIntegral (mvpolyDef_89 s) (φ y)), AuxNs211 X b y →
      AuxNs211 X b (⟨φ y, hφ⟩ : auxDef_9537 s)

def AuxNs6889 : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : auxDef_9537 s →+* ℂ, ∀ i, χ (ringHomDef (MvPolynomial.X i)) = t i

def polyCoeffDef_7 : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (auxDef_9537 s)) (y : auxDef_9537 s), 2 ≤ X → q.Monic →
    (∀ k, AuxNs211 X b (q.coeff k)) → q.IsRoot y → AuxNs211 X (b + 1) y

def polyRingHomComplexDef_2 : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (auxDef_9537 s)) (χ : auxDef_9537 s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → auxDef_9537 s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i

def AuxNs4139 : Prop :=
  ∀ (s : ℕ) (q : Polynomial (auxDef_9537 s)) (χ : auxDef_9537 s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c

def mvpolyCoeffDef_16 : Prop :=
  ∀ (X b s : ℕ) (P : mvpolyDef_89 s), 2 ≤ X → AuxNs211 X b (ringHomDef P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ aux_sym_270 X (b + s * b) P

def AuxNs2462 : Prop := AuxNs6889 → mvpolyCoeffDef_16

def polyTraceFinrankDef : Prop :=
  ∀ (X b N s : ℕ) (K : intermediateFieldDef_17 s) [FiniteDimensional (localizationDef_13 s) K] (y : auxDef_9537 s)
    (hy : (y : auxDef_5737 s) ∈ K),
    2 ≤ X → Module.finrank (localizationDef_13 s) K ≤ N → AuxNs211 X b y →
    AuxNs6277 X ((s + 1) * (N * b + N)) (minpoly (mvpolyDef_89 s) y) ∧
    (minpoly (mvpolyDef_89 s) y).natDegree ≤ N ∧
    (∃ P : mvpolyDef_89 s, algebraMap (mvpolyDef_89 s) (localizationDef_13 s) P = Algebra.trace (localizationDef_13 s) K ⟨y, hy⟩ ∧
      AuxNs211 X (b + N) (ringHomDef P)) ∧
    ∃ (P : mvpolyDef_89 s) (y' : auxDef_9537 s), (y' : auxDef_5737 s) ∈ K ∧ ringHomDef P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      AuxNs211 X (2 * (N * b + N)) (ringHomDef P) ∧ AuxNs211 X (2 * (N * b + N)) y'

def polyAevalDef_3 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : auxDef_9537 s), 2 ≤ X → s ≤ b → AuxNs211 X b Θ → (minpoly (mvpolyDef_89 s) Θ).natDegree ≤ b →
    ∃ ν : mvpolyDef_89 s, ν ≠ 0 ∧ aux_sym_270 X (G b) ν ∧
      (∃ e : Polynomial (mvpolyDef_89 s),
        Polynomial.aeval Θ (minpoly (mvpolyDef_89 s) Θ).derivative * Polynomial.aeval Θ e =
          ringHomDef (ν ^ 2)) ∧
      ∀ y : auxDef_9537 s, (y : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ → AuxNs211 X b y →
        ∃ e : Polynomial (mvpolyDef_89 s), AuxNs6277 X (G b) e ∧ ringHomDef ν * y = Polynomial.aeval Θ e

def auxDef_5310 : Prop :=
  ∀ (s : ℕ) (K : intermediateFieldDef_17 s) [FiniteDimensional (localizationDef_13 s) K], Nonempty (AuxNs2465 K)

def AuxNs159 : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R)
    (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

def AuxNs6562 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : intermediateFieldDef_17 s) [FiniteDimensional (localizationDef_13 s) K] (𝒟 : AuxNs2465 K), 2 ≤ X → s ≤ b →
    Module.finrank (localizationDef_13 s) K ≤ b →
    (∀ f : K, aux_sym_907 X b f → aux_sym_907 X b f⁻¹ ∧ ∀ i, aux_sym_907 X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, aux_sym_907 X b (v a)) → aux_sym_907 X (G b) (𝒟.matrixDetDef_14 v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b →
      (∀ i, aux_sym_907 X b (v i)) → aux_sym_270 X b P → aux_sym_907 X (G b) (aeval v P)

def mvpolyOptionDef_21 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : auxDef_9537 s) (𝒟 : AuxNs2465 (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯)
    (v : Option (Fin s) → (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯) (j : Fin s),
    2 ≤ X → s ≤ b → AuxNs211 X b Θ → (minpoly (mvpolyDef_89 s) Θ).natDegree ≤ b →
    (∀ o, aux_sym_907 X b (v o)) → 𝒟.matrixDetDef_14 (fun i => v (some i)) ≠ 0 →
    𝒟.matrixDetDef_14 (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, aux_sym_270 X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0

def auxDef_10436 : Prop := auxDef_4380 → mvpolyCoeffDef_16 → polyTraceFinrankDef

end aux_sym_4781.aux_sym_8528
