import Proofs.NumberField.NumberFieldMatrixDet8

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def traceDef_2 {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop := ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def auxDef_6774 {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, traceDef_2 b g ∧ house (x - g) ≤ ε
def traceFinrankDef_3 (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop := (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def placeFinrankIdealDef_3 (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ traceDef_2 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D
def aux_sym_6628 {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def AuxNs6423 {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop := ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def mvpolyExpCoeffDef_3 {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def AuxNs3545 {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure aux_decl_163 {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  aux_sym_2690 : NumberFieldRingHomComplexStruct s Λ
  aux_sym_7599 : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ logDef_110 F + Real.log (finrankExpLogDef F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧ traceFinrankDef_3 (fun i => aux_sym_42 s (c i)) G ∧
    ∀ i, AuxNs4017 ℓ (c i) (2 * G)
end Defs

def numberFieldPlaceFinrankDef_44 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 8 * aux_decl_193 F * finrank ℚ F * finrankExpDef F ≤ g →
  ∃ (s : Fin (aux_decl_193 F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (aux_decl_193 F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    traceFinrankDef_3 (fun i => aux_sym_42 s (c i)) ((2 * g) ^ aux_decl_193 F * g) ∧
    ∀ i, AuxNs4017 (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ aux_decl_193 F * g))
def numberFieldFinrankExpDef_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G D ε : ℝ), 1 ≤ G →
  traceFinrankDef_3 b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * logDef_110 F + 5 ≤ D → 0 < ε → ε ≤ Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, traceDef_2 b g → auxDef_6774 b ((s : F) * g) ε → placeFinrankIdealDef_3 g (Real.exp (7 * D)) ε D
def auxDef_6669 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ), 2 * logDef_110 F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    placeFinrankIdealDef_3 (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S, auxDef_6774 (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def numberFieldExpDef_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 → house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * aux_decl_193 F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ finrankExpDef F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - aux_sym_42 t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ aux_decl_193 F * (Real.exp A + 2)
def numberFieldFinrankExpDef_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → traceFinrankDef_3 b G → a ≠ 0 → house (a : F) ≤ Real.exp A → logDef_110 F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (aux_decl_193 F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (aux_decl_193 F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i, aux_sym_42 t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * aux_decl_193 F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * aux_decl_193 F * A) * (1 + house ((a * x : 𝓞 F) : F))
def matrixSumDef_5 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧ ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def auxDef_9039 : Prop := numberFieldPlaceFinrankDef_44 → numberFieldFinrankExpDef_6 → auxDef_6669 → numberFieldExpDef_9 → numberFieldFinrankExpDef_5 →
  matrixSumDef_5 → numberFieldExpDef_6

def aux_decl_31 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) : Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def numberFieldExpAevalDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F) (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, AuxNs3545 ℓ k P B → mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', AuxNs3545 (r := r) ℓ k P B → AuxNs3545 ℓ k' P' B' → AuxNs3545 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, AuxNs4017 ℓ c B → ∃ P, AuxNs3545 ℓ 1 P B ∧ aeval s P = aux_sym_42 s c
def numberFieldExpDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), NumberFieldRingHomComplexStruct s Λ → (∀ i, s' (e i) = s i + v i) → 1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) → NumberFieldRingHomComplexStruct s' (10 * Λ + 5)
def numberFieldFinrankExpDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ), aux_decl_163 s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, aux_sym_42 s c = x ∧ AuxNs4017 ℓ c (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def numberFieldMvpolyIdealDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
  aux_decl_163 s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) = aux_decl_31 s ∧
    ∀ j, AuxNs3545 ℓ 2 (κ j) (Real.exp (8 * Λ))
def numberFieldMvpolyExpDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) (δ : 𝓞 F),
  aux_decl_163 s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧ AuxNs3545 ℓ 4 P (Real.exp (40 * Λ))
def numberFieldMvpolyDef_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F),
  Function.Surjective (aux_sym_42 s) → (∀ i, ∃ P, AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, AuxNs6423 m (aux_sym_6628 s P) (C (δ ^ m ^ 3) * η)
def mvpolyIdealPrimeDef_3 : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ), M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M
def numberFieldMvpolyIdealDef_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (aux_sym_42 s) → M.IsMaximal → aux_decl_31 s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ aux_decl_31 s) ∧ ∃ t ∉ M, ∀ P ∈ aux_decl_31 s, t * P ∈ Ideal.span (Set.range f)
def numberFieldMvpolyDef_20 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (aux_sym_42 s) → (∀ i, ∃ P, AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, AuxNs6423 a (aux_sym_6628 s P) 0 → P ∈ aux_decl_31 s ^ a
def numberFieldExpDef_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), aux_decl_163 s ℓ Λ →
  1 ≤ B → ∀ P, AuxNs6423 a (aux_sym_6628 s P) 0 → mvpolyExpCoeffDef_3 ℓ (a + 1) (aux_sym_6628 s P) B →
    ∃ P', AuxNs6423 (a + 1) (aux_sym_6628 s P') (aux_sym_6628 s P) ∧ AuxNs3545 ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def numberFieldExpDef_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), aux_decl_163 s ℓ Λ →
  0 ≤ B → ∀ η, mvpolyExpCoeffDef_3 ℓ m η B → ∃ P, mvpolyExpCoeffDef_3 ℓ m (η - aux_sym_6628 s P) (Real.exp (10 * m * Λ)) ∧
    AuxNs3545 ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + aux_decl_193 F)) * B + Real.exp (3 * m * Λ))
def numberFieldExpDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), aux_decl_163 s ℓ Λ →
  0 ≤ B → ∀ P, mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s P) B → ∃ P', AuxNs6423 m (aux_sym_6628 s P') (aux_sym_6628 s P) ∧
    AuxNs3545 ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + aux_decl_193 F)) * B + Real.exp (200 * m ^ 3 * Λ))
def numberFieldMvpolyDef_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 → ∃ θ : 𝓞 F,
  house (θ : F) ≤ finrankExpDef F * house (δ : F) ^ 2 ∧ ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (aux_sym_42 s) → (∀ i, ∃ P, AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), AuxNs6423 2 (aux_sym_6628 s P) (X i - C a * X i₁)

end aux_sym_5167.aux_sym_10058
