import Proofs.NumberField.NumberFieldMatrixDet54

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def traceDef_2 {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop :=
  ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def auxDef_6774 {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, traceDef_2 b g ∧ house (x - g) ≤ ε
def traceFinrankDef_3 (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop :=
  (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i =
      j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def placeFinrankIdealDef_3 (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ traceDef_2 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤
      finrank ℚ F * D
def aux_sym_6628 {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def AuxNs6423 {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def mvpolyExpCoeffDef_3 {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def AuxNs3545 {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure aux_decl_163 {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  aux_sym_2690 : NumberFieldRingHomComplexStruct s Λ
  aux_sym_7599 : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ logDef_110 F + Real.log (finrankExpLogDef F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧
      traceFinrankDef_3 (fun i => aux_sym_42 s (c i)) G ∧
    ∀ i, AuxNs4017 ℓ (c i) (2 * G)
end Defs

def numberFieldPlaceFinrankDef_44 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ),
    8 * aux_decl_193 F * finrank ℚ F * finrankExpDef F ≤ g →
  ∃ (s : Fin (aux_decl_193 F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (aux_decl_193 F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    traceFinrankDef_3 (fun i => aux_sym_42 s (c i)) ((2 * g) ^ aux_decl_193 F * g) ∧
    ∀ i, AuxNs4017 (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ aux_decl_193 F * g))
def numberFieldFinrankExpDef_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G D ε : ℝ), 1 ≤ G →
  traceFinrankDef_3 b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * logDef_110 F + 5 ≤ D → 0 < ε → ε ≤
      Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, traceDef_2 b g → auxDef_6774 b ((s : F) * g) ε → placeFinrankIdealDef_3 g (Real.exp (7 * D)) ε D
def auxDef_6669 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ),
    2 * logDef_110 F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    placeFinrankIdealDef_3 (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S,
      auxDef_6774 (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def numberFieldExpDef_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 →
    house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * aux_decl_193 F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ finrankExpDef F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - aux_sym_42 t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ aux_decl_193 F * (Real.exp A + 2)
def numberFieldFinrankExpDef_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → traceFinrankDef_3 b G → a ≠ 0 → house (a : F) ≤ Real.exp A →
      logDef_110 F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (aux_decl_193 F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (aux_decl_193 F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i,
        aux_sym_42 t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * aux_decl_193 F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * aux_decl_193 F * A) * (1 + house ((a * x : 𝓞 F) : F))
def matrixSumDef_5 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ,
      M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧
      ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def auxDef_9039 : Prop := numberFieldPlaceFinrankDef_44 → numberFieldFinrankExpDef_6 → auxDef_6669 → numberFieldExpDef_9 →
    numberFieldFinrankExpDef_5 →
  matrixSumDef_5 → numberFieldExpDef_6

def aux_decl_31 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) :
    Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def numberFieldExpAevalDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, AuxNs3545 ℓ k P B → mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', AuxNs3545 (r := r) ℓ k P B → AuxNs3545 ℓ k' P' B' →
      AuxNs3545 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, AuxNs4017 ℓ c B → ∃ P, AuxNs3545 ℓ 1 P B ∧ aeval s P = aux_sym_42 s c
def numberFieldExpDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F)
    (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), NumberFieldRingHomComplexStruct s Λ → (∀ i, s' (e i) = s i + v i) →
      1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) →
      NumberFieldRingHomComplexStruct s' (10 * Λ + 5)
def numberFieldFinrankExpDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
    aux_decl_163 s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, aux_sym_42 s c = x ∧ AuxNs4017 ℓ c
      (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def numberFieldMvpolyIdealDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ),
  aux_decl_163 s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) =
      aux_decl_31 s ∧
    ∀ j, AuxNs3545 ℓ 2 (κ j) (Real.exp (8 * Λ))
def numberFieldMvpolyExpDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ) (δ : 𝓞 F),
  aux_decl_163 s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧
      AuxNs3545 ℓ 4 P (Real.exp (40 * Λ))
def numberFieldMvpolyDef_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F),
  Function.Surjective (aux_sym_42 s) → (∀ i, ∃ P,
      AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, AuxNs6423 m (aux_sym_6628 s P) (C (δ ^ m ^ 3) * η)
def mvpolyIdealPrimeDef_3 : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ),
    M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ,
      Ideal.span (Set.range g) = M
def numberFieldMvpolyIdealDef_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (aux_sym_42 s) → M.IsMaximal →
      aux_decl_31 s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ aux_decl_31 s) ∧ ∃ t ∉ M, ∀ P ∈ aux_decl_31 s,
      t * P ∈ Ideal.span (Set.range f)
def numberFieldMvpolyDef_20 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (aux_sym_42 s) → (∀ i, ∃ P,
      AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, AuxNs6423 a (aux_sym_6628 s P) 0 → P ∈ aux_decl_31 s ^ a
def numberFieldExpDef_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), aux_decl_163 s ℓ Λ →
  1 ≤ B → ∀ P, AuxNs6423 a (aux_sym_6628 s P) 0 → mvpolyExpCoeffDef_3 ℓ (a + 1) (aux_sym_6628 s P) B →
    ∃ P', AuxNs6423 (a + 1) (aux_sym_6628 s P') (aux_sym_6628 s P) ∧
        AuxNs3545 ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def numberFieldExpDef_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), aux_decl_163 s ℓ Λ →
  0 ≤ B → ∀ η, mvpolyExpCoeffDef_3 ℓ m η B → ∃ P, mvpolyExpCoeffDef_3 ℓ m (η - aux_sym_6628 s P) (Real.exp (10 * m * Λ)) ∧
    AuxNs3545 ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + aux_decl_193 F)) * B + Real.exp (3 * m * Λ))
def numberFieldExpDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), aux_decl_163 s ℓ Λ →
  0 ≤ B → ∀ P, mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s P) B → ∃ P', AuxNs6423 m (aux_sym_6628 s P') (aux_sym_6628 s P) ∧
    AuxNs3545 ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + aux_decl_193 F)) * B + Real.exp (200 * m ^ 3 * Λ))
def numberFieldMvpolyDef_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 →
    ∃ θ : 𝓞 F,
  house (θ : F) ≤ finrankExpDef F * house (δ : F) ^ 2 ∧
      ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (aux_sym_42 s) → (∀ i, ∃ P,
        AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), AuxNs6423 2 (aux_sym_6628 s P) (X i - C a * X i₁)

end aux_sym_5167.aux_sym_10058

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

def aux_decl_961 (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  Ideal.span (Set.range X) ^ m
def numberFieldMvpolyExpDef_6 {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def auxDef_9223 {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def AuxStruct306 {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  auxDef_9223 i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def mvpolyAevalDef_49 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def mvpolyAevalDef_61 {R : Type} [CommRing R] {r : ℕ} (m : ℕ)
    (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, AuxNs6423 m (aeval Φ (aeval G η)) η ∧ AuxNs6423 m (aeval G (aeval Φ η)) η

section Data
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
structure AuxNs40 (s : Fin r → 𝓞 F) (m : ℕ) (i₁ i₂ : Fin r) (β A : ℝ) where
  a : Fin r → 𝓞 F
  h : Fin r → MvPolynomial (Fin r) (𝓞 F)
  first : a i₁ = 0 ∧ h i₁ = 0
  aux_sym_3161 : ∀ i, i ≠ i₂ → house ((a i : 𝓞 F) : F) ≤ Real.exp β
  place_exp_fld : ∀ w : InfinitePlace F, Real.exp A ≤ w (a i₂) ∧ w (a i₂) ≤ 3 * Real.exp A
  aux_sym_5991 : ∀ i, AuxNs6423 2 (h i) 0 ∧ (h i).totalDegree < m
  h_le : ∀ i μ, house (((h i).coeff μ : 𝓞 F) : F) ≤ Real.exp β
  rel : ∀ i, i ≠ i₁ → ∃ P, AuxNs6423 m (aux_sym_6628 s P) (mvpolyAevalDef_49 i₁ a h i)
def AuxNs40.aux_sym_3864 {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ}
    (N : AuxNs40 s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (mvpolyAevalDef_49 i₁ N.a N.h i)
def AuxNs352 {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r)
    (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧
      Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
    ∀ i, i ≠ i₁ → Γ i - G i ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ Ideal.span {G i₂} ⊔ low R r m
structure MvpolyExpCoeffStruct (s : Fin r → 𝓞 F) (m k : ℕ) (ℓ H E : ℝ) where
  Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)
  inv : ∃ G, mvpolyAevalDef_61 m Φ G
  rank : (Fin r →₀ ℕ) → ℕ
  rank_inj : Set.InjOn rank (aux_decl_961 r m)
  step : (Fin r →₀ ℕ) → 𝓞 F
  aux_sym_6751 : ∀ μ, step μ ≠ 0 ∧ house ((step μ : 𝓞 F) : F) ≤ Real.exp H
  wt : (Fin r →₀ ℕ) → ℝ
  aux_sym_6537 : ∀ μ ∈ aux_decl_961 r m, |wt μ| ≤ H
  shift : ∀ μ ∈ aux_decl_961 r m, ∀ N : ℤ, ∃ P, P ∈ aux_decl_31 s ∧ (aeval Φ (aux_sym_6628 s P)).coeff μ =
      N * step μ ∧
    (∀ ν ∈ aux_decl_961 r m, rank μ < rank ν → (aeval Φ (aux_sym_6628 s P)).coeff ν = 0) ∧
    AuxNs3545 ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ aux_decl_961 r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def numberFieldMvpolyExpDef_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P,
      AuxNs6423 m (aux_sym_6628 s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), AuxNs6423 2 (aux_sym_6628 s P) (X i - C a * X i₁)) →
  finrankExpDef F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (AuxNs40 s m i₁ i₂ β A)
def mvpolyDef_266 : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, AuxNs6423 2 (h i) 0) → ∃ Φ,
      mvpolyAevalDef_61 m Φ (mvpolyAevalDef_49 i₁ a h)
def numberFieldMvpolyIdealDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : AuxNs40 s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, numberFieldMvpolyExpDef_6 ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧
      constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.aux_sym_3864 '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def numberFieldExpDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ)
    (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : AuxNs40 s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
      ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, AuxNs352 m i₁ i₂ N.aux_sym_3864 Γ ∧ numberFieldMvpolyExpDef_6 ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ numberFieldMvpolyExpDef_6 ℓ (Γ i₂) ≤
      8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → numberFieldMvpolyExpDef_6 ℓ (Γ i) ≤ 8 * Real.exp ℓ
def mvpolyCoeffAevalDef : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r)
    (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → mvpolyAevalDef_61 m Φ G → AuxNs352 m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m →
      ¬ auxDef_9223 i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def numberFieldMvpolyExpDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : AuxNs40 s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤
      ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → mvpolyAevalDef_61 m Φ (mvpolyAevalDef_49 i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, AuxNs6423 m (aux_sym_6628 s P) (C γ * η)) →
      finrankExpDef F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ aux_decl_961 r m, ∀ M : ℤ, ∃ P, P ∈ aux_decl_31 s ∧
    (aeval Φ (aux_sym_6628 s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ aux_decl_961 r m, ν ≠ μ → ¬ AuxStruct306 i₁ i₂ ν μ → (aeval Φ (aux_sym_6628 s P)).coeff ν = 0) ∧
    mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def sumDef_146 : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r),
    (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (aux_decl_961 r m) ∧
    ∀ μ ∈ aux_decl_961 r m, ∀ ν ∈ aux_decl_961 r m, AuxStruct306 i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ aux_decl_961 r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (aux_decl_961 r m).card ≤ (r + 1) ^ m ∧
  ((aux_decl_961 r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def numberFieldMvpolyExpDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), aux_decl_163 s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (logDef_110 F) →
  (∀ i, ∃ P, AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), AuxNs6423 2 (aux_sym_6628 s P) (X i - C a * X i₁)) →
  Nonempty (MvpolyExpCoeffStruct s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + aux_decl_193 F))
    (m ^ 5 * logDef_110 F + 40 * m ^ 4 * (r + aux_decl_193 F) * (r + 1) ^ m))
def auxDef_10151 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F)
    (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (MvpolyExpCoeffStruct s m k' ℓ H E) →
  Nonempty (NumberFieldMatrixDetStruct (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def numberFieldExpLogDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logDef_110 F) →
      ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * aux_decl_193 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    aux_decl_163 s ℓ (2 * 10 ^ 6 * aux_decl_193 F ^ 2 * (logDef_110 F + Real.log (K + 1)))

def auxDef_4191 : Prop := numberFieldExpDef_6 → numberFieldPlaceFinrankDef_44 → numberFieldExpDef_2 →
    numberFieldExpLogDef
def auxDef_8070 : Prop := numberFieldExpAevalDef → numberFieldFinrankExpDef_3 → numberFieldMvpolyIdealDef
def auxDef_3285 : Prop := numberFieldExpAevalDef → numberFieldFinrankExpDef_3 → numberFieldMvpolyExpDef_4
def auxDef_1237 : Prop := mvpolyIdealPrimeDef_3 → numberFieldMvpolyIdealDef_6
def auxDef_9205 : Prop := numberFieldMvpolyIdealDef_6 → numberFieldMvpolyDef_20
def auxDef_12745 : Prop := numberFieldExpAevalDef → numberFieldFinrankExpDef_3 → numberFieldMvpolyIdealDef → numberFieldMvpolyExpDef_4 →
    numberFieldMvpolyDef_20 → numberFieldExpDef_5
def auxDef_11925 : Prop := numberFieldExpAevalDef → numberFieldExpDef_7
def auxDef_3606 : Prop := numberFieldExpAevalDef → numberFieldExpDef_5 → numberFieldExpDef_7 → numberFieldExpDef_3
def auxDef_13252 : Prop := numberFieldMvpolyIdealDef_2 → numberFieldExpDef
def auxDef_11201 : Prop := numberFieldExpDef → mvpolyCoeffAevalDef → numberFieldMvpolyExpDef_2
def auxDef_2039 : Prop := numberFieldMvpolyDef_9 → numberFieldExpDef_3 → numberFieldMvpolyExpDef_5 → mvpolyDef_266 →
    numberFieldMvpolyExpDef_2 → sumDef_146 →
  numberFieldMvpolyExpDef_3
def auxDef_7347 : Prop := numberFieldExpLogDef → numberFieldFinrankExpDef_3 → numberFieldMvpolyExpDef_4 →
    numberFieldMvpolyDef_7 → numberFieldMvpolyExpDef_3 →
  auxDef_10151 → numberFieldDef_203

end aux_sym_5167.aux_sym_10058

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module

def numberFieldExpDef_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  traceDef_2 (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-numberFieldFinrankLogDef_102 F) ≤ house x

def numberFieldIdealExpDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-numberFieldFinrankLogDef_102 F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ traceDef_2 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, traceDef_2 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def auxDef_11605 : Prop := numberFieldExpDef_10 → numberFieldIdealExpDef

def numberFieldFinrankDef_70 : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * finrankExpDef F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def numberFieldFinrankFinsetDef_25 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), traceFinrankDef_3 b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, traceDef_2 b t) ∧
    ∀ g, traceDef_2 b g → ∃ t ∈ T, traceDef_2 (id : 𝓞 F → 𝓞 F) (g - t)

def numberFieldPlaceFinrankDef_93 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def numberFieldFinsetCardDef : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, traceDef_2 b l → ∃ t ∈ T, traceDef_2 (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ auxDef_6774 b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, traceDef_2 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def auxDef_3402 : Prop := numberFieldFinrankDef_70 → numberFieldFinrankFinsetDef_25 → numberFieldPlaceFinrankDef_93 →
  numberFieldFinsetCardDef → numberFieldIdealExpDef → numberFieldFinrankExpDef_6

end aux_sym_5167.aux_sym_10058

end

namespace aux_sym_5167.aux_sym_10058

def matrixSubmoduleLinIndepDef_2 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ),
  ∃ (n : ℕ) (b : Fin n → Fin N → ℤ),
  LinearIndependent ℝ (fun i j => (b i j : ℝ)) ∧ (∀ i, M.mulVec (b i) = 0) ∧
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ Submodule.span ℤ (Set.range b)) ∧
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
    x ∈ Submodule.span ℝ (Set.range fun i j => (b i j : ℝ))

def matrixSumDef_3 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (y : Fin N → ℝ),
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m) →
  ∃ ξ : Fin N → ℤ, ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∑ j, y j * k j = ∑ j, ((ξ j * k j : ℤ) : ℝ)

def matrixSumDef_9 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (z : Fin N → ℝ),
  (∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∑ j, z j * x j = 0) →
  ∃ y : Fin d → ℝ, ∀ j, z j = ∑ i, y i * M i j

def auxDef_3257 : Prop := matrixSubmoduleLinIndepDef_2 → matrixSumDef_3 → matrixSumDef_9 →
  matrixSumDef_5

end aux_sym_5167.aux_sym_10058

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

def numberFieldTraceFinrankDef : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), FinrankExpStruct F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧
    ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧
    (∀ j, house (ω' j) ≤ 2 * finrankExpLogDef F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j

def numberFieldMvpolyAevalDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) →
  (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ →
  AuxNs6423 2 (aux_sym_6628 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))

def mvpolyExpDef : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  AuxNs3545 ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧
  (∀ i : Fin r, AuxNs3545 ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, AuxNs3545 ℓ k P B → AuxNs3545 ℓ k Q B' →
    AuxNs3545 ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), AuxNs3545 ℓ k P B →
    AuxNs3545 ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → AuxNs3545 ℓ k P B → AuxNs3545 ℓ k' P B'

def auxDef_2688 : Prop :=
  numberFieldTraceFinrankDef → numberFieldMvpolyAevalDef → mvpolyExpDef → auxDef_3285

end aux_sym_5167.aux_sym_10058

end
