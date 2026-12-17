import Proofs.NumberField.NumberFieldPlaceMvpoly34

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

def aux_decl_961 (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def numberFieldMvpolyExpDef_6 {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def auxDef_9223 {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def AuxStruct306 {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  auxDef_9223 i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def mvpolyAevalDef_49 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def mvpolyAevalDef_61 {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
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
def AuxNs40.aux_sym_3864 {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ} (N : AuxNs40 s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (mvpolyAevalDef_49 i₁ N.a N.h i)
def AuxNs352 {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r) (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧ Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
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
  shift : ∀ μ ∈ aux_decl_961 r m, ∀ N : ℤ, ∃ P, P ∈ aux_decl_31 s ∧ (aeval Φ (aux_sym_6628 s P)).coeff μ = N * step μ ∧
    (∀ ν ∈ aux_decl_961 r m, rank μ < rank ν → (aeval Φ (aux_sym_6628 s P)).coeff ν = 0) ∧
    AuxNs3545 ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ aux_decl_961 r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def numberFieldMvpolyExpDef_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, AuxNs6423 m (aux_sym_6628 s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), AuxNs6423 2 (aux_sym_6628 s P) (X i - C a * X i₁)) →
  finrankExpDef F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (AuxNs40 s m i₁ i₂ β A)
def mvpolyDef_266 : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, AuxNs6423 2 (h i) 0) → ∃ Φ, mvpolyAevalDef_61 m Φ (mvpolyAevalDef_49 i₁ a h)
def numberFieldMvpolyIdealDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : AuxNs40 s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, numberFieldMvpolyExpDef_6 ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧ constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.aux_sym_3864 '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def numberFieldExpDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : AuxNs40 s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, AuxNs352 m i₁ i₂ N.aux_sym_3864 Γ ∧ numberFieldMvpolyExpDef_6 ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ numberFieldMvpolyExpDef_6 ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → numberFieldMvpolyExpDef_6 ℓ (Γ i) ≤ 8 * Real.exp ℓ
def mvpolyCoeffAevalDef : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r) (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → mvpolyAevalDef_61 m Φ G → AuxNs352 m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m → ¬ auxDef_9223 i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def numberFieldMvpolyExpDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : AuxNs40 s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → mvpolyAevalDef_61 m Φ (mvpolyAevalDef_49 i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, AuxNs6423 m (aux_sym_6628 s P) (C γ * η)) → finrankExpDef F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ aux_decl_961 r m, ∀ M : ℤ, ∃ P, P ∈ aux_decl_31 s ∧
    (aeval Φ (aux_sym_6628 s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ aux_decl_961 r m, ν ≠ μ → ¬ AuxStruct306 i₁ i₂ ν μ → (aeval Φ (aux_sym_6628 s P)).coeff ν = 0) ∧
    mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def sumDef_146 : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r), (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (aux_decl_961 r m) ∧
    ∀ μ ∈ aux_decl_961 r m, ∀ ν ∈ aux_decl_961 r m, AuxStruct306 i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ aux_decl_961 r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (aux_decl_961 r m).card ≤ (r + 1) ^ m ∧
  ((aux_decl_961 r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def numberFieldMvpolyExpDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), aux_decl_163 s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (logDef_110 F) →
  (∀ i, ∃ P, AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), AuxNs6423 2 (aux_sym_6628 s P) (X i - C a * X i₁)) →
  Nonempty (MvpolyExpCoeffStruct s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + aux_decl_193 F))
    (m ^ 5 * logDef_110 F + 40 * m ^ 4 * (r + aux_decl_193 F) * (r + 1) ^ m))
def auxDef_10151 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F) (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (MvpolyExpCoeffStruct s m k' ℓ H E) →
  Nonempty (NumberFieldMatrixDetStruct (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def numberFieldExpLogDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logDef_110 F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * aux_decl_193 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    aux_decl_163 s ℓ (2 * 10 ^ 6 * aux_decl_193 F ^ 2 * (logDef_110 F + Real.log (K + 1)))

def auxDef_4191 : Prop := numberFieldExpDef_6 → numberFieldPlaceFinrankDef_44 → numberFieldExpDef_2 → numberFieldExpLogDef
def auxDef_8070 : Prop := numberFieldExpAevalDef → numberFieldFinrankExpDef_3 → numberFieldMvpolyIdealDef
def auxDef_3285 : Prop := numberFieldExpAevalDef → numberFieldFinrankExpDef_3 → numberFieldMvpolyExpDef_4
def auxDef_1237 : Prop := mvpolyIdealPrimeDef_3 → numberFieldMvpolyIdealDef_6
def auxDef_9205 : Prop := numberFieldMvpolyIdealDef_6 → numberFieldMvpolyDef_20
def auxDef_12745 : Prop := numberFieldExpAevalDef → numberFieldFinrankExpDef_3 → numberFieldMvpolyIdealDef → numberFieldMvpolyExpDef_4 → numberFieldMvpolyDef_20 → numberFieldExpDef_5
def auxDef_11925 : Prop := numberFieldExpAevalDef → numberFieldExpDef_7
def auxDef_3606 : Prop := numberFieldExpAevalDef → numberFieldExpDef_5 → numberFieldExpDef_7 → numberFieldExpDef_3
def auxDef_13252 : Prop := numberFieldMvpolyIdealDef_2 → numberFieldExpDef
def auxDef_11201 : Prop := numberFieldExpDef → mvpolyCoeffAevalDef → numberFieldMvpolyExpDef_2
def auxDef_2039 : Prop := numberFieldMvpolyDef_9 → numberFieldExpDef_3 → numberFieldMvpolyExpDef_5 → mvpolyDef_266 → numberFieldMvpolyExpDef_2 → sumDef_146 →
  numberFieldMvpolyExpDef_3
def auxDef_7347 : Prop := numberFieldExpLogDef → numberFieldFinrankExpDef_3 → numberFieldMvpolyExpDef_4 → numberFieldMvpolyDef_7 → numberFieldMvpolyExpDef_3 →
  auxDef_10151 → numberFieldDef_203

end aux_sym_5167.aux_sym_10058
