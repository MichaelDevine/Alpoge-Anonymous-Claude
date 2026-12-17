module
public import Proofs.MvPolynomial.MvpolyEuclideanDist
public import Proofs.NumberField.NumberFieldMvpolyPoly86
public import Proofs.NumberField.NumberFieldPolyFinrank20

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3904

def AuxNs5338 (Γ : Set ℂ) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = aux_sym_9995 a b c) ∨
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def complexDef_661 (b : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ) : Prop :=
  AuxNs1615 b S p ∨ ∃ Γ, AuxNs5338 Γ ∧ (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧
    AuxNs1615 b (S \ Γ) p

def auxDef_9986 {K : Type} [Field K] (α β γ δ z w : K) : K := α * (z * w) + β * z + γ * w + δ

def polyCoeffEvalDef_8 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℚ[X]), f.Separable → f.natDegree = 6 → (∀ k, AuxNs4904 g (f.coeff k)) →
    ∀ x y : ℚ, f.eval x = y ^ 2 → AuxNs4904 (G g) x

def auxDef_10729 : Prop :=
  ∀ G G', Lift G G' → numberFieldPolyCoeffDef_3 → numberFieldDef_94 → polyDef_137 G → polyCoeffEvalDef_8 G'

def complexDef_505 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), complexNormDef_10 S → 0 ∈ S → 1 ∈ S → ∀ w : Fin 5 → ℂ,
    Function.Injective w → (∀ j, w j ∈ S ∧ (w j).im ≠ 0 ∧ AuxNs654 g (w j) 0 ∧
      AuxNs654 g (w j) 1) → ∀ z ∈ S, z.im = 0 → AuxNs654 (G g) z 0 ∧ AuxNs654 (G g) z 1

def auxDef_7639 : Prop := ∀ G G', Lift G G' → polyCoeffEvalDef_8 G → complexDef_505 G'

def complexDistDef_8 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (u₀ u₁ z o : ℂ), u₀ ≠ u₁ → AuxNs654 g u₀ u₁ → AuxNs654 g z u₀ →
    AuxNs654 g z u₁ → AuxNs654 g o u₀ → AuxNs654 g o u₁ → (∃ t : ℚ, dist z o = t) →
      AuxNs654 (G g) z o

def auxDef_2934 : Prop := ∀ G G', Lift G G' → complexDistDef_8 G'

def complexDef_49 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), complexNormDef_10 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    auxDef_7439 2 g (G g) S (aux_sym_9995 a b c)

def auxDef_2415 : Prop := ∀ G G', Lift G G' → complexDef_505 G → complexDef_49 G'

def complexDistDef_3 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), complexNormDef_10 S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    auxDef_7439 3 g (G g) S (Metric.sphere c r)

def auxDef_3125 : Prop :=
  ∀ G G', Lift G G' → complexDistDef_8 G → complexDef_49 G → complexDistDef_3 G'

def auxDef_2526 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (x : ι → F),
    Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i)

open scoped Classical in
def numberFieldPolyAlgHomDef_4 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F)
    (A B : F[X]), M ≤ g → (∀ i, ht (p i) ≤ g) → AuxNs3725 g A → AuxNs3725 g B →
      (∀ i, aux_sym_9266 A B (p i) (τ (p i)) = 0) → ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ algHomFinsetDef_11 τ p →
          aux_sym_9266 A B z (τ z) ≠ 0 →
          finrankIdealLogDef_9 (algHomFinsetDef_11 τ p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (aux_sym_9266 A B z (τ z))) / 2 +
              ∑ ρ ∈ algHomFinsetDef_11 τ p \ Finset.univ.image p, ht (z - ρ) + G g

def auxDef_4551 : Prop := ∀ G G', Lift G G' → numberFieldFinsetCardDef_2 → numberFieldPolyAlgHomDef_4 G'

def numberFieldPolyDef_20 (G : ℕ → ℕ) : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), n ≤ g → A.natDegree ≤ n →
    B.natDegree ≤ n → AuxNs3725 g A → AuxNs3725 g B → ∀ z w : F,
      ht (aux_sym_9266 A B z w) ≤ ht z + n * ht w + G g

def auxDef_14096 : Prop :=
  ∀ G G', Lift G G' → auxDef_2526 → numberFieldMvpolyFinrankDef_120 → numberFieldPolyDef_20 G'

def numberFieldDef_17 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], AuxNs3331 g F → numberFieldFinsetCardDef_6 F G g

def AuxNs4232 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F)
    (A B : F[X]), AuxNs3331 g F → algHomDef_70 τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → A.natDegree ≤ 10 → B.natDegree ≤ 10 → AuxNs3725 g A →
      AuxNs3725 g B → (∀ i, aux_sym_9266 A B (p i) (τ (p i)) = 0) →
        ∀ z ∈ T, aux_sym_9266 A B z (τ z) ≠ 0 → ht z ≤ G g

def auxDef_6467 : Prop :=
  ∀ G G', Lift G G' → numberFieldDef_17 G → numberFieldPolyAlgHomDef_4 G → numberFieldPolyDef_20 G →
    AuxNs4232 G'

def numberFieldPolyDef_9 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x y : Fin 20 → F), (∀ i, ht (x i) ≤ g) →
    (∀ i, ht (y i) ≤ g) → ∃ A B : F[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ 10 ∧ B.natDegree ≤ 10 ∧
      AuxNs3725 (G g) A ∧ AuxNs3725 (G g) B ∧ ∀ i, aux_sym_9266 A B (x i) (y i) = 0

def auxDef_6346 : Prop := ∀ G G', Lift G G' → numberFieldMatrixCardDef → numberFieldPolyDef_9 G'

def numberFieldDef_194 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), AuxNs3725 g A →
    AuxNs3725 g B → IsCoprime A B → ∀ w : F, A.eval w ≠ 0 →
      (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + G g

def auxDef_6413 : Prop :=
  ∀ G G', Lift G G' → numberFieldMvpolyFinrankDef_120 → numberFieldPolyDef_17 G → numberFieldDef_194 G'

def numberFieldAlgHomDef (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F),
    AuxNs3331 g F → algHomDef_70 τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → (∀ z ∈ T, ht z ≤ G g) ∨ ∃ α β γ δ : F,
        (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) ∧
        (∃ e : Fin 3 ↪ Fin 20, ∀ k, auxDef_9986 α β γ δ (p (e k)) (τ (p (e k))) = 0) ∧
          ∀ z ∈ T, auxDef_9986 α β γ δ z (τ z) ≠ 0 → ht z ≤ G g

def auxDef_10790 : Prop :=
  ∀ G G', Lift G G' → numberFieldPolyCoeffDef_3 → numberFieldPolyDef_9 G → AuxNs4232 G →
    numberFieldDef_194 G → AuxNs6130 G → numberFieldPolyDef_24 G → numberFieldAlgHomDef G'

def numberFieldRingHomAlgHomDef_17 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (w : ℂ), complexNormDef_10 S → 0 ∈ S → 1 ∈ S → w ∈ S →
    w.im ≠ 0 → AuxNs654 g w 0 → AuxNs654 g w 1 →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
        AuxNs3331 (G g) F ∧ (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) ∧ S ⊆ Set.range φ ∧
          ∀ x, AuxNs654 g (φ x) 0 → AuxNs654 g (φ x) 1 → ht x ≤ G g

def auxDef_1444 : Prop := ∀ G G', Lift G G' → numberFieldDef_94 → numberFieldRingHomAlgHomDef_17 G'

def numberFieldRingHomAlgHomDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
    (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) → ∀ (b : ℕ) (x y : F), ht x ≤ b → ht y ≤ b →
      (∃ t : ℚ, dist (φ x) (φ y) = t) → AuxNs654 (3 ^ (2 * b + 1)) (φ x) (φ y)

def auxDef_8202 : Prop := numberFieldDef_94 → numberFieldRingHomAlgHomDef_3

def complexDef_107 : Prop :=
  ∀ α β γ δ u₀ u₁ : ℂ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) → u₀ ≠ u₁ →
    auxDef_9986 α β γ δ u₀ (starRingEnd ℂ u₀) = 0 → auxDef_9986 α β γ δ u₁ (starRingEnd ℂ u₁) = 0 →
      ∃ Γ, AuxNs5338 Γ ∧ ∀ u, auxDef_9986 α β γ δ u (starRingEnd ℂ u) = 0 → u ∈ Γ

def complexDef_175 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), complexNormDef_10 S → AuxNs1289 g S p →
    p 0 = 0 → p 1 = 1 → (p 2).im ≠ 0 → complexDef_661 (G g) S p

def auxDef_9834 : Prop :=
  ∀ G G', Lift G G' → numberFieldRingHomAlgHomDef_3 → complexDef_107 → numberFieldRingHomAlgHomDef_17 G →
    numberFieldAlgHomDef G → complexDef_175 G'

def complexDef_174 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), complexNormDef_10 S → AuxNs1289 g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} → complexDef_661 (G g) S p

def auxDef_8953 : Prop := ∀ G G', Lift G G' → complexDef_175 G → complexDef_174 G'

def complexDef_529 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), complexNormDef_10 S → AuxNs1289 g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, AuxNs5338 Γ ∧ (S \ Γ).encard ≤ 4) ∨ AuxNs1615 (G g) S p

def auxDef_5844 : Prop :=
  ∀ G G', Lift G G' → complexDistDef_8 G → complexDef_49 G → complexDistDef_3 G →
    complexDef_174 G → complexDef_529 G'

def complexDef_591 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), complexNormDef_10 S → AuxNs1289 g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, AuxNs5338 Γ ∧ (S \ Γ).encard ≤ 4 ∧ AuxNs1615 (G g) (S \ Γ) p) ∨
        AuxNs1615 (G g) S p

def auxDef_2176 : Prop :=
  ∀ G G', Lift G G' → complexDistDef_8 G → complexDef_49 G → complexDistDef_3 G →
    complexDef_174 G → complexDef_591 G'

def auxDef_11338 : Prop := ∀ G, complexDef_591 G → AuxNs5214 G

def auxDef_12619 : Prop :=
  ∀ G, (complexDef_49 G → AuxNs2116 G) ∧ (complexDistDef_3 G → AuxNs1776 G)

def auxDef_7752 : Prop :=
  ∀ G, (complexDef_174 G → AuxNs2573 G) ∧
    (complexDef_529 G → AuxNs5266 G)

def auxDef_12195 : Prop := ∀ G G', Lift G G' → AuxNs5266 G → AuxNs3415 G'

def auxDef_2522 : Prop :=
  ∀ G G', Lift G G' → AuxNs3415 G → AuxNs5092 G'

def auxDef_14009 : Prop :=
  ∀ G G', Lift G G' → AuxNs3415 G → AuxNs4697 G'

end AuxNs3019.AuxNs1893
