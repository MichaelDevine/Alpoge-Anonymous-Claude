module
public import Proofs.NumberField.NumberFieldMvpolyPoly89

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs3904

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157

def aux_sym_9266 {F : Type} [Field F] (A B : F[X]) (z w : F) : F := z * A.eval w + B.eval w

def auxDef_4558 : Prop := polyDef_44 → auxDef_917 → euclideanDistDef_5

open scoped Classical in
def numberFieldPolyAlgHomDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F) (A B : F[X])
      (v : HeightOneSpectrum (𝓞 F)) (z : F),
    (∀ ρ ∈ algHomFinsetDef_11 τ p, v.valuation F ρ ≤ 1) →
    (∀ ρ ∈ algHomFinsetDef_11 τ p, ∀ ρ' ∈ algHomFinsetDef_11 τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) →
    (∀ k, v.valuation F (A.coeff k) ≤ 1) → (∀ k, v.valuation F (B.coeff k) ≤ 1) →
    (∀ i, aux_sym_9266 A B (p i) (τ (p i)) = 0) →
    (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) →
    z ∉ algHomFinsetDef_11 τ p → aux_sym_9266 A B z (τ z) ≠ 0 →
    (1 < v.valuation F z ∨ ∃ ρ ∈ algHomFinsetDef_11 τ p, v.valuation F (z - ρ) < 1) →
    (1 : ℝ) ≤ (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
      ((∑ i, (aux_sym_9305 v (z - p i) : ℝ)) + aux_sym_9305 v (aux_sym_9266 A B z (τ z))) / 2 +
      ∑ ρ ∈ algHomFinsetDef_11 τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

open scoped Classical in
def numberFieldPolyFinrankDef_20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ (M : ℕ) (p : Fin M → F) (A B : F[X]),
      (∀ i, aux_sym_9266 A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ algHomFinsetDef_11 τ p →
          aux_sym_9266 A B z (τ z) ≠ 0 →
          logSumDef_13 (polyFinsetProdDef_14 p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (aux_sym_9266 A B z (τ z))) / 2 +
              ∑ ρ ∈ algHomFinsetDef_11 τ p \ Finset.univ.image p, ht (z - ρ) + C

def auxDef_12280 : Prop :=
  numberFieldPolyAlgHomDef → numberFieldDef_79 → numberFieldDef_15 → numberFieldDef_153 → numberFieldPolyFinrankDef_12 →
    numberFieldPolyFinrankDef_20

def numberFieldPolyDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]) (n : ℕ), A.natDegree ≤ n →
    B.natDegree ≤ n → ∃ c : ℝ, ∀ z w : F, ht (aux_sym_9266 A B z w) ≤ ht z + n * ht w + c

open scoped Classical in
def numberFieldPolyFinrankDef_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, algHomDef_70 τ T →
      ∀ (M n : ℕ) (p : Fin M → F) (A B : F[X]), Function.Injective p → (∀ i, p i ∈ T) →
        n + 8 ≤ M → A.natDegree ≤ n → B.natDegree ≤ n →
          (∀ i, aux_sym_9266 A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z ∈ T,
            z ∉ algHomFinsetDef_11 τ p → aux_sym_9266 A B z (τ z) ≠ 0 → ht z ≤ C

def auxDef_6877 : Prop :=
  numberFieldFinrankDef_61 → numberFieldPolyFinrankDef_20 → numberFieldPolyDef_6 → numberFieldPolyFinrankDef_12 → numberFieldAlgHomDef_6 →
    numberFieldLogDef_20 → numberFieldDef_232 → numberFieldPolyFinrankDef_7

def polyDef_96 : Prop :=
  ∀ (K : Type) [Field K] (M n : ℕ) (aux_sym_8060 : Fin M → K × K), M < 2 * (n + 1) →
    ∃ A B : K[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ n ∧ B.natDegree ≤ n ∧
      ∀ i, aux_sym_9266 A B (aux_sym_8060 i).1 (aux_sym_8060 i).2 = 0

def numberFieldPolyFinrankDef_51 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, algHomDef_70 τ T → T.Infinite →
      ∃ A B : F[X], A ≠ 0 ∧ IsCoprime A B ∧ {z ∈ T | aux_sym_9266 A B z (τ z) = 0}.Infinite

def auxDef_7123 : Prop :=
  polyDef_96 → numberFieldPolyFinrankDef_7 → numberFieldPolyFinrankDef_51

def polyDef_62 : Prop :=
  ∀ (K : Type) [Field K] (A B : K[X]) (n : ℕ), IsCoprime A B → 1 ≤ n →
    max A.natDegree B.natDegree = n → ∃ u v : K[X], u * A + v * B = 1 ∧
      u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1

def numberFieldPolyEvalDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]), IsCoprime A B → ∃ c : ℝ, ∀ w : F,
    A.eval w ≠ 0 → (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + c

def auxDef_5247 : Prop := polyDef_62 → numberFieldPolyEvalDef_4

def numberFieldPolyAlgHomDef_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (A B : F[X]), A ≠ 0 →
    IsCoprime A B → {z ∈ T | aux_sym_9266 A B z (τ z) = 0}.Infinite →
      A.natDegree ≤ 1 ∧ B.natDegree ≤ 1

def auxDef_13362 : Prop := numberFieldPolyEvalDef_4 → numberFieldAlgHomDef_6 → numberFieldPolyAlgHomDef_7

def complexDistDef_4 : Prop :=
  ∀ (S : Set ℂ) (a b α β γ δ : ℂ), a ≠ 0 → (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) →
    {z ∈ S | α * (a * z + b) * starRingEnd ℂ (a * z + b) + β * (a * z + b) +
      γ * starRingEnd ℂ (a * z + b) + δ = 0}.Infinite →
      (∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧ (S ∩ aux_sym_9995 a' b' c').Infinite) ∨
        ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def complexDistDef_16 : Prop :=
  ∀ S : Set ℂ, complexNormDef_10 S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ aux_sym_9995 a b c).Infinite) ∨
      ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def auxDef_13432 : Prop :=
  AuxNs40 → numberFieldPolyFinrankDef_51 → numberFieldPolyAlgHomDef_7 → complexDistDef_4 →
    complexDistDef_16

def auxDef_10036 : Prop := complexDistDef_16 → euclideanDistDef_4

end AuxNs3019.AuxNs3904
