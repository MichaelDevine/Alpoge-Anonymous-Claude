import Proofs.NumberField.NumberFieldPlaceMvpoly37

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212
open NumberField Module aux_sym_5167.aux_sym_10058
open aux_sym_4157 (ht)
open scoped Pointwise

def auxDef_7762 (N : ℕ) (h e : ℝ) : ℝ := N ^ 2 * (N * h + N) + 2 * e

def AuxNs4603 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (x : E) (k : ℕ),
  ht ((LinearMap.charpoly (Algebra.lmul F E x)).coeff k) ≤ finrank F E * (ht x + 1)

def auxDef_85 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (N : ℕ) (h : ℝ) (y : Finset E), finrank F E ≤ N → y.card ≤ N → 1 ≤ h →
  (∀ x ∈ y, ht x ≤ h) → ∃ D : 𝓞 F, D ≠ 0 ∧
    (∀ φ : F →+* ℂ, ‖φ (D : F)‖ ≤ Real.exp (auxDef_7762 N h (aux_sym_7889 F))) ∧
    ht (algebraMap F E (D : F)) ≤ auxDef_7762 N h (aux_sym_7889 F) ∧
    ∀ x ∈ y, IsIntegral ℤ (algebraMap F E (D : F) * x) ∧
      ∀ τ : E →+* ℂ, ‖τ (algebraMap F E (D : F) * x)‖ ≤ 2 * Real.exp (auxDef_7762 N h (aux_sym_7889 F))

def AuxNs5838 : Prop := AuxNs866 → AuxNs4603 → auxDef_85

def numberFieldPlaceTraceDef : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (w : FinitePlace F) (n m : ℕ) (x ω : E) (e : Fin n → Fin m → E) (f : Fin n → Fin m → F),
  (∀ k j, IsIntegral ℤ (e k j)) → (∀ k j, w (f k j) ≤ 1) → IsIntegral ℤ ω →
  x ^ n + ∑ k, (∑ j, e k j * algebraMap F E (f k j)) * x ^ (k : ℕ) = 0 →
    w (Algebra.trace F E (ω * x)) ≤ 1

def AuxNs4036 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (w : InfinitePlace F) (n : ℕ) (x ω : E) (C : Fin n → E) (M R : ℝ), 0 ≤ M →
  (∀ τ : E →+* ℂ, InfinitePlace.mk (τ.comp (algebraMap F E)) = w →
    (∀ k, ‖τ (C k)‖ ≤ M ^ (n - k : ℕ)) ∧ ‖τ ω‖ ≤ R) →
  x ^ n + ∑ k, C k * x ^ (k : ℕ) = 0 → w (Algebra.trace F E (ω * x)) ≤ finrank F E * (R * (2 * M))

def AuxNs1765 : Prop := ∀ (F E γ : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (A : Subalgebra F E) (Ω : Finset E), (∀ ω ∈ Ω, ω ∈ A) →
  Subalgebra.toSubmodule A ≤ Submodule.span F (Ω : Set E) → ∃ β : E → E, ∀ z : γ → E, (∀ k, z k ∈ A) →
    z = ∑ ω ∈ Ω, β ω • fun k => algebraMap F E (Algebra.trace F E (ω * z k))

def finrankSubmoduleSubalgebraDef : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [DecidableEq E]
  (y : Finset E) (N : ℕ), finrank F E ≤ N →
  Subalgebra.toSubmodule (Algebra.adjoin F (y : Set E)) ≤ Submodule.span F (((insert 1 y) ^ N : Finset E) : Set E)

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212
