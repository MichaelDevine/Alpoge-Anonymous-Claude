module
public import Proofs.NumberField.NumberFieldMvpolyFinrank49
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs
public import Proofs.WittVector.WittNumberFieldPlace8

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs3002
open Module MvPolynomial Filter Height Real
open aux_sym_5167.V (AuxStruct13)
open aux_sym_5167.V.aux_sym_6479 (AuxNs6563 aux_sym_5179 numberFieldTendstoFilterDef)

abbrev aux_sym_9762 : Type := Option Nat.Primes

def AuxNs5212 (y : aux_sym_9762 → ℝ) (C : ℝ) : Prop := (Function.support y).Finite ∧ ∑ᶠ w, |y w| ≤ C ∧
  ∑ᶠ (q : Nat.Primes) (_ : y (some q) ≠ 0), log (q : ℕ) ≤ C
def auxDef_12036 {r t : ℕ} (y : Fin t → aux_sym_9762 → ℝ) (B : Fin r → Fin t → ℚ) : ℝ := ∑ᶠ w, log (⨆ s : Fin r ↪ Fin t,
  aux_sym_5179 w (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y (s e) w))
def coeffSumDef_5 {t : ℕ} (y : Fin t → aux_sym_9762 → ℝ) (w : aux_sym_9762) (Λ : MvPolynomial (Fin t) ℚ) : ℝ :=
  ⨆ m : Λ.support, aux_sym_5179 w (Λ.coeff m) * exp (∑ b, m.1 b * y b w)
def aux_sym_368 {t : ℕ} (y : Fin t → aux_sym_9762 → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (T : ℕ) (H e : ℝ) : Prop :=
  ∀ T' ≤ T, ∀ Λ : Finset (Fin t) → MvPolynomial (Fin t) ℚ,
    (∀ s, (Λ s).IsHomogeneous T' ∧ (∀ m, logHeight₁ ((Λ s).coeff m) ≤ H) ∧ ∀ u ∈ Ω, eval u (Λ s) = eval u (Λ ∅)) →
    (∃ u ∈ E, eval u (Λ ∅) ≠ 0) → ∀ σ : aux_sym_9762 → Finset (Fin t), -(T' * e) ≤ ∑ᶠ w, log (coeffSumDef_5 y w (Λ (σ w)))
def submoduleLinIndepDef_3 {t : ℕ} (y : Fin t → aux_sym_9762 → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (e : ℝ) : Prop :=
  ∃ (r : ℕ) (B : Fin r → Fin t → ℚ), LinearIndependent ℚ B ∧ E ≤ Submodule.span ℚ (Set.range B) ∧
    (∀ a, B a ∈ Ω) ∧ auxDef_12036 y B ≤ e
def AuxNs85 : Prop := ∀ (t : ℕ) (C : ℝ), ∀ δ > (0 : ℝ), ∃ (T : ℕ) (H J₀ : ℝ), ∀ J ≥ J₀, ∀ ε ≥ (0 : ℝ),
  ∀ (y : Fin t → aux_sym_9762 → ℝ) (E : Submodule ℚ (Fin t → ℚ)) (G : Set (Fin t → ℚ)),
    (∀ b, AuxNs5212 (y b) (C * J) ∧ ∑ᶠ w, y b w ≤ ε * J) → (∀ u ∈ G, ∀ b, logHeight₁ (u b) ≤ C * J) →
    E ≤ Submodule.span ℚ G → aux_sym_368 y E (Submodule.span ℚ G) T (H * J) (ε * J) →
      submoduleLinIndepDef_3 y E (Submodule.span ℚ G) ((δ + 3 * t ^ 2 * ε) * J)

structure AuxStruct286 : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : AuxNs6563 U J fun _ => ℚ

def AuxStruct286.auxDef_76 (𝒮 : AuxStruct286) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ)) (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def AuxStruct286.aux_decl_382 (𝒮 : AuxStruct286) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ) (w : aux_sym_9762) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (aux_sym_5179 w (𝒮.𝔸.val i (g a)))

def convexMvpolyPrimeDef : Prop := ∀ (𝒮 : AuxStruct286) (γ φ : Type) [Fintype γ] [Fintype φ] (g : γ → 𝒮.𝔸.L)
  (V : φ → Finset (γ → ℚ)) (C : ℕ), (∀ a, g a ≠ 0) →
  (∀ p : ℕ, p.Prime → C < p → ∃ (m : ℕ) (A : Fin m → MvPolynomial γ ℤ) (R : Fin m → φ → MvPolynomial γ ℤ),
    (∀ j, (A j).totalDegree ≤ C * p) ∧
    (∀ j c, ∀ ν ∈ (R j c).support, ∃ η ∈ convexHull ℚ (V c : Set (γ → ℚ)), ∀ a, |(ν a : ℚ) - p * η a| ≤ C) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [CharP S p] (z : AuxStruct13 𝒮.𝔸.L S), (∀ a, g a ∈ z.A ∧ (g a)⁻¹ ∈ z.A) →
      ∀ c, (∀ j c', aeval (fun a => z.val (g a)) (R j c - R j c') = 0) ∧
        aeval (fun a => z.val (g a)) (∑ j, A j * R j c) = 1) →
  ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ σ : aux_sym_9762 → φ,
    -(ε * 𝒮.J i) ≤ ∑ᶠ w, 𝒮.aux_decl_382 g (V (σ w)) i w

structure System extends AuxStruct286 where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  aux_sym_940 : ∀ j x, toAuxStruct286.auxDef_76 (P (j + 1)) x → toAuxStruct286.auxDef_76 (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toAuxStruct286.auxDef_76 (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  aux_sym_2770 : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  aux_sym_9916 : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
abbrev auxDef_270 : Type := Fin (𝒯.M + 1) → 𝒯.𝔸.L
abbrev Poly : Type := MvPolynomial (Fin (𝒯.M + 1)) 𝒯.𝔸.L
def AuxNs4317 (S : Set 𝒯.𝔸.L) (x : 𝒯.auxDef_270) : Prop := (∀ j, 𝒯.toAuxStruct286.auxDef_76 (𝒯.P j) x) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in 𝒯.U, ∑ᶠ q : Nat.Primes, |log (⨆ a, aux_sym_5179 (some q) (𝒯.𝔸.val i (x a)))| ≤ ε * 𝒯.J i) ∧
  ∀ g : 𝒯.Poly, (∀ m, g.coeff m ∈ Subfield.closure S) → eval x g = 0 → g ∈ 𝒯.I
def auxDef_4105 (S : Set 𝒯.𝔸.L) (x : ℕ → 𝒯.auxDef_270) : Prop := ∀ b, 𝒯.AuxNs4317 (S ∪ {y | ∃ b' < b, ∃ a, y = x b' a}) (x b)
def aux_decl_39 (x : ℕ → 𝒯.auxDef_270) (s : Fin (𝒯.M + 1) → ℕ) : 𝒯.𝔸.L := (Matrix.of fun a e => x (s a) e).det
def aux_sym_77 (i : ℕ) (Δ : 𝒯.Poly) (k : ℕ) (x : ℕ → 𝒯.auxDef_270) (t : ℕ) : Submodule ℚ (Fin t → ℚ) := Submodule.span ℚ
  {u | ∃ m : Fin (𝒯.M + 1) →₀ ℕ, m.degree = k ∧ u = fun b : Fin t => 𝒯.𝔸.val i (eval (x b) (Δ * monomial m 1))}
def AuxNs166 (Q : ∀ t : ℕ, (ℕ → Fin t → aux_sym_9762 → ℝ) → (ℕ → Submodule ℚ (Fin t → ℚ)) →
    (ℕ → Submodule ℚ (Fin t → ℚ)) → ℝ → Prop) : Prop :=
  ∃ (Δ : 𝒯.Poly) (c : ℕ) (S : Set 𝒯.𝔸.L), Δ.IsHomogeneous c ∧ Δ ∉ 𝒯.I ∧ S.Countable ∧ ∀ x, 𝒯.auxDef_4105 S x →
    ∃ C : ℕ → ℝ, ∀ ε > (0 : ℝ), ∃ v g : ℕ → ℕ → aux_sym_9762 → ℝ,
      (∀ b, ∀ᶠ i in 𝒯.U, AuxNs5212 (v i b) (C b * 𝒯.J i) ∧ AuxNs5212 (g i b) (C b * 𝒯.J i) ∧
        ∑ᶠ w, v i b w ≤ ε * 𝒯.J i ∧ ∑ᶠ w, g i b w ≤ ε * 𝒯.J i) ∧
      ∀ t k : ℕ, Q t (fun i b w => v i b w + k * g i b w) (fun i => 𝒯.aux_sym_77 i Δ k x t)
        (fun i => 𝒯.aux_sym_77 i 1 (k + c) x t) ((k + 1) * ε)
end System

def auxDef_95 : Prop := ∀ (𝒯 : System) (S : Set 𝒯.𝔸.L), S.Countable →
  (∀ P' : ℕ → Set (Fin (𝒯.M + 1) → ℚ), (∀ i, ∀ y ∈ P' i, ∀ c : ℚ, c ≠ 0 → c • y ∈ P' i) →
    (∀ j g, (∀ x, 𝒯.toAuxStruct286.auxDef_76 (fun i => 𝒯.P j i ∩ P' i) x → eval x g = 0) → g ∈ 𝒯.I) →
      ∃ x, 𝒯.AuxNs4317 S x ∧ 𝒯.toAuxStruct286.auxDef_76 P' x) ∧
  ∀ x, 𝒯.AuxNs4317 (S ∪ {y | ∃ l m, y = (𝒯.f l).coeff m}) x → ∃ c : 𝒯.𝔸.L, 𝒯.AuxNs4317 S (c • lift 𝒯.f x)
def AuxNs28 : Prop := ∀ 𝒯 : System, 𝒯.AuxNs166 fun _ y E Ω e => ∀ (T : ℕ) (H : ℝ), ∀ᶠ i in 𝒯.U,
  aux_sym_368 (y i) (E i) (Ω i) T (H * 𝒯.J i) (e * 𝒯.J i)
def AuxNs458 : Prop := ∀ 𝒯 : System, 𝒯.AuxNs166 fun t y E Ω e => ∀ᶠ i in 𝒯.U,
  submoduleLinIndepDef_3 (y i) (E i) (Ω i) ((1 + 3 * t ^ 2) * e * 𝒯.J i)
def AuxNs324 : Prop := ∀ 𝒯 : System, ∃ S : Set 𝒯.𝔸.L, S.Countable ∧ ∀ x, 𝒯.auxDef_4105 S x →
  ∀ s₁ s₂ s₃ s₄ : Fin (𝒯.M + 1) → ℕ,
    Finset.univ.val.map s₁ + Finset.univ.val.map s₂ = Finset.univ.val.map s₃ + Finset.univ.val.map s₄ →
      𝒯.𝔸.AuxNs296 (𝒯.aux_decl_39 x s₁ * 𝒯.aux_decl_39 x s₂ / (𝒯.aux_decl_39 x s₃ * 𝒯.aux_decl_39 x s₄))

def auxDef_6065 : Prop := (aux_sym_5167.V.auxDef_239 fun _ => True) → convexMvpolyPrimeDef
def auxDef_8345 : Prop := AuxNs85 → AuxNs28 → AuxNs458
def auxDef_403 : Prop := AuxNs458 → AuxNs324
def AuxNs5061 : Prop := numberFieldTendstoFilterDef → auxDef_95 → AuxNs324 → numberFieldMvpolyFinrankDef_97 1

end aux_sym_5167.AuxNs3002
