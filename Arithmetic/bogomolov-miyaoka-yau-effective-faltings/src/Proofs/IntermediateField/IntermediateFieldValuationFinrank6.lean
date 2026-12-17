import Proofs.IntermediateField.IntermediateFieldValuationRingHom2
import Proofs.Galois.GaloisIntermediateFieldValuation7

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module
open scoped NNReal

def aux_decl_224 {ι M : Type} [Field M] (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) : ℝ :=
  Real.log (size (fun i => v (a i)) s)

section
variable (F : Type) {M : Type} [Field F] [Field M] [Algebra F M]

def AuxNs1014 (v : Valuation M ℝ≥0) : Prop := ∀ c, c ≠ 0 → v (algebraMap F M c) = 1

def aux_sym_10526 (φ : Valuation M ℝ≥0 → ℝ) : Set M := {f | ∀ v, AuxNs1014 F v → (v f : ℝ) ≤ Real.exp (φ v)}

def aux_sym_7037 : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ f, f ≠ 0 ∧ f ∈ aux_sym_10526 F φ}

def AuxNs346 (S : Set M) (d : ℕ) : Prop := ∃ f : Fin d → M, (∀ i, f i ∈ S) ∧ LinearIndependent F f

def AuxNs6677 (S : Set M) (d : ℕ) : Prop := ∀ e, AuxNs346 F S e → e ≤ d

def AuxNs6264 (A : Finset M) : Prop := Algebra.IsAlgebraic (adjoin F (A : Set M)) M

def Cone : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ A, AuxNs6264 F A ∧ aux_decl_224 id A = φ}

structure AuxStruct297 {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  fin : FiniteDimensional (adjoin F (Set.range x)) M

structure AuxStruct27 {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  top : adjoin F (Set.range x) = ⊤

def ringHomAlgHomFinsetDef_3 (η : Finset M → ℝ) : Prop := ∃ (L Ω : Type) (_ : Field L) (_ : Field Ω) (_ : Algebra L Ω) (t : Ω)
  (i : M →+* Ω), AuxNs311 L t ∧ (∀ c, ∃ l, i (algebraMap F M c) = algebraMap L Ω l) ∧ η = ht L t i

def aux_sym_377 {σ : Type} (x : σ → M) : ℕ := finrank (adjoin F (Set.range x)) M

def auxDef_13230 (m : ℕ) (X : Finset M) : Prop := ∀ φ d, AuxNs346 F (aux_sym_10526 F φ) d → ∀ p₀ : ℕ, ∃ p ≥ p₀,
  AuxNs346 F (aux_sym_10526 F (p • (φ + aux_decl_224 id X))) (d * p ^ m)

structure aux_decl_817 {r : ℕ} (I : (Fin (r + 1) → Finset M) → ℕ) : Prop where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, AuxNs6264 F (A j)) → 0 < I A
  aux_sym_5632 : ∀ A : Fin r → Finset M, (∀ j, AuxNs6264 F (A j)) → ∃ (η : Finset M → ℝ) (γ : ℝ), ringHomAlgHomFinsetDef_3 F η ∧ 0 < γ ∧
    ∀ B, AuxNs6264 F B → (I (Fin.cons B A) : ℝ) = γ * η B
  upper : ∀ A, AuxNs6264 F A → ∀ n : ℕ, AuxNs6677 F (aux_sym_10526 F (n • aux_decl_224 id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))
  cut : ∀ A B, AuxNs6264 F A → AuxNs6264 F B → ∀ (n : ℕ) φ d, φ ≤ n • aux_decl_224 id A → AuxNs6677 F (aux_sym_10526 F (φ - aux_decl_224 id B)) d →
    AuxNs6677 F (aux_sym_10526 F φ) (d + I (Fin.cons B fun _ => A) * (n + r).choose r)
  low : ∀ A, AuxNs6264 F A → ∃ c : ℕ, ∀ n : ℕ,
    AuxNs346 F (aux_sym_10526 F ((n + c) • aux_decl_224 id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))

end

def aux_sym_283 {ι M E : Type} [Field M] [Field E] [Algebra M E] {m : ℕ} (W : Fin m × ι → E) (a : ι → M)
    (A : Fin m → Finset ι) : Fin m × ι ⊕ Fin m → E :=
  Sum.elim W fun j => ∑ i ∈ A j, W (j, i) * algebraMap M E (a i)

def auxDef_5000 (p : ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E]
    [IsScalarTower F M E], Prop) : Prop :=
  ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E],
    p F M E

section
variable {G : Type} [AddCommGroup G] (C aux_sym_4167 : Set G)

structure AuxStruct5 : Prop where
  aux_sym_10502 : ∀ A ∈ C, ∀ B ∈ C, A + B ∈ C
  sub : C ⊆ aux_sym_4167
  zero : 0 ∈ aux_sym_4167
  aux_sym_898 : ∀ A ∈ aux_sym_4167, ∀ B ∈ aux_sym_4167, A + B ∈ aux_sym_4167

structure Inter {r : ℕ} (I : (Fin (r + 1) → G) → ℝ) : Prop extends AuxStruct5 C aux_sym_4167 where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, A j ∈ C) → 0 < I A
  add : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C,
    I (Fin.cons (B + B') A) = I (Fin.cons B A) + I (Fin.cons B' A)
  mono : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C, B' - B ∈ aux_sym_4167 → I (Fin.cons B A) ≤ I (Fin.cons B' A)

structure ProdStruct {m : ℕ} (I : (Fin m → G) → ℝ) : Prop where
  add : ∀ A, (∀ j, A j ∈ C) → ∀ j, ∀ B ∈ C, ∀ B' ∈ C,
    I (Function.update A j (B + B')) = I (Function.update A j B) + I (Function.update A j B')
  mono : ∀ A A', (∀ j, A j ∈ C) → (∀ j, A' j ∈ C) → (∀ j, A' j - A j ∈ aux_sym_4167) → I A ≤ I A'
  hom : ∀ A, (∀ j, A j ∈ C) → ∀ a : Fin m → ℕ, (∀ j, 0 < a j) → I (fun j => a j • A j) = (∏ j, (a j : ℝ)) * I A

structure Pair (r : ℕ) (l : G → G → ℝ) : Prop extends AuxStruct5 C aux_sym_4167 where
  pos : ∀ A ∈ C, ∀ B ∈ C, 0 < l A B
  add : ∀ A ∈ C, ∀ B ∈ C, ∀ B' ∈ C, l A (B + B') = l A B + l A B'
  mono : ∀ A ∈ C, ∀ A' ∈ C, ∀ B ∈ C, ∀ B' ∈ C, A' - A ∈ aux_sym_4167 → B' - B ∈ aux_sym_4167 → l A B ≤ l A' B'
  hom : ∀ A ∈ C, ∀ B ∈ C, ∀ a b : ℕ, 0 < a → 0 < b → l (a • A) (b • B) = a ^ r * b * l A B
  lower : ∀ A ∈ C, ∀ B ∈ C, l A A + (r + 1) * l A B ≤ l (A + B) (A + B)
  upper : ∀ A ∈ C, ∀ B ∈ C, ∀ Q ∈ C, ∀ N ∈ C, ∀ a : ℕ, a • Q - A ∈ aux_sym_4167 → Q - B ∈ aux_sym_4167 →
    (a + 1) * (l (A + B) N - l A N) ≤ r * (a + 1) ^ r * l Q N

structure AuxNs1686 (r : ℕ) (l : G → G → ℝ) (X : G) : Prop extends Pair C aux_sym_4167 r l where
  mem : X ∈ C
  dom : ∀ A ∈ C, ∀ B ∈ C, ∃ c : ℕ, c • A - B ∈ aux_sym_4167
  aux_sym_10069 : ∀ A ∈ C, ∀ B ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ < l A A - (r + 1) * l A B → ∀ n₀ : ℕ, ∃ n ≥ n₀, n • (A - B) ∈ aux_sym_4167 ∧
    ∃ A' ∈ C, n • (A - B) + X - A' ∈ aux_sym_4167 ∧ θ * n ^ (r + 1) ≤ l A' A'

end

end aux_sym_5167.AuxNs727.AuxNs266
