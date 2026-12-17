import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6402

open Filter Topology

noncomputable section

def aux_sym_8248 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ aux_sym_8248 k x

abbrev aux_sym_6047 (ι : Type) : Type := (ι → ℝ) → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def W (L : List (aux_sym_6047 ι)) : Submodule ℝ (aux_sym_6047 ι) :=
  Submodule.span ℝ ({1} ∪ Set.range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L})

def aux_decl_266 (j : ι) (f : aux_sym_6047 ι) : aux_sym_6047 ι := fun x => fderiv ℝ f x (Pi.single j 1)

def AuxNs423 (α : ℕ) : List (aux_sym_6047 ι) → Prop
  | [] => True
  | φ :: L => AuxNs423 α L ∧ (∀ k : ℕ, ContDiff ℝ k φ) ∧ ∀ j, aux_decl_266 j φ ∈ W (φ :: L) ^ α

def cardListDef_2 (S : ℕ) (L : List (aux_sym_6047 ι)) : Prop := 16 ≤ S ∧ Fintype.card ι + L.length ≤ S ∧ AuxNs423 S L

def aux_sym_8954 (H : ι → aux_sym_6047 ι) (p : ι → ℝ) : Prop := ∀ ξ : ι → ℝ, (∀ i, fderiv ℝ (H i) p ξ = 0) → ξ = 0

def AuxNs199 (g : aux_sym_6047 ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → ι → MvPolynomial (Fin 2) ℝ, (∀ l l', H l l' ≠ 0) → ∀ᶠ x in 𝓝 p, g x = 0 →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, MvPolynomial.eval ![x l, x l'] (H l l') = 0) → x = p

def aux_sym_8569 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (aux_sym_6047 ι)) (H : ι → aux_sym_6047 ι) (P : Finset (ι → ℝ)), cardListDef_2 S L →
    (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ aux_sym_8954 H p) → P.card ≤ aux_sym_8248 3 S

def AuxNs539 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (aux_sym_6047 ι)) (g : aux_sym_6047 ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), cardListDef_2 S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ AuxNs199 g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ aux_sym_8248 (Λ.card + 12) S * T ^ (1 / (S : ℝ))

end

end AuxNs6402
