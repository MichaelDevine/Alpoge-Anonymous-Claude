import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs2726

open Filter Topology

noncomputable section

def absDef_436 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ absDef_436 k x

abbrev CoreArithmeticNs2252 (ι : Type) : Type := (ι → ℝ) → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def W (L : List (CoreArithmeticNs2252 ι)) : Submodule ℝ (CoreArithmeticNs2252 ι) :=
  Submodule.span ℝ ({1} ∪ Set.range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L})

def matrix_eq_lem_36 (j : ι) (f : CoreArithmeticNs2252 ι) : CoreArithmeticNs2252 ι := fun x => fderiv ℝ f x (Pi.single j 1)

def Chain2 (α : ℕ) : List (CoreArithmeticNs2252 ι) → Prop
  | [] => True
  | φ :: L => Chain2 α L ∧ (∀ k : ℕ, ContDiff ℝ k φ) ∧ ∀ j, matrix_eq_lem_36 j φ ∈ W (φ :: L) ^ α

def IsCardLePred88 (S : ℕ) (L : List (CoreArithmeticNs2252 ι)) : Prop := 16 ≤ S ∧ Fintype.card ι + L.length ≤ S ∧ Chain2 S L

def MatrixLinearNs2330 (H : ι → CoreArithmeticNs2252 ι) (p : ι → ℝ) : Prop := ∀ ξ : ι → ℝ, (∀ i, fderiv ℝ (H i) p ξ = 0) → ξ = 0

def MatrixLinearNs62 (g : CoreArithmeticNs2252 ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → ι → MvPolynomial (Fin 2) ℝ, (∀ l l', H l l' ≠ 0) → ∀ᶠ x in 𝓝 p, g x = 0 →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, MvPolynomial.eval ![x l, x l'] (H l l') = 0) → x = p

def IsFinrankLePred52 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (CoreArithmeticNs2252 ι)) (H : ι → CoreArithmeticNs2252 ι) (P : Finset (ι → ℝ)), IsCardLePred88 S L →
    (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ MatrixLinearNs2330 H p) → P.card ≤ absDef_436 3 S

def TensorLiouvilleNs22 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (CoreArithmeticNs2252 ι)) (g : CoreArithmeticNs2252 ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), IsCardLePred88 S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ MatrixLinearNs62 g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ absDef_436 (Λ.card + 12) S * T ^ (1 / (S : ℝ))

end

end MatrixLinearNs2726
