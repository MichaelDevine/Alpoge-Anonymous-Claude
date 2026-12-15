module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphEqPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

def IsSumEqPred36 (T : (∀ v, X v) → ℚ) (A : Type) (z : ∀ p : V × A, X p.1) : ℚ :=
  open Classical in ∑ x : ∀ v, X v, if ∀ p, z p = x p.1 then T x else 0

def CombinatoricsGraphChainNs (G : Flat) (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlaneR2) (c : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlaneR2),
    G.val (core_arithmetic_eq_lem_4396 T y) + c * PolynomialRingsNs1990 k ≤ G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => y p.1 + k p.2)

def MatrixLinearReductionNs (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlaneR2) (f₀ c : ℝ) : Prop :=
  ∀ G : Flat, f₀ ≤ G.val (core_arithmetic_eq_lem_4396 T y) → CombinatoricsGraphChainNs G T y c

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]

def absDef_522 (ξ : E → ℝ) (L : ℝ) : Bool ⊕ E → EuclideanPlaneR2
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[ξ e, 0]

open Classical in
def IsLogAbsExistsPred10 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : ℝ := Real.log #{a : X v | ∃ x, T x ≠ 0 ∧ x v = a}

def IsIntegralLePred8 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) : ℝ :=
  (∫ s in Set.Ioi (0 : ℝ), ⨆ e, if s ≤ ξ e then IsLogAbsExistsPred10 T (.inr e) else 0) / 2

structure CombinatoricsGraphChainNs2 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (Y : ℝ) (Γ : Type) [Group Γ]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) : Prop where
  ne : T ≠ 0
  artin_galois_le_lem_2418 : 0 ≤ Y
  range : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y
  core_arithmetic_prop_lem_212 : ∀ x x', T x ≠ 0 → T x' ≠ 0 → x (.inl false) = x' (.inl false) → ∀ e, x (.inr e) = x' (.inr e)
  chain : ∀ x x', T x ≠ 0 → T x' ≠ 0 → ∀ e e', ξ e ≤ ξ e' → x (.inr e) = x' (.inr e) → x (.inr e') = x' (.inr e')
  inv : ∀ g x, T (fun v => ρ v g (x v)) = T x
  trans : ∀ (s : Bool) x x', T x ≠ 0 → T x' ≠ 0 → ∃ g, ρ (.inl s) g (x (.inl s)) = x' (.inl s)

end chain

end PlacedTensorLiouville.LiouvilleMeasureExtraction
