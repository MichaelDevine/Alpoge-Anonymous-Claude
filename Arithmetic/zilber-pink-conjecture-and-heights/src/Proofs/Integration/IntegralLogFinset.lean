module

public import Proofs.Topology.FilterLogFinsetEq5

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

def auxDef_8697 (T : (∀ v, X v) → ℚ) (A : Type) (z : ∀ p : V × A, X p.1) : ℚ :=
  open Classical in ∑ x : ∀ v, X v, if ∀ p, z p = x p.1 then T x else 0

def AuxNs3422 (G : Flat) (T : (∀ v, X v) → ℚ) (y : V → AuxNs119) (c : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → AuxNs119),
    G.val (aux_sym_2072 T y) + c * aux_sym_9435 k ≤ G.val (aux_sym_2072 (auxDef_8697 T A) fun p => y p.1 + k p.2)

def AuxNs5263 (T : (∀ v, X v) → ℚ) (y : V → AuxNs119) (f₀ c : ℝ) : Prop :=
  ∀ G : Flat, f₀ ≤ G.val (aux_sym_2072 T y) → AuxNs3422 G T y c

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]

def aux_sym_9918 (ξ : E → ℝ) (L : ℝ) : Bool ⊕ E → AuxNs119
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[ξ e, 0]

open Classical in
def logDef_80 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : ℝ := Real.log #{a : X v | ∃ x, T x ≠ 0 ∧ x v = a}

def integralISupDef (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) : ℝ :=
  (∫ s in Set.Ioi (0 : ℝ), ⨆ e, if s ≤ ξ e then logDef_80 T (.inr e) else 0) / 2

structure AuxNs3525 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (Y : ℝ) (Γ : Type) [Group Γ]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) : Prop where
  ne : T ≠ 0
  aux_sym_7105 : 0 ≤ Y
  range : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y
  aux_sym_724 : ∀ x x', T x ≠ 0 → T x' ≠ 0 → x (.inl false) = x' (.inl false) → ∀ e, x (.inr e) = x' (.inr e)
  chain : ∀ x x', T x ≠ 0 → T x' ≠ 0 → ∀ e e', ξ e ≤ ξ e' → x (.inr e) = x' (.inr e) → x (.inr e') = x' (.inr e')
  inv : ∀ g x, T (fun v => ρ v g (x v)) = T x
  trans : ∀ (s : Bool) x x', T x ≠ 0 → T x' ≠ 0 → ∃ g, ρ (.inl s) g (x (.inl s)) = x' (.inl s)

end chain

end aux_sym_4249.AuxNs65
