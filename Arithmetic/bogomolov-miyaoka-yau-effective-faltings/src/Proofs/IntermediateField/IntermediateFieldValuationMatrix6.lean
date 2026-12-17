import Mathlib

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField Module
open scoped NNReal

def aux_sym_6360 (x : ℝ≥0) : ℝ := -Real.log x

section Local
variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def AuxNs3290 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ a : Fin r → Ω, ν (∑ i, a i • e i) = Finset.univ.sup fun i => b (a i)

def AuxNs420 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (W : Submodule Ω V) : Prop :=
  ∃ (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ AuxNs3290 b ν e

variable (Ω) in
def aux_sym_10069 (ν : V → ℝ≥0) (e : Fin r → V) : ℝ≥0 := ⨅ g : Matrix.SpecialLinearGroup (Fin r) Ω, ∏ i, ν (∑ j, g.1 i j • e j)

open Classical in
def aux_sym_363 (W : Submodule Ω V) : Fin (finrank Ω W) → V :=
  if _h : Module.Finite Ω W then fun i => (finBasis Ω W i).1 else 0

def drop (ν ν' : V → ℝ≥0) (W : Submodule Ω V) : ℝ := aux_sym_6360 (aux_sym_10069 Ω ν (aux_sym_363 W)) - aux_sym_6360 (aux_sym_10069 Ω ν' (aux_sym_363 W))

def aux_decl_310 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) (y : V') : ℝ≥0 := sInf {s | ∃ v ∈ W, f v = y ∧ ν v = s}

def aux_sym_156 (b : Valuation Ω ℝ≥0) (A : Set V) (v : V) : ℝ≥0 :=
  sInf {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V), (∀ i, q i ∈ A) ∧ (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}

end Local

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure AuxNs311 : Prop where
  char : CharZero L
  fld_2584 : IsAlgClosed L
  closed : IsAlgClosed Ω
  trans : Transcendental L t
  alg : Algebra.IsAlgebraic L⟮t⟯ Ω

def aux_sym_3292 : Type := {b : Valuation Ω ℝ≥0 // (∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1) ∧
  (aux_sym_6360 (b t) = -1 ∨ ∃ c : L, aux_sym_6360 (b (t - algebraMap L Ω c)) = 1)}

def AuxNs345 : Type := {N : IntermediateField L⟮t⟯ Ω // FiniteDimensional L⟮t⟯ N}

variable {L t}

def aux_sym_3292.AuxNs3684 (b : aux_sym_3292 L t) (γ : Ω → Ω) (b' : aux_sym_3292 L t) : Prop := ∀ a, b'.1 a = b.1 (γ a)

def aux_sym_3292.aux_sym_7859 (N : AuxNs345 L t) (b b' : aux_sym_3292 L t) : Prop := ∀ a ∈ N.1, b.1 a = b'.1 a

def aux_sym_3292.aux_sym_303 (N : AuxNs345 L t) (b : aux_sym_3292 L t) : ℝ := sInf {s | 0 < s ∧ ∃ w ∈ N.1, aux_sym_6360 (b.1 w) = s}

def AuxNs1717 (p : aux_sym_3292 L t → Prop) : Prop := ∃ a : Ω, a ≠ 0 ∧ ∀ b : aux_sym_3292 L t, b.1 a = 1 → p b

def AuxNs46 (φ : aux_sym_3292 L t → ℝ) : Prop := (∃ N, ∀ b b', aux_sym_3292.aux_sym_7859 N b b' → φ b = φ b') ∧ AuxNs1717 fun b => φ b = 0

open Classical in
structure AuxNs5836 (I : (aux_sym_3292 L t → ℝ) → ℝ) : Prop where
  add : ∀ φ ψ, AuxNs46 φ → AuxNs46 ψ → I (φ + ψ) = I φ + I ψ
  smul : ∀ (c : ℝ) φ, AuxNs46 φ → I (c • φ) = c * I φ
  nonneg : ∀ φ, AuxNs46 φ → 0 ≤ φ → 0 ≤ I φ
  place : ∀ (N : AuxNs345 L t) b, I (fun b' => if aux_sym_3292.aux_sym_7859 N b b' then b.aux_sym_303 N else 0) = 1 / finrank L⟮t⟯ N.1

def aux_sym_181 : (aux_sym_3292 L t → ℝ) → ℝ := Classical.epsilon AuxNs5836

variable {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}

def aux_sym_309 (N : AuxNs345 L t) (ν : aux_sym_3292 L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ (γ : Ω ≃ₐ[N.1] Ω) b b', b.AuxNs3684 γ b' → ∀ a : Fin r → Ω, ν b' (∑ i, a i • e i) = ν b (∑ i, γ (a i) • e i)

def AuxNs1126 (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V) : Prop := (∀ b, AuxNs420 b.1 (ν b) W) ∧
  ∃ (N : AuxNs345 L t) (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ aux_sym_309 N ν e ∧
    AuxNs1717 fun b => AuxNs3290 b.1 (ν b) e

def aux_sym_2348 (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V) : ℝ := aux_sym_181 fun b => aux_sym_6360 (aux_sym_10069 Ω (ν b) (aux_sym_363 W))

def aux_sym_6081 (ν : aux_sym_3292 L t → V → ℝ≥0) (v : V) : ℝ := aux_sym_181 fun b => aux_sym_6360 (ν b v)

def finrankSubmoduleNnrealDef_4 (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ) : Prop :=
  ∀ W' ≤ W, -(a * (finrank Ω W - finrank Ω W' : ℝ)) ≤ aux_sym_2348 ν W - aux_sym_2348 ν W'

end aux_sym_5167.AuxNs6291
