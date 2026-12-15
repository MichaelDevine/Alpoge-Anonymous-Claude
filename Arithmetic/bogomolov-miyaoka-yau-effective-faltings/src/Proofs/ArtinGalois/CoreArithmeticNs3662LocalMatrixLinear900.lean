import Mathlib

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField Module
open scoped NNReal

def matrixLinearDef_900 (x : ℝ≥0) : ℝ := -Real.log x

section Local
variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def MatrixLinearNs1310 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ a : Fin r → Ω, ν (∑ i, a i • e i) = Finset.univ.sup fun i => b (a i)

def AbelianHeightsNs22 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (W : Submodule Ω V) : Prop :=
  ∃ (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ MatrixLinearNs1310 b ν e

variable (Ω) in
def convex_measure_eq_lem_7024 (ν : V → ℝ≥0) (e : Fin r → V) : ℝ≥0 := ⨅ g : Matrix.SpecialLinearGroup (Fin r) Ω, ∏ i, ν (∑ j, g.1 i j • e j)

open Classical in
def ArtinGaloisStruct12 (W : Submodule Ω V) : Fin (finrank Ω W) → V :=
  if _h : Module.Finite Ω W then fun i => (finBasis Ω W i).1 else 0

def drop (ν ν' : V → ℝ≥0) (W : Submodule Ω V) : ℝ := matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν (ArtinGaloisStruct12 W)) - matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν' (ArtinGaloisStruct12 W))

def coreArithmeticDef_68 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) (y : V') : ℝ≥0 := sInf {s | ∃ v ∈ W, f v = y ∧ ν v = s}

def expDef_2 (b : Valuation Ω ℝ≥0) (A : Set V) (v : V) : ℝ≥0 :=
  sInf {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V), (∀ i, q i ∈ A) ∧ (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}

end Local

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure CoreArithmeticValuesNs : Prop where
  char : CharZero L
  val_fld_5836 : IsAlgClosed L
  closed : IsAlgClosed Ω
  trans : Transcendental L t
  alg : Algebra.IsAlgebraic L⟮t⟯ Ω

def ArtinGaloisDefsNs6 : Type := {b : Valuation Ω ℝ≥0 // (∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1) ∧
  (matrixLinearDef_900 (b t) = -1 ∨ ∃ c : L, matrixLinearDef_900 (b (t - algebraMap L Ω c)) = 1)}

def CoreArithmeticNs172 : Type := {N : IntermediateField L⟮t⟯ Ω // FiniteDimensional L⟮t⟯ N}

variable {L t}

def ArtinGaloisDefsNs6.ConvexMeasureNs1152 (b : ArtinGaloisDefsNs6 L t) (γ : Ω → Ω) (b' : ArtinGaloisDefsNs6 L t) : Prop := ∀ a, b'.1 a = b.1 (γ a)

def ArtinGaloisDefsNs6.CombinatoricsGraphNs772 (N : CoreArithmeticNs172 L t) (b b' : ArtinGaloisDefsNs6 L t) : Prop := ∀ a ∈ N.1, b.1 a = b'.1 a

def ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2 (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t) : ℝ := sInf {s | 0 < s ∧ ∃ w ∈ N.1, matrixLinearDef_900 (b.1 w) = s}

def WittSubspaceNs266 (p : ArtinGaloisDefsNs6 L t → Prop) : Prop := ∃ a : Ω, a ≠ 0 ∧ ∀ b : ArtinGaloisDefsNs6 L t, b.1 a = 1 → p b

def ConvexMeasureNs18 (φ : ArtinGaloisDefsNs6 L t → ℝ) : Prop := (∃ N, ∀ b b', ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' → φ b = φ b') ∧ WittSubspaceNs266 fun b => φ b = 0

open Classical in
structure MatrixLinearLocalNs12 (I : (ArtinGaloisDefsNs6 L t → ℝ) → ℝ) : Prop where
  add : ∀ φ ψ, ConvexMeasureNs18 φ → ConvexMeasureNs18 ψ → I (φ + ψ) = I φ + I ψ
  smul : ∀ (c : ℝ) φ, ConvexMeasureNs18 φ → I (c • φ) = c * I φ
  nonneg : ∀ φ, ConvexMeasureNs18 φ → 0 ≤ φ → 0 ≤ I φ
  place : ∀ (N : CoreArithmeticNs172 L t) b, I (fun b' => if ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' then b.tensor_liouville_prop_lem_2 N else 0) = 1 / finrank L⟮t⟯ N.1

def integrable_integral_eq_of_tendsto_lem : (ArtinGaloisDefsNs6 L t → ℝ) → ℝ := Classical.epsilon MatrixLinearLocalNs12

variable {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}

def WittSubspaceNs60 (N : CoreArithmeticNs172 L t) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ (γ : Ω ≃ₐ[N.1] Ω) b b', b.ConvexMeasureNs1152 γ b' → ∀ a : Fin r → Ω, ν b' (∑ i, a i • e i) = ν b (∑ i, γ (a i) • e i)

def MatrixLinearLocalNs (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V) : Prop := (∀ b, AbelianHeightsNs22 b.1 (ν b) W) ∧
  ∃ (N : CoreArithmeticNs172 L t) (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ WittSubspaceNs60 N ν e ∧
    WittSubspaceNs266 fun b => MatrixLinearNs1310 b.1 (ν b) e

def submoduleDef_78 (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V) : ℝ := integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) (ArtinGaloisStruct12 W))

def submoduleDef_186 (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (v : V) : ℝ := integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (ν b v)

def IsFinrankSubmoduleLePred8 (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ) : Prop :=
  ∀ W' ≤ W, -(a * (finrank Ω W - finrank Ω W' : ℝ)) ≤ submoduleDef_78 ν W - submoduleDef_78 ν W'

end Arithmetic2.CoreArithmeticNs3662
