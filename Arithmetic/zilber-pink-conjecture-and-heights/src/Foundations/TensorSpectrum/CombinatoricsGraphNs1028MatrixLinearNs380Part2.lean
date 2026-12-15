module
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028AbelianHeightsNs314Part2
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace CombinatoricsGraphNs1028
open Finset TensorSpectrum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D PolynomialRingsNs2078 X : Type} [Fintype D] [Fintype PolynomialRingsNs2078]

abbrev MatrixLinearNs380 (D PolynomialRingsNs2078 : Type) := (Bool × D × D) ⊕ PolynomialRingsNs2078
abbrev ArtinGaloisNs636 (D PolynomialRingsNs2078 : Type) := D × D × D × PolynomialRingsNs2078
abbrev combinatoricsGraphDef_78 (D PolynomialRingsNs2078 : Type) := {k : D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078 // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def absDef_32 (g : ArtinGaloisNs636 D PolynomialRingsNs2078) : D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078 := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def abelian_heights_eq_lem_14 (g : ArtinGaloisNs636 D PolynomialRingsNs2078) : D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078 := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma bij_prop_lem_52 : (Sum.elim Subtype.val (Sum.elim absDef_32 abelian_heights_eq_lem_14) :
    combinatoricsGraphDef_78 D PolynomialRingsNs2078 ⊕ ArtinGaloisNs636 D PolynomialRingsNs2078 ⊕ ArtinGaloisNs636 D PolynomialRingsNs2078 → D × MatrixLinearNs380 D PolynomialRingsNs2078 × MatrixLinearNs380 D PolynomialRingsNs2078).Bijective := by
  refine ⟨?_, fun ⟨d, l, m⟩ => ?_⟩
  · rintro (⟨k, hk⟩ | g | g) (⟨k', hk'⟩ | g' | g') h <;>
      simp_all [absDef_32, abelian_heights_eq_lem_14] <;> subst_vars <;> simp_all [Prod.ext_iff]
  · rcases l with ⟨_ | _, t, u⟩ | a <;> rcases m with m | s
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, d, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (d, t, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def matrix_linear_eq_lem_2540 : Bool → MatrixLinearNs380 D PolynomialRingsNs2078 → MatrixLinearNs380 D PolynomialRingsNs2078
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma abs_lt_lem_18 (b) (l : MatrixLinearNs380 D PolynomialRingsNs2078) : matrix_linear_eq_lem_2540 b (matrix_linear_eq_lem_2540 b l) = l := by
  cases b <;> cases l <;> rfl
@[simp] lemma combinatorics_graph_lt_lem_152 (b) (l : PolynomialRingsNs2078) : matrix_linear_eq_lem_2540 (D := D) b (.inr l) = .inr l := by
  cases b <;> rfl
def IsAbsLtPred24 (b b' : Bool) (k : combinatoricsGraphDef_78 D PolynomialRingsNs2078) : combinatoricsGraphDef_78 D PolynomialRingsNs2078 := ⟨(k.1.1, matrix_linear_eq_lem_2540 b k.1.2.1, matrix_linear_eq_lem_2540 b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma combinatorics_graph_eq_lem_3480 (b : Bool) (b' : D → Bool) :
    Function.Involutive fun k : combinatoricsGraphDef_78 D PolynomialRingsNs2078 => IsAbsLtPred24 b (b' k.1.1) k := by
  intro k; exact Subtype.ext (by simp [IsAbsLtPred24])
def submoduleMvpolyPolyDef (π : D → Equiv.Perm X) : MatrixLinearNs380 D PolynomialRingsNs2078 → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def convexMeasureDef_662 (g : ArtinGaloisNs636 D PolynomialRingsNs2078) : Fin 4 → MatrixLinearNs380 D PolynomialRingsNs2078 := ![(absDef_32 g).2.1, (abelian_heights_eq_lem_14 g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def mvpolyPolySumDef (π : D → Equiv.Perm X) (g : ArtinGaloisNs636 D PolynomialRingsNs2078) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def core_arithmetic_eq_lem_9548 (π : D → Equiv.Perm X) : combinatoricsGraphDef_78 D PolynomialRingsNs2078 ⊕ ArtinGaloisNs636 D PolynomialRingsNs2078 → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (submoduleMvpolyPolyDef π k.1.2.2 * π k.1.1) (submoduleMvpolyPolyDef π k.1.2.1))
    fun g b => π (cond b g.2.1 g.1)

end
end CombinatoricsGraphNs1028
