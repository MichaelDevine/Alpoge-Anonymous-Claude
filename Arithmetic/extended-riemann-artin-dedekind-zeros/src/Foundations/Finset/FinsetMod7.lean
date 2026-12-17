module
public import Foundations.Finset.FinsetCardSum3
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace aux_sym_10366
open Finset aux_sym_6343
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D aux_sym_9860 X : Type} [Fintype D] [Fintype aux_sym_9860]

abbrev aux_sym_1288 (D aux_sym_9860 : Type) := (Bool × D × D) ⊕ aux_sym_9860
abbrev AuxStruct77 (D aux_sym_9860 : Type) := D × D × D × aux_sym_9860
abbrev aux_sym_941 (D aux_sym_9860 : Type) := {k : D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860 // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def aux_sym_390 (g : AuxStruct77 D aux_sym_9860) : D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860 := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def aux_decl_150 (g : AuxStruct77 D aux_sym_9860) : D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860 := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma aux_bijective_lem_42 : (Sum.elim Subtype.val (Sum.elim aux_sym_390 aux_decl_150) :
    aux_sym_941 D aux_sym_9860 ⊕ AuxStruct77 D aux_sym_9860 ⊕ AuxStruct77 D aux_sym_9860 → D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860).Bijective := by
  refine ⟨?_, fun ⟨d, l, m⟩ => ?_⟩
  · rintro (⟨k, hk⟩ | g | g) (⟨k', hk'⟩ | g' | g') h <;>
      simp_all [aux_sym_390, aux_decl_150] <;> subst_vars <;> simp_all [Prod.ext_iff]
  · rcases l with ⟨_ | _, t, u⟩ | a <;> rcases m with m | s
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, d, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (d, t, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def aux_sym_2220 : Bool → aux_sym_1288 D aux_sym_9860 → aux_sym_1288 D aux_sym_9860
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma aux_eq_lem_762 (b) (l : aux_sym_1288 D aux_sym_9860) : aux_sym_2220 b (aux_sym_2220 b l) = l := by
  cases b <;> cases l <;> rfl
@[simp] lemma aux_eq_lem_3048 (b) (l : aux_sym_9860) : aux_sym_2220 (D := D) b (.inr l) = .inr l := by
  cases b <;> rfl
def aux_sym_7369 (b b' : Bool) (k : aux_sym_941 D aux_sym_9860) : aux_sym_941 D aux_sym_9860 := ⟨(k.1.1, aux_sym_2220 b k.1.2.1, aux_sym_2220 b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma aux_lem_18957 (b : Bool) (b' : D → Bool) :
    Function.Involutive fun k : aux_sym_941 D aux_sym_9860 => aux_sym_7369 b (b' k.1.1) k := by
  intro k; exact Subtype.ext (by simp [aux_sym_7369])
def aux_decl_35 (π : D → Equiv.Perm X) : aux_sym_1288 D aux_sym_9860 → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def aux_sym_8265 (g : AuxStruct77 D aux_sym_9860) : Fin 4 → aux_sym_1288 D aux_sym_9860 := ![(aux_sym_390 g).2.1, (aux_decl_150 g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def aux_decl_187 (π : D → Equiv.Perm X) (g : AuxStruct77 D aux_sym_9860) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def aux_sym_4233 (π : D → Equiv.Perm X) : aux_sym_941 D aux_sym_9860 ⊕ AuxStruct77 D aux_sym_9860 → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (aux_decl_35 π k.1.2.2 * π k.1.1) (aux_decl_35 π k.1.2.1))
    fun g b => π (cond b g.2.1 g.1)

end
end aux_sym_10366
