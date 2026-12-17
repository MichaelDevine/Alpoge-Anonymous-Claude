module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Count
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Foundations.ZMod.ZmodFinset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic

@[expose] public section

set_option linter.unusedSectionVars false
namespace Comp
open Finset Classical
open W (F)

noncomputable def aux_sym_294 (p : Prop) : F := if p then 1 else 0
lemma aux_sym_1225 (a : F) : aux_sym_294 (a = 1) = a := by
  unfold aux_sym_294
  split_ifs with h
  · exact h.symm
  · fin_cases a
    · rfl
    · exact (h rfl).elim

def aux_sym_9419 {ι : Type} (f : (ι → F) → F) : Prop := ∃ i φ, ∀ x, f x = (φ : F → F) (x i)

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → F}
lemma aux_sym_9419.aux_sym_353 (i : ι) : aux_sym_9419 fun x => x i := ⟨i, id, fun _ => rfl⟩
lemma aux_sym_9419.const [Nonempty ι] (c : F) : aux_sym_9419 fun _ : ι → F => c :=
  ⟨Classical.arbitrary ι, fun _ => c, fun _ => rfl⟩
lemma aux_sym_9419.map (h : aux_sym_9419 Φ) (ψ : F → F) : aux_sym_9419 fun x => ψ (Φ x) :=
  let ⟨i, φ, e⟩ := h; ⟨i, ψ ∘ φ, fun x => congrArg ψ (e x)⟩
lemma aux_sym_9419.aux_sym_9758 (h : aux_sym_9419 Φ) (r : ι → κ) : aux_sym_9419 fun x : κ → F => Φ fun i => x (r i) :=
  let ⟨i, φ, e⟩ := h; ⟨r i, φ, fun _ => e _⟩
lemma aux_sym_9419.aux_lem_459 {p : Prop} {dp : Decidable p} {f : p → (ι → F) → F}
    {g : ¬ p → (ι → F) → F} (hf : ∀ h, aux_sym_9419 (f h))
    (hg : ∀ h, aux_sym_9419 (g h)) : aux_sym_9419 fun x => if h : p then f h x else g h x := by
  by_cases hp : p
  · simpa only [dif_pos hp] using hf hp
  · simpa only [dif_neg hp] using hg hp

def aux_sym_8261 {n : ℕ} (a : Fin n → F) : ℕ := finFunctionFinEquiv (m := 2) a
lemma aux_lt_lem_699 {n} (a : Fin n → F) : aux_sym_8261 a < 2 ^ n := Fin.isLt _
lemma aux_sym_4844 {n} (a : Fin n → F) : aux_sym_8261 a = ∑ i, (a i).val * 2 ^ (i : ℕ) := rfl
lemma aux_injective_lem_145 {n} : Function.Injective (aux_sym_8261 (n := n)) :=
  fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

end Comp
