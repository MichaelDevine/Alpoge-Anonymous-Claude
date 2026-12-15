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
public import Foundations.TensorSpectrum.W
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic

@[expose] public section

set_option linter.unusedSectionVars false
namespace Comp
open Finset Classical
open W (F)

noncomputable def propIndicator (p : Prop) : F := if p then 1 else 0
lemma tensor_liouville_eq_lem_104 (a : F) : propIndicator (a = 1) = a := by
  unfold propIndicator
  split_ifs with h
  · exact h.symm
  · fin_cases a
    · rfl
    · exact (h rfl).elim

def LinearRecurrenceNs152 {ι : Type} (f : (ι → F) → F) : Prop := ∃ i φ, ∀ x, f x = (φ : F → F) (x i)

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → F}
lemma LinearRecurrenceNs152.polynomialRingsDef_42 (i : ι) : LinearRecurrenceNs152 fun x => x i := ⟨i, id, fun _ => rfl⟩
lemma LinearRecurrenceNs152.const [Nonempty ι] (c : F) : LinearRecurrenceNs152 fun _ : ι → F => c :=
  ⟨Classical.arbitrary ι, fun _ => c, fun _ => rfl⟩
lemma LinearRecurrenceNs152.map (h : LinearRecurrenceNs152 Φ) (ψ : F → F) : LinearRecurrenceNs152 fun x => ψ (Φ x) :=
  let ⟨i, φ, e⟩ := h; ⟨i, ψ ∘ φ, fun x => congrArg ψ (e x)⟩
lemma LinearRecurrenceNs152.core_arithmetic_eq_lem_22754 (h : LinearRecurrenceNs152 Φ) (r : ι → κ) : LinearRecurrenceNs152 fun x : κ → F => Φ fun i => x (r i) :=
  let ⟨i, φ, e⟩ := h; ⟨r i, φ, fun _ => e _⟩
lemma LinearRecurrenceNs152.linear_recurrence_prop_lem {p : Prop} {dp : Decidable p} {f : p → (ι → F) → F}
    {g : ¬ p → (ι → F) → F} (hf : ∀ h, LinearRecurrenceNs152 (f h))
    (hg : ∀ h, LinearRecurrenceNs152 (g h)) : LinearRecurrenceNs152 fun x => if h : p then f h x else g h x := by
  by_cases hp : p
  · simpa only [dif_pos hp] using hf hp
  · simpa only [dif_neg hp] using hg hp

def matrixDef_726 {n : ℕ} (a : Fin n → F) : ℕ := finFunctionFinEquiv (m := 2) a
lemma sum_lt_lem_102 {n} (a : Fin n → F) : matrixDef_726 a < 2 ^ n := Fin.isLt _
lemma inj_sum_eq_lem_4 {n} (a : Fin n → F) : matrixDef_726 a = ∑ i, (a i).val * 2 ^ (i : ℕ) := rfl
lemma inj_eq_lem_192 {n} : Function.Injective (matrixDef_726 (n := n)) :=
  fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

end Comp
