module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs260
open Arithmetic2.V.EffectiveForm

theorem computable_eq_lem_994 {G : ℕ → ℕ} (hG : Computable G) : Computable fun x : ℕ × ℕ => G^[x.1] x.2 := by
  have h : Computable fun x : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) x.2 (fun _ IH => G IH) x.1 :=
    Computable.nat_rec Computable.fst Computable.snd (hG.comp (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun ⟨n, b⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

theorem linear_recurrence_eq_lem_118 : IsComputableEqPred2 := by
  intro G hG
  have h := computable_eq_lem_994 hG
  exact (h.comp ((h.comp ((Computable.const 99).pair Computable.id)).pair Computable.id)).of_eq
    fun _ => rfl

end Arithmetic2.PolynomialRingsNs260
