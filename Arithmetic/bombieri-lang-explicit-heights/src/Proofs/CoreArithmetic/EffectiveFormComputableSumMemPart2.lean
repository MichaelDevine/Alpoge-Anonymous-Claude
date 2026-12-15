module
public import Proofs.WittSubspace.EffectiveFormCardLePred42

@[expose] public section

namespace Arithmetic2.V.EffectiveForm

private theorem computable_sum_mem_lem_16 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n => ∑ j ∈ Finset.range n, f j := by
  have h : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + f j) n :=
    Computable.nat_rec Computable.id (Computable.const 0) <|
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd)) |>.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem computable_eq_lem_426 {B blockSize : ℕ → ℕ} (hB : Computable B) (hs : Computable blockSize) :
    Computable (baseBound B blockSize) := by
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (B (blockSize j) + 1) * (blockSize j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2))
    ((computable_sum_mem_lem_16 term).comp (add 1))

private theorem core_arithmetic_prop_of_computable_abs_lem (matrix_eq_zero_lem_168 : IsComputableEqPred2) {G : ℕ → ℕ} (hG : Computable G) :
    ∀ n, Computable (jump^[n] G)
  | 0 => hG
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact matrix_eq_zero_lem_168 _ (core_arithmetic_prop_of_computable_abs_lem matrix_eq_zero_lem_168 hG n)

theorem computable_eq_lem_416 : CoreArithmeticNs3590 := by
  intro matrix_eq_zero_lem_168 B blockSize hB hs core_arithmetic_eq_lem_7230
  have he : Computable (vojtaBound B blockSize) :=
    core_arithmetic_prop_of_computable_abs_lem matrix_eq_zero_lem_168 (computable_eq_lem_426 hB hs) 7
  exact ⟨he, vojtaBound B blockSize, wittSubspaceDef_390 (vojtaBound B blockSize), he, he.comp Primrec.nat_add.to_comp,
    core_arithmetic_eq_lem_7230.2.1⟩

end Arithmetic2.V.EffectiveForm
