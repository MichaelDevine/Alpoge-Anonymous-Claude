module
public import Proofs.LinearRecurrence.ExplicitInequalitiesCoreArithmeticNs450

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs518.ExplicitInequalities

namespace CoreArithmeticNs450

theorem computable_sum_mem_lem {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable₂ fun δ n => ∑ d' ∈ Finset.range n, B δ d' := by
  have core_arithmetic_exists_lem_630 : Computable₂ fun (a : ℕ × ℕ) (p : ℕ × ℕ) => p.2 + B a.1 p.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hB.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have hrec := Computable.nat_rec Computable.snd (Computable.const 0) core_arithmetic_exists_lem_630
  refine (hrec.of_eq fun a => ?_ : Computable fun a : ℕ × ℕ => ∑ d' ∈ Finset.range a.2, B a.1 d')
  obtain ⟨δ, n⟩ := a
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ] at ih ⊢; rw [← ih]

end CoreArithmeticNs450

open CoreArithmeticNs450 in
theorem core_arithmetic_eq_lem_23468 : CoreArithmeticNs450 := by
  intro B hB
  have hS := computable_sum_mem_lem hB
  have h : Computable₂ fun δ d : ℕ => 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d' :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.fst) (Computable.const 3))
      (hS.comp Computable.fst (Primrec.succ.to_comp.comp Computable.snd))
  exact h.of_eq fun _ => rfl

end Arithmetic2.PolynomialRingsNs518.ExplicitInequalities
