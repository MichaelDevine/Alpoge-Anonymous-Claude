module
public import Proofs.CoreArithmetic.ExplicitInequalitiesArtinGaloisNs2184

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs518.ExplicitInequalities

namespace CoreArithmeticNs1284

theorem sum_mem_lem_1480 {B : ℕ → ℕ → ℕ} (hB : Primrec₂ B) :
    Primrec₂ fun δ n => ∑ d' ∈ Finset.range n, B δ d' := by
  have core_arithmetic_exists_lem_630 : Primrec₂ fun (δ : ℕ) (p : ℕ × ℕ) => p.2 + B δ p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (hB.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have hrec := Primrec.nat_rec (Primrec.const 0) core_arithmetic_exists_lem_630
  refine hrec.of_eq fun δ n => ?_
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ] at ih ⊢; rw [← ih]

end CoreArithmeticNs1284

open CoreArithmeticNs1284 in
theorem core_arithmetic_eq_lem_11464 : CoreArithmeticNs1284 := by
  intro B hB
  have hS := sum_mem_lem_1480 hB
  have h : Primrec₂ fun δ d : ℕ => 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d' :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3))
      (hS.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
  exact h.of_eq fun δ d => rfl

end Arithmetic2.PolynomialRingsNs518.ExplicitInequalities
