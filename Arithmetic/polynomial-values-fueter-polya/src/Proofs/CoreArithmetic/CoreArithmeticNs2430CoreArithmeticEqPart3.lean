module
public import Proofs.PolynomialRings.CoreArithmeticNs2430CombinatoricsGraphNs722

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
open Polynomial

private theorem core_arithmetic_eq_lem_5100 (G : ℚ[X][X]) (c : ℚ[X]) (x : ℚ) :
    (G.eval c).eval x = G.eval₂ (evalRingHom x) (c.eval x) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | monomial n r => simp [eval₂_monomial]

theorem core_arithmetic_eq_lem_10088 : IsPolynomialRingsEqPred402 := by
  intro G a b x y
  have hφ : (evalRingHom x).comp (compRingHom (X + C a)) = evalRingHom (x + a) := by
    ext q <;> simp
  simp only [shift, evalEval, eval_comp, eval_add, eval_X, eval_C]
  rw [← C_add, core_arithmetic_eq_lem_5100, core_arithmetic_eq_lem_5100, eval_C, eval₂_map, hφ, eval_C]

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
