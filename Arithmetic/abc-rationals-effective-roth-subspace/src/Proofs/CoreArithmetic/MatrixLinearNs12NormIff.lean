import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30Part2
import Proofs.MatrixLinear.WittSubspaceNs430CombinatoricsGraphLe

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs430.MatrixLinearNs12
open Module AbcStatement Filter WittSubspaceNs430.WittSubspaceNs58

def norm_iff_lem (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

def WittSubspaceNs188 : Prop := (∀ w x, norm_iff_lem w x = padicNormAbsPrimeDef w x) ∧ (∀ q, IsNonarchimedean (norm_iff_lem (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (padicNormAbsPrimeDef w x)).Finite ∧ ∑ᶠ w,
    Real.log (padicNormAbsPrimeDef w x) = 0 ∧ ∑ᶠ w, |Real.log (padicNormAbsPrimeDef w x)| ≤ 2 * ht x

end ExplicitBounds.WittSubspaceNs430.MatrixLinearNs12
