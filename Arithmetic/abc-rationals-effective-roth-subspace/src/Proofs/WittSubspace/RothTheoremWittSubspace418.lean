import Proofs.WittSubspace.RothTheoremWittPrime20

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def wittSubspaceDef_418 : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

def absDef_498 (p n : ℕ) (e : ℝ) : Set (CombinatoricsGraphNs4 (wittPrimeDef_20 n)) := {a | deg_ne_lem p 1 a = e}

def IsAbsLtPred22 (p n : ℕ) (e ν : ℝ) : Set (CombinatoricsGraphNs4 (wittPrimeDef_20 n)) := {a | deg_ne_lem p 1 a = e ∧ deg_ne_lem p wittSubspaceDef_418 a < ν}

def IsWittPrimeInjExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)),
      (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n),
        Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)), Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ →
        σ Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ) ∧
      ∀ (t : ℝ) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)),
        Q ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 0) t →
        σ Q ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β) t

def IsPrimeNcardLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * sumDef_52 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (IsAbsLtPred22 p n e ν).ncard < (absDef_498 p n e).ncard

end ExplicitBounds.RothTheorem
