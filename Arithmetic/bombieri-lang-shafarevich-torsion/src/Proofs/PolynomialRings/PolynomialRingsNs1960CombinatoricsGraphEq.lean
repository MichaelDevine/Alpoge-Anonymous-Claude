import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq

noncomputable section

namespace Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs1960

open Arithmetic2.Hyperbolic.PolynomialRingsNs1856

variable {N n R P : ℕ}

def combinatorics_graph_eq_of_finrank_lem (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → Space2 P) (X : ℂ → Space2 N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (value i l)

def mvpolyPolyDef_576 (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (h : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (L : ℂ → Fin (n + 1) → Space2 P) (X : ℂ → Space2 N)
    (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((combinatorics_graph_eq_of_finrank_lem value L X z).conjTranspose * mvpolyPolyMatrixDef_26 h (X z) * combinatorics_graph_eq_of_finrank_lem value L X z) a b

def finrankSubmoduleSubmoduleDef (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space2 R) (z : ℂ) (j : Fin n) : Space2 R :=
  ∑ a, U z j a • c z a

end Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs1960
