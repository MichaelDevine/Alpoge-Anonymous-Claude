import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs1856

variable {N n R : ℕ}

def combinatorics_graph_eq_of_finrank_lem (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → Space2 N) (X : ℂ → Space2 N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)

def mvpolyPolyMatrixDef_26 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (y : Space2 N) : Matrix (Fin R) (Fin R) ℂ :=
  Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (matrixNormSumDef y : ℂ)) (c i j)

def mvpolyPolyDef_576 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (L : ℂ → Fin (n + 1) → Space2 N) (X : ℂ → Space2 N) (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((combinatorics_graph_eq_of_finrank_lem σ L X z).conjTranspose * mvpolyPolyMatrixDef_26 c (X z) * combinatorics_graph_eq_of_finrank_lem σ L X z) a b

def finPlaceAbsDef (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → Space2 N) (z : ℂ) (j : Fin n) : Space2 N :=
  ∑ a, U z j a • B z a

end Arithmetic2.Hyperbolic.PolynomialRingsNs1856
