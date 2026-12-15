import Proofs.CoreArithmetic.AbcStatementSharpInequalityAtPart3

section

noncomputable section
namespace Arithmetic2.Superelliptic
open NumberField IsDedekindDomain Module Polynomial AbcStatement

section
variable {F : Type} [Field F] [NumberField F]

def mvpolyPolySuppDef_64 (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def primeSpectrumDiscrFinrankDef : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

end

def Hyperbolic (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def IsFinrankNatDegLePred (m d : ℕ) (C : ℝ) : Prop := ∀ N, Hyperbolic N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f →
      f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * primeSpectrumDiscrFinrankDef F + 200 * m ^ 2 * (mvpolyPolySuppDef_64 f + 1) + C

def WittSubspaceNs64 : Prop := ∀ m d, ∃ C, IsFinrankNatDegLePred m d C

end Arithmetic2.Superelliptic
