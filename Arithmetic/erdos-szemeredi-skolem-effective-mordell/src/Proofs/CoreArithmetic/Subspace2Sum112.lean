module
public import Proofs.LinearRecurrence.Subspace2RecStep
public import Proofs.ArtinGalois.Subspace2FinrankStruct34

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Polynomial

def sumDef_112 (N : ℕ) (c : Fin N → ℤ) : ℤ[X] :=
  X ^ N - ∑ i : Fin N, C (c i) * X ^ (Fin.rev i : ℕ)

def IsSumEqPred6 {R : Type*} [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s : ℕ → R) : Prop :=
  ∀ k, s (k + N) = ∑ i : Fin N, (c i : R) * s (k + (Fin.rev i : ℕ))

def expPolySum {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def IsNormLePred10 {K : Type*} [Field K] (R : ℝ) (x : K) : Prop :=
  IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R

def ZerosPeriodicFrom (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

def coreArithmeticDef_1886 (N M : ℕ) : ℕ := N.factorial * (N ^ N * (M + 1) ^ N) ^ N

def coreArithmeticDef_390 (N M L R : ℕ) : ℕ := N ^ 2 * (M + 1) ^ L * (2 * L) ^ N * R

def coreArithmeticDef_156 (N M : ℕ) : ℕ :=
  coreArithmeticDef_390 N M (skolemPeriod N) (coreArithmeticDef_1886 N M)

def sumDef_452 (A : ℕ → ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), A n N d

def sumDef_618 (C : ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), C n d

def coreArithmeticDef_2426 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  sumDef_452 A N * (1 + skolemPeriod N * (M + 1) + N * coreArithmeticDef_156 N M +
    sumDef_618 C N * (M + 2)) + coreArithmeticDef_156 N M + 1

def sumDef_236 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  ∑ N' ∈ Finset.range (N + 1), skolemPeriod N' * (coreArithmeticDef_2426 A C N' M + 1) + N

def coreArithmeticDef_2100 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  sumDef_236 A C N M + skolemPeriod N

end Arithmetic2.Roth.Subspace2
